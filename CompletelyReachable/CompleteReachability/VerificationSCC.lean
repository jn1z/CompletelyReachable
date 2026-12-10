import CompleteReachability.Verification
import CompleteReachability.SCCAccounting

/-!
# Combined theorem with supplied SCC resource functions

The resource values in this endpoint sum the supplied SCC routine's costs
over its actual recorded calls. The linear SCC time and storage contracts
are explicit hypotheses, rather than an unconnected coefficient in a charge.
All other operations use the array/list word-RAM accounting model already
specified in ImplementationCost and SpaceUpper.
-/

namespace CompleteReachability
namespace Verification

open RecognitionImplementation ImplementationCost SpaceUpper

noncomputable section

universe u v
variable {Q : Type u} {Alphabet : Type v}
variable [Fintype Q] [DecidableEq Q] [Fintype Alphabet] [DecidableEq Alphabet]

def screenedTime (cost : ℕ → ℕ → ℕ) (A : Automaton Q Alphabet) : ℕ :=
  16*Fintype.card Alphabet*Fintype.card Q + 8*orbitUnits A +
  cost (Fintype.card Q) (permutationCount A*Fintype.card Q) + Fintype.card Q

def screenedWords (space : ℕ → ℕ → ℕ) (A : Automaton Q Alphabet) : ℕ :=
  4*Fintype.card Alphabet*Fintype.card Q + 8*Fintype.card Q +
  6*Fintype.card Alphabet + space (Fintype.card Q) (permutationCount A*Fintype.card Q)

omit [DecidableEq Alphabet] in
theorem screened_resources (A : Automaton Q Alphabet) {c : ℕ}
    {cost space : ℕ → ℕ → ℕ} (ht : SCCPrimitiveContract c cost)
    (hs : SCCSpaceContract c space) :
    screenedTime cost A ≤ screeningSteps c A ∧ screenedWords space A ≤ screeningWords c A := by
  have ht' : cost (Fintype.card Q) (permutationCount A*Fintype.card Q) ≤ c*orbitUnits A := ht _ _
  have hs' : space (Fintype.card Q) (permutationCount A*Fintype.card Q) ≤ c*orbitUnits A := hs _ _
  simp only [screenedTime,screeningSteps,screenedWords,screeningWords]
  omega

/-- The operational recognizer with the supplied SCC costs evaluated on the
actual vertex/occurrence counts of each invocation. -/
inductive SCCExecution (A : Automaton Q Alphabet) (cost space : ℕ → ℕ → ℕ) :
    Main.Output Q → ℕ → ℕ → Prop
  | early (failed : ¬ DraftV30.OrbitTest A (PermutationAction.orbit A)) :
      SCCExecution A cost space (Main.earlyOutput A) (screenedTime cost A) (screenedWords space A)
  | completed (default : Q) {d : Data A} {rows : Alphabet → SchedulerImplementation.Row Q}
      {updates visits pops : ℕ} {ledger : Alphabet → SchedulerImplementation.Ledger}
      {parent : Q → Q} {total : MaintenanceRun.Totals} {nodes : ℕ}
      {calls : List SCCAccounting.Call}
      (passed : DraftV30.OrbitTest A (PermutationAction.orbit A))
      (run : RecognitionImplementation.Run A (Preprocessing.pick A default)
        (Preprocessing.dup A default) d rows updates ledger visits pops)
      (halted : choice A rows (flags (Preprocessing.pick A default) d) = none)
      (allocation : SpaceAllocation.Run A d parent total nodes)
      (scc : SCCAccounting.Run A d parent total calls)
      (update_count : total.updates = updates)
      (visit_count : total.outgoingVisits = visits)
      (pop_count : total.outgoingPops = pops) :
      SCCExecution A cost space (Main.terminalOutput (ComponentMaintenance.graph d))
        (SCCAccounting.measuredTime cost A d ledger total calls)
        (SCCAccounting.measuredWords space A d ledger total nodes calls)

theorem realize_scc_execution {A : Automaton Q Alphabet} {c time words : ℕ}
    {result : Main.Output Q} (h : Execution A c result time words)
    (cost space : ℕ → ℕ → ℕ) :
    ∃ actualTime actualWords, SCCExecution A cost space result actualTime actualWords := by
  cases h with
  | early failed => exact ⟨_,_,.early failed⟩
  | completed default passed run halted allocation hu hv hp =>
      obtain ⟨calls,hcalls⟩ := SCCAccounting.realize allocation.maintenance
      exact ⟨_,_,.completed default passed run halted allocation hcalls hu hv hp⟩

theorem SCCExecution.refines {A : Automaton Q Alphabet} {cost space : ℕ → ℕ → ℕ}
    {time words : ℕ} {result : Main.Output Q} (h : SCCExecution A cost space result time words)
    {c : ℕ} (ht : SCCPrimitiveContract c cost) (hs : SCCSpaceContract c space) :
    ∃ upperTime upperWords, Execution A c result upperTime upperWords ∧
      time ≤ upperTime ∧ words ≤ upperWords := by
  cases h with
  | early failed => exact ⟨_,_,.early failed,screened_resources A ht hs⟩
  | @completed default d rows updates visits pops ledger parent total nodes calls
      passed run halted allocation scc hu hv hp =>
      exact ⟨_,_,.completed default passed run halted allocation hu hv hp,
        SCCAccounting.measured_time_le scc ht ledger,
        SCCAccounting.measured_words_le scc hs ledger nodes⟩

theorem SCCExecution.correct_and_bounds {A : Automaton Q Alphabet} {cost space : ℕ → ℕ → ℕ}
    {time words : ℕ} {result : Main.Output Q} (h : SCCExecution A cost space result time words)
    (hn : 2 ≤ Fintype.card Q) (hsigma : 2 ≤ Fintype.card Alphabet)
    {c : ℕ} (ht : SCCPrimitiveContract c cost) (hs : SCCSpaceContract c space) :
    Main.CorrectOutput A result ∧
      time ≤ 2048*(c+1)*Fintype.card Alphabet*Fintype.card Q ∧
      words ≤ 512*(c+1)*Fintype.card Alphabet*Fintype.card Q := by
  obtain ⟨ut,uw,hr,htime,hwords⟩ := h.refines ht hs
  have hb := hr.bounds hn hsigma
  exact ⟨hr.correct hn,htime.trans hb.1,hwords.trans hb.2⟩

/-- Correctness, termination, complete compact certificates, and linear RAM
time/word space for arbitrary inputs under the standard SCC resource
contracts. Neither a terminal invariant nor a complexity bound is assumed. -/
theorem full_verification_with_scc (A : Automaton Q Alphabet)
    (hn : 2 ≤ Fintype.card Q) (hsigma : 2 ≤ Fintype.card Alphabet)
    {c : ℕ} {cost space : ℕ → ℕ → ℕ}
    (ht : SCCPrimitiveContract c cost) (hs : SCCSpaceContract c space) :
    ∃ result time words, SCCExecution A cost space result time words ∧ Main.CorrectOutput A result ∧
      time ≤ 2048*(c+1)*Fintype.card Alphabet*Fintype.card Q ∧
      words ≤ 512*(c+1)*Fintype.card Alphabet*Fintype.card Q := by
  obtain ⟨result,_,_,hr,_⟩ := full_verification A hn hsigma c
  obtain ⟨time,words,h⟩ := realize_scc_execution hr cost space
  exact ⟨result,time,words,h,h.correct_and_bounds hn hsigma ht hs⟩

end
end Verification
end CompleteReachability
