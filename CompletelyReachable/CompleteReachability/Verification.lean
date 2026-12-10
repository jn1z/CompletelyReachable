import CompleteReachability.Main
import CompleteReachability.Preprocessing
import CompleteReachability.SpaceUpper

/-!
# Combined correctness, termination, and resource theorem

`Execution` includes the preliminary rejection branch and, when it passes,
the sparse operational run with the actual computed excluded/duplicate
choices and the parent/closure allocation trace. Its constructors do not
assume correctness or any complexity inequality. The resource indices are
the explicit RAM charge and storage inventory proved in the preceding files.

The constant c is the standard SCC routine's linear time/space coefficient.
The theorem bounds the specified RAM charges; it makes no claim about
executing the noncomputable Lean specifications as a production recognizer.
-/

namespace CompleteReachability
namespace Verification

open RecognitionImplementation ImplementationCost SpaceUpper

noncomputable section

universe u v
variable {Q : Type u} {Alphabet : Type v}
variable [Fintype Q] [DecidableEq Q] [Fintype Alphabet] [DecidableEq Alphabet]

def screeningSteps (c : ℕ) (A : Automaton Q Alphabet) : ℕ :=
  16*Fintype.card Alphabet*Fintype.card Q + 8*orbitUnits A +
  c*orbitUnits A + Fintype.card Q

def screeningWords (c : ℕ) (A : Automaton Q Alphabet) : ℕ :=
  4*Fintype.card Alphabet*Fintype.card Q + 8*Fintype.card Q +
  6*Fintype.card Alphabet + c*orbitUnits A

omit [DecidableEq Alphabet] in
theorem screening_bounds (A : Automaton Q Alphabet)
    (hn : 2 ≤ Fintype.card Q) (hsigma : 2 ≤ Fintype.card Alphabet) (c : ℕ) :
    screeningSteps c A ≤ 2048*(c+1)*Fintype.card Alphabet*Fintype.card Q ∧
    screeningWords c A ≤ 512*(c+1)*Fintype.card Alphabet*Fintype.card Q := by
  have hpn : permutationCount A*Fintype.card Q ≤
      Fintype.card Alphabet*Fintype.card Q := by
    apply Nat.mul_le_mul_right
    rw [permutationCount_eq A]
    exact Finset.card_le_univ _
  have hnσ : Fintype.card Q ≤ Fintype.card Alphabet*Fintype.card Q := by
    have h := Nat.mul_le_mul_right (Fintype.card Q)
      (show 1 ≤ Fintype.card Alphabet by omega)
    simpa using h
  have hsσ : Fintype.card Alphabet ≤ Fintype.card Alphabet*Fintype.card Q := by
    have h := Nat.mul_le_mul_left (Fintype.card Alphabet) (show 1 ≤ Fintype.card Q by omega)
    simpa using h
  have ho : orbitUnits A ≤ 2*Fintype.card Alphabet*Fintype.card Q := by
    unfold orbitUnits
    nlinarith only [hpn,hnσ]
  have hc := Nat.mul_le_mul_left c ho
  constructor
  · unfold screeningSteps
    nlinarith only [ho,hc,hnσ,Nat.zero_le (c*Fintype.card Alphabet*Fintype.card Q)]
  · unfold screeningWords
    nlinarith only [hc,hnσ,hsσ,Nat.zero_le (c*Fintype.card Alphabet*Fintype.card Q)]

/-- Operational witnesses and their directly computed resource charges. -/
inductive Execution (A : Automaton Q Alphabet) (c : ℕ) : Main.Output Q → ℕ → ℕ → Prop
  | early (failed : ¬ DraftV30.OrbitTest A (PermutationAction.orbit A)) :
      Execution A c (Main.earlyOutput A) (screeningSteps c A) (screeningWords c A)
  | completed (default : Q) {d : Data A} {rows : Alphabet → SchedulerImplementation.Row Q}
      {updates visits pops : ℕ} {ledger : Alphabet → SchedulerImplementation.Ledger}
      {parent : Q → Q} {total : MaintenanceRun.Totals} {nodes : ℕ}
      (passed : DraftV30.OrbitTest A (PermutationAction.orbit A))
      (run : RecognitionImplementation.Run A (Preprocessing.pick A default)
        (Preprocessing.dup A default) d rows updates ledger visits pops)
      (halted : choice A rows (flags (Preprocessing.pick A default) d) = none)
      (allocation : SpaceAllocation.Run A d parent total nodes)
      (update_count : total.updates = updates)
      (visit_count : total.outgoingVisits = visits)
      (pop_count : total.outgoingPops = pops) :
      Execution A c (Main.terminalOutput (ComponentMaintenance.graph d))
        (primitiveCharge c A d ledger total) (workingWords c A d ledger total nodes)

theorem Execution.recognition {A : Automaton Q Alphabet} {c time words : ℕ}
    {result : Main.Output Q} (h : Execution A c result time words) : Main.Recognition A result := by
  cases h with
  | early failed => exact .early failed
  | completed default passed run halted _ _ _ _ =>
      exact .completed passed (Preprocessing.pick_valid A default)
        (Preprocessing.dup_valid A default) run halted

theorem Execution.correct {A : Automaton Q Alphabet} {c time words : ℕ}
    {result : Main.Output Q} (h : Execution A c result time words)
    (hn : 2 ≤ Fintype.card Q) : Main.CorrectOutput A result := h.recognition.correct hn

theorem Execution.bounds {A : Automaton Q Alphabet} {c time words : ℕ}
    {result : Main.Output Q} (h : Execution A c result time words)
    (hn : 2 ≤ Fintype.card Q) (hsigma : 2 ≤ Fintype.card Alphabet) :
    time ≤ 2048*(c+1)*Fintype.card Alphabet*Fintype.card Q ∧
    words ≤ 512*(c+1)*Fintype.card Alphabet*Fintype.card Q := by
  let : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
  cases h with
  | early => exact screening_bounds A hn hsigma c
  | completed default passed run halted allocation hu _ _ =>
      exact ⟨primitiveCharge_bound run allocation.maintenance passed c,
        workingWords_bound run allocation hu passed c⟩

/-- An arbitrary input has a terminating sparse execution, exact decision and
all maximum-unreachable certificates, and linear time/word-space charges.
The output's disjointness and total stored size follow from CorrectOutput. -/
theorem full_verification (A : Automaton Q Alphabet)
    (hn : 2 ≤ Fintype.card Q) (hsigma : 2 ≤ Fintype.card Alphabet) (c : ℕ) :
    ∃ result time words, Execution A c result time words ∧ Main.CorrectOutput A result ∧
      time ≤ 2048*(c+1)*Fintype.card Alphabet*Fintype.card Q ∧
      words ≤ 512*(c+1)*Fintype.card Alphabet*Fintype.card Q := by
  let : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
  by_cases hpass : DraftV30.OrbitTest A (PermutationAction.orbit A)
  · let default : Q := Classical.choice ‹Nonempty Q›
    obtain ⟨d,rows,updates,ledger,visits,pops,hr,hh⟩ :=
      terminal_run_exists A (Preprocessing.pick A default) (Preprocessing.dup A default)
    obtain ⟨parent,total,hm,hu,hv,hp⟩ := MaintenanceRun.realize_recognition hr
    obtain ⟨nodes,ha⟩ := SpaceAllocation.realize hm
    have h := Execution.completed (c := c) default hpass hr hh ha hu hv hp
    exact ⟨_,_,_,h,h.correct hn,h.bounds hn hsigma⟩
  · have h : Execution A c _ _ _ := .early hpass
    exact ⟨_,_,_,h,h.correct hn,h.bounds hn hsigma⟩

end
end Verification
end CompleteReachability
