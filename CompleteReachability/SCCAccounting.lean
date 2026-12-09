import CompleteReachability.SpaceUpper

/-!
# SCC calls and supplied primitive costs

This history follows the same concrete maintenance steps, recording an SCC
call precisely when the update inserts a stored K edge. Its edge argument is
the number of stored insertion occurrences after that insertion. The initial
permutation-graph call and final G call are then added explicitly.

The resulting call volume equals `SCCUnits`, rather than merely being bounded
by a separately assumed estimate. Supplied SCC time and word functions are
summed over this actual call history. Their usual linear contracts imply the
previously proved RAM envelopes. For space, a call's word count should include
its returned component/sink representation as well as temporary workspace;
summing call spaces conservatively permits retaining earlier call storage.

Atomic array accesses, list-node operations, and constant-size instruction
frames retain the documented RAM accounting convention. These are not costs
of evaluating Lean's noncomputable semantic representations.
-/

namespace CompleteReachability
namespace SCCAccounting

open RecognitionImplementation ImplementationCost

abbrev Call := ℕ × ℕ

def volume (calls : List Call) : ℕ := (calls.map (fun p => p.1+p.2)).sum

def charge (cost : ℕ → ℕ → ℕ) (calls : List Call) : ℕ :=
  (calls.map (fun p => cost p.1 p.2)).sum

@[simp] theorem volume_nil : volume [] = 0 := rfl

@[simp] theorem volume_cons (call : Call) (calls : List Call) :
    volume (call :: calls) = call.1+call.2+volume calls := rfl

theorem volume_append (left right : List Call) :
    volume (left ++ right) = volume left + volume right := by
  simp [volume]

noncomputable section

universe u v
variable {Q : Type u} {Alphabet : Type v}
variable [Fintype Q] [DecidableEq Q] [Fintype Alphabet] [DecidableEq Alphabet]

def stepCalls (A : Automaton Q Alphabet) (d : Data A) (s t : Q)
    (total : MaintenanceRun.Totals) : List Call :=
  let inserted := ComponentMaintenance.Kinsertions (PermutationAction.orbit A) d s t
  if inserted = 1 then [(orbitCount A, total.Kinsertions+inserted)] else []

omit [Fintype Alphabet] [DecidableEq Alphabet] in
theorem stepCalls_volume (A : Automaton Q Alphabet) (d : Data A) (s t : Q)
    (total : MaintenanceRun.Totals) :
    volume (stepCalls A d s t total) =
      ComponentMaintenance.Kinsertions (PermutationAction.orbit A) d s t *
        (orbitCount A+total.Kinsertions+
          ComponentMaintenance.Kinsertions (PermutationAction.orbit A) d s t) := by
  classical
  by_cases h : ComponentMaintenance.Internal d.K (PermutationAction.orbit A) s t <;>
    simp [stepCalls,ComponentMaintenance.Kinsertions,h,volume,Nat.add_assoc]

omit [Fintype Alphabet] [DecidableEq Alphabet] in
theorem stepCalls_length (A : Automaton Q Alphabet) (d : Data A) (s t : Q)
    (total : MaintenanceRun.Totals) :
    (stepCalls A d s t total).length =
      ComponentMaintenance.Kinsertions (PermutationAction.orbit A) d s t := by
  classical
  by_cases h : ComponentMaintenance.Internal d.K (PermutationAction.orbit A) s t <;>
    simp [stepCalls,ComponentMaintenance.Kinsertions,h]

/-- The history uses exactly the guarded component-maintenance transitions;
no cost or volume bound is a constructor premise. -/
inductive Run (A : Automaton Q Alphabet) :
    Data A → (Q → Q) → MaintenanceRun.Totals → List Call → Prop
  | initial : Run A (initialData A) id MaintenanceRun.zero []
  | step {d d' : Data A} {p p' : Q → Q} {total : MaintenanceRun.Totals}
      {calls : List Call} {s t : Q} {pairs : List (Q × Q)}
      {visits pops : ℕ} {w : ComponentCosted.Work}
      (previous : Run A d p total calls)
      (source : Sink (ComponentMaintenance.graph d) (component (ComponentMaintenance.graph d) s))
      (external : t ∉ component (ComponentMaintenance.graph d) s)
      (execution : MaintenanceRun.CountedUpdate d p s t d' p' pairs visits pops w) :
      Run A d' p' (MaintenanceRun.advance A d s t w visits pops total)
        (calls ++ stepCalls A d s t total)

theorem Run.maintenance {A : Automaton Q Alphabet} {d : Data A} {p : Q → Q}
    {total : MaintenanceRun.Totals} {calls : List Call} (h : Run A d p total calls) :
    MaintenanceRun.Run A d p total := by
  induction h with
  | initial => exact .initial
  | step _ source external execution ih => exact .step ih source external execution

theorem realize {A : Automaton Q Alphabet} {d : Data A} {p : Q → Q}
    {total : MaintenanceRun.Totals} (h : MaintenanceRun.Run A d p total) :
    ∃ calls, Run A d p total calls := by
  induction h with
  | initial => exact ⟨[],.initial⟩
  | step _ source external execution ih =>
      obtain ⟨calls,hcalls⟩ := ih
      exact ⟨_,.step hcalls source external execution⟩

theorem Run.volume {A : Automaton Q Alphabet} {d : Data A} {p : Q → Q}
    {total : MaintenanceRun.Totals} {calls : List Call} (h : Run A d p total calls) :
    volume calls = total.Kscan := by
  induction h with
  | initial => rfl
  | step _ _ _ _ ih =>
      rw [volume_append,ih,stepCalls_volume]
      rfl

theorem Run.call_count {A : Automaton Q Alphabet} {d : Data A} {p : Q → Q}
    {total : MaintenanceRun.Totals} {calls : List Call} (h : Run A d p total calls) :
    calls.length = total.Kinsertions := by
  induction h with
  | initial => rfl
  | step _ _ _ _ ih =>
      rw [List.length_append,ih,stepCalls_length]
      rfl

def fullCalls (A : Automaton Q Alphabet) (d : Data A) (calls : List Call) : List Call :=
  (Fintype.card Q,permutationCount A*Fintype.card Q) ::
    (calls ++ [(Fintype.card Q,d.edges.length)])

theorem Run.full_volume {A : Automaton Q Alphabet} {d : Data A} {p : Q → Q}
    {total : MaintenanceRun.Totals} {calls : List Call} (h : Run A d p total calls) :
    SCCAccounting.volume (fullCalls A d calls) = SCCUnits A d total := by
  simp only [fullCalls,volume_cons,volume_append,volume_nil,h.volume,Nat.add_zero]
  simp only [SCCUnits,orbitUnits,finalUnits,Nat.add_assoc]

def measuredTime (cost : ℕ → ℕ → ℕ) (A : Automaton Q Alphabet) (d : Data A)
    (ledger : Alphabet → SchedulerImplementation.Ledger) (total : MaintenanceRun.Totals)
    (calls : List Call) : ℕ :=
  8*nonSCCUnits A d ledger total + charge cost (fullCalls A d calls)

def measuredWords (space : ℕ → ℕ → ℕ) (A : Automaton Q Alphabet) (d : Data A)
    (ledger : Alphabet → SchedulerImplementation.Ledger) (total : MaintenanceRun.Totals)
    (nodes : ℕ) (calls : List Call) : ℕ :=
  SpaceUpper.workingWords 0 A d ledger total nodes + charge space (fullCalls A d calls)

theorem measured_time_le {A : Automaton Q Alphabet} {d : Data A} {p : Q → Q}
    {total : MaintenanceRun.Totals} {calls : List Call} (h : Run A d p total calls)
    {c : ℕ} {cost : ℕ → ℕ → ℕ} (hc : SCCPrimitiveContract c cost)
    (ledger : Alphabet → SchedulerImplementation.Ledger) :
    measuredTime cost A d ledger total calls ≤ primitiveCharge c A d ledger total := by
  have hscc := scc_trace_cost hc (fullCalls A d calls)
  change charge cost (fullCalls A d calls) ≤ c*volume (fullCalls A d calls) at hscc
  rw [h.full_volume] at hscc
  exact Nat.add_le_add_left hscc _

theorem measured_words_le {A : Automaton Q Alphabet} {d : Data A} {p : Q → Q}
    {total : MaintenanceRun.Totals} {calls : List Call} (h : Run A d p total calls)
    {c : ℕ} {space : ℕ → ℕ → ℕ} (hc : SpaceUpper.SCCSpaceContract c space)
    (ledger : Alphabet → SchedulerImplementation.Ledger) (nodes : ℕ) :
    measuredWords space A d ledger total nodes calls ≤
      SpaceUpper.workingWords c A d ledger total nodes := by
  have hscc := scc_trace_cost hc (fullCalls A d calls)
  change charge space (fullCalls A d calls) ≤ c*volume (fullCalls A d calls) at hscc
  rw [h.full_volume] at hscc
  unfold measuredWords SpaceUpper.workingWords
  simp only [Nat.zero_mul,Nat.add_zero]
  exact Nat.add_le_add_left hscc _

/-- Both resource contracts use one and the same recorded call history of
the supplied concrete maintenance execution. -/
theorem realize_resources {A : Automaton Q Alphabet} {d : Data A} {p : Q → Q}
    {total : MaintenanceRun.Totals} (h : MaintenanceRun.Run A d p total)
    {c : ℕ} {cost space : ℕ → ℕ → ℕ} (htime : SCCPrimitiveContract c cost)
    (hspace : SpaceUpper.SCCSpaceContract c space)
    (ledger : Alphabet → SchedulerImplementation.Ledger) (nodes : ℕ) :
    ∃ calls, Run A d p total calls ∧
      volume (fullCalls A d calls) = SCCUnits A d total ∧
      measuredTime cost A d ledger total calls ≤ primitiveCharge c A d ledger total ∧
      measuredWords space A d ledger total nodes calls ≤
        SpaceUpper.workingWords c A d ledger total nodes := by
  obtain ⟨calls,hcalls⟩ := realize h
  exact ⟨calls,hcalls,hcalls.full_volume,measured_time_le hcalls htime ledger,
    measured_words_le hcalls hspace ledger nodes⟩

end
end SCCAccounting
end CompleteReachability
