import CompleteReachability.MaintenanceRun

/-!
# Allocated closure-list nodes

This instruments the actual maintenance trace with cumulative allocation,
even for nodes later freed. Each initial/generated pending pair contributes
two Equalities adjacency nodes and one Work node; every copied record and
emitted star pair contributes one more node. Thus the bound does not depend
on garbage collection or reuse. Each such node fits in three RAM words.
-/

namespace CompleteReachability
namespace SpaceAllocation

open ClosureImplementation ComponentMaintenance RecognitionImplementation

def closureNodes (w : ComponentCosted.Work) : ℕ :=
  3 * (w.inputPairs + w.closure.generated) + w.closure.records + 2 * w.closure.retired

section Update

universe u v z
variable {Q : Type u} {Label : Type v} {I : Type z}
variable [Fintype Q] [DecidableEq Q] [Fintype Label] [DecidableEq Label]
variable [DecidableEq I] [Fintype I]

theorem closure_nodes_paid {P : Label → Equiv.Perm Q} {orbit : Q → I}
    {d d' : ComponentMaintenance.Data Q I Label} {p p' : Q → Q} {s t : Q}
    {pairs : List (Q × Q)} {visits pops : ℕ} {w : ComponentCosted.Work}
    (h : ComponentCosted.CountedUpdate P orbit d p s t d' p' pairs visits pops w) :
    closureNodes w ≤ w.closure.primitiveSteps (Fintype.card Label) (2*w.closure.retired) := by
  cases h with
  | internal _ _ _ _ close _ _ =>
      have hc := close.counted.consumed
      unfold closureNodes Counters.primitiveSteps
      dsimp at hc ⊢
      omega
  | outgoing => simp [closureNodes, ComponentCosted.noClosure, Counters.primitiveSteps]

end Update

noncomputable section

universe u v
variable {Q : Type u} {Alphabet : Type v}
variable [Fintype Q] [DecidableEq Q] [Nonempty Q]
variable [Fintype Alphabet] [DecidableEq Alphabet]

/-- The same transitions as maintenance, with an additional exact cumulative
allocation counter. No memory bound is a constructor premise. -/
inductive Run (A : Automaton Q Alphabet) :
    RecognitionImplementation.Data A → (Q → Q) → MaintenanceRun.Totals → ℕ → Prop
  | initial : Run A (initialData A) id MaintenanceRun.zero 0
  | step {d d' : RecognitionImplementation.Data A} {p p' : Q → Q}
      {total : MaintenanceRun.Totals} {nodes : ℕ} {s t : Q}
      {pairs : List (Q × Q)} {visits pops : ℕ} {w : ComponentCosted.Work}
      (previous : Run A d p total nodes)
      (source : Sink (ComponentMaintenance.graph d) (component (ComponentMaintenance.graph d) s))
      (external : t ∉ component (ComponentMaintenance.graph d) s)
      (execution : MaintenanceRun.CountedUpdate d p s t d' p' pairs visits pops w) :
      Run A d' p' (MaintenanceRun.advance A d s t w visits pops total) (nodes+closureNodes w)

omit [Nonempty Q] in
theorem Run.maintenance {A : Automaton Q Alphabet} {d : RecognitionImplementation.Data A}
    {p : Q → Q} {total : MaintenanceRun.Totals} {nodes : ℕ} (h : Run A d p total nodes) :
    MaintenanceRun.Run A d p total := by
  induction h with
  | initial => exact .initial
  | step _ source external execution ih => exact .step ih source external execution

omit [Nonempty Q] in
theorem realize {A : Automaton Q Alphabet} {d : RecognitionImplementation.Data A}
    {p : Q → Q} {total : MaintenanceRun.Totals} (h : MaintenanceRun.Run A d p total) :
    ∃ nodes, Run A d p total nodes := by
  induction h with
  | initial => exact ⟨0,.initial⟩
  | step _ source external execution ih =>
      obtain ⟨nodes,hnodes⟩ := ih
      exact ⟨_,.step hnodes source external execution⟩

omit [Nonempty Q] in
theorem Run.paid {A : Automaton Q Alphabet} {d : RecognitionImplementation.Data A}
    {p : Q → Q} {total : MaintenanceRun.Totals} {nodes : ℕ} (h : Run A d p total nodes) :
    nodes ≤ total.closureWork := by
  induction h with
  | initial => rfl
  | step previous _ _ execution ih =>
      have hp := closure_nodes_paid execution
      change _ ≤ _ + _
      exact Nat.add_le_add ih hp

end
end SpaceAllocation
end CompleteReachability
