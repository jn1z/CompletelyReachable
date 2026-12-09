import CompleteReachability.ComponentUpdateCorrect
import CompleteReachability.ComponentMarkReset

namespace CompleteReachability.ComponentMaintenance

universe u v w z
variable {Q : Type u} {I : Type v} {Γ : Type w} {Label : Type z}
variable [Group Γ] [MulAction Γ Q]
variable [DecidableEq Q] [DecidableEq I] [Fintype Q] [Fintype I]
variable [DecidableEq Label] [Fintype Label]

omit [DecidableEq Q] [DecidableEq I] [Fintype Q] [Fintype I] [DecidableEq Label] [Fintype Label] in
/-- The mathematical quotient successor is the actual retained outgoing slot;
Outgoing consequently does not perform a Representative query at each visit. -/
theorem Invariant.quotient_slots {P : Label → Equiv.Perm Q} {orbit : Q → I}
    {d : Data Q I Label} (h : Invariant (Γ := Γ) P orbit d) (b : Label) (x : Q) :
    d.fold.machine.out (b, d.fold.root x) = some (d.fold.root (P b x)) := by
  have himages : ClosureImplementation.ImageEq (ClosureImplementation.classes d.fold)
      (ClosureImplementation.Original P) (ClosureImplementation.Stored d.fold.machine) := by
    simpa only [ClosureImplementation.unresolved, h.quiescent,
      ClosureImplementation.pendingSetoid_nil] using h.fold_wellFormed.images
  exact ClosureImplementation.quotient_slots (fun _ _ => Iff.rfl)
    h.fold_wellFormed.rooted himages.1 b x

omit [DecidableEq Q] [DecidableEq I] [Fintype Q] [Fintype I] [DecidableEq Label] [Fintype Label] in
theorem Invariant.incoming_slots {P : Label → Equiv.Perm Q} {orbit : Q → I}
    {d : Data Q I Label} (h : Invariant (Γ := Γ) P orbit d) (b : Label) (x : Q) :
    d.fold.machine.incoming (b, d.fold.root (P b x)) = some (d.fold.root x) :=
  (h.fold_wellFormed.reciprocal _ _ _).mp (h.quotient_slots b x)

omit [DecidableEq Q] [DecidableEq I] [Fintype Q] [Fintype I] [DecidableEq Label] [Fintype Label] in
/-- Every actual stack entry has a current root in its first coordinate, so
the operational successor in the marked traversal is read directly from Out. -/
theorem outgoing_uses_slots {P : Label → Equiv.Perm Q}
    {orbit : Q → I} {d : Data Q I Label}
    (h : Invariant (Γ := Γ) P orbit d) (labels : List Label) (s t : Q)
    {pair : Q × Q}
    (hp : Path (Outgoing.CoupledEdge (rootOut d.fold.root P) (fun b => P b) labels)
      (d.fold.root s, t) pair) (b : Label) :
    d.fold.machine.out (b, pair.1) = some (rootOut d.fold.root P b pair.1) := by
  have hfixed := coupled_root_fixed h.fold_wellFormed.idempotent labels s t hp
  simpa only [hfixed, rootOut] using h.quotient_slots b pair.1

end CompleteReachability.ComponentMaintenance
