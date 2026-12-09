import CompleteReachability.ClosureImplementationComplete
import CompleteReachability.Representative

namespace CompleteReachability.ClosureImplementation

universe u v
variable {Q : Type u} {Label : Type v} [DecidableEq Q] [DecidableEq Label]

omit [DecidableEq Q] in
private theorem parent_fixed_of_root {p root : Q → Q}
    (hR : Representative.RootMap p root) {q : Q} (hq : root q = q) : p q = q := by
  have h := (hR q).1
  simpa only [hq] using h

theorem Components.parent_rootMap {p root : Q → Q} {pending : List (Q × Q)}
    (c : Components root pending) (hR : Representative.RootMap p root)
    (hp : PendingRoots root pending) :
    Representative.RootMap (Representative.linkBatch p c.next (active pending)) c.next := by
  have hi := hR.idempotent
  apply Representative.linkBatch_rootMap hR c.idempotent
  · exact fun q => parent_fixed_of_root hR (c.oldRoot q)
  · exact c.old_eq hi
  · exact fun q hq => parent_fixed_of_root hR (active_root hp hq)
  · exact fun q hq hn => c.inactive_fixed hp ((hR q).2.2 hq) hn

theorem Components.parent_value {p root : Q → Q} {pending : List (Q × Q)}
    (c : Components root pending) (hR : Representative.RootMap p root)
    (hp : PendingRoots root pending) {q : Q} (hq : root q = q) :
    Representative.linkBatch p c.next (active pending) q = c.next q := by
  by_cases ha : q ∈ active pending
  · simp [Representative.linkBatch, ha]
  · have hn := c.inactive_fixed hp hq ha
    simp [Representative.linkBatch, ha, parent_fixed_of_root hR hq, hn]

variable [Fintype Q] [Fintype Label]

omit [Fintype Q] in
theorem Components.parent_forest {p root : Q → Q} {pending : List (Q × Q)}
    (c : Components root pending) (hF : Representative.Forest p)
    (hR : Representative.RootMap p root) (hp : PendingRoots root pending) :
    Representative.Forest (Representative.linkBatch p c.next (active pending)) := by
  have hi := hR.idempotent
  apply Representative.linkBatch_forest hF hR c.idempotent
  · exact fun q => parent_fixed_of_root hR (c.oldRoot q)
  · exact c.old_eq hi
  · exact fun q hq => parent_fixed_of_root hR (active_root hp hq)
  · exact fun q hq hn => c.inactive_fixed hp ((hR q).2.2 hq) hn

/-- The Parent-array realization of a Close execution.  It writes only the
visited old roots; the per-label record rebasing reads exactly these new
parent values, by `Components.parent_value`. -/
inductive ParentRun : State Q Label → (Q → Q) → State Q Label → (Q → Q) →
    List (Q × Q) → Prop
  | done (s : State Q Label) (p : Q → Q) (empty : s.machine.pending = []) :
      ParentRun s p s p []
  | step {s t : State Q Label} {p p' : Q → Q}
      (c : Components s.root s.machine.pending) (nonempty : s.machine.pending ≠ [])
      {edges : List (Q × Q)}
      (tail : ParentRun (batch s c)
        (Representative.linkBatch p c.next (active s.machine.pending)) t p' edges) :
      ParentRun s p t p' (emitted c ++ edges)

theorem ParentRun.run {s t : State Q Label} {p p' : Q → Q} {edges : List (Q × Q)}
    (h : ParentRun s p t p' edges) : CloseRun s t edges := by
  induction h with
  | done s _ he => exact .done s he
  | step c hn _ ih => exact .step c hn ih

theorem ParentRun.forest_rootMap {P : Label → Equiv.Perm Q} {s t : State Q Label}
    {p p' : Q → Q} {edges : List (Q × Q)} (h : ParentRun s p t p' edges)
    (hs : WellFormed P s) (hF : Representative.Forest p) (hR : Representative.RootMap p s.root) :
    Representative.Forest p' ∧ Representative.RootMap p' t.root := by
  induction h with
  | done => exact ⟨hF, hR⟩
  | step c _ _ ih =>
      exact ih (batch_wellFormed hs c) (c.parent_forest hF hR hs.pendingRoots)
        (c.parent_rootMap hR hs.pendingRoots)

theorem CloseRun.parent_exists {s t : State Q Label} {edges : List (Q × Q)}
    (h : CloseRun s t edges) (p : Q → Q) : ∃ p', ParentRun s p t p' edges := by
  induction h generalizing p with
  | done s he => exact ⟨p, .done s p he⟩
  | step c hn _ ih =>
      obtain ⟨p', hp'⟩ := ih (Representative.linkBatch p c.next (active _))
      exact ⟨p', .step c hn hp'⟩

end CompleteReachability.ClosureImplementation
