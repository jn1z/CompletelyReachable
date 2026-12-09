import CompleteReachability.ClosureImplementationInitialize
import Mathlib.Tactic.Ring

namespace CompleteReachability.ClosureImplementation

universe u v
variable {Q : Type u} {Label : Type v} [DecidableEq Q] [DecidableEq Label]

variable [Fintype Q] [Fintype Label]

noncomputable def batchRecords (s : State Q Label)
    (c : Components s.root s.machine.pending) : ℕ :=
  recordCount c.next c.vertices labels {s.machine with pending := []}

omit [Fintype Q] in
theorem batchRecords_le (s : State Q Label) (c : Components s.root s.machine.pending) :
    batchRecords s c ≤ 2 * Fintype.card Label * (active s.machine.pending).card := by
  simpa [batchRecords, labels, c.vertices_length] using recordCount_le c.next c.vertices
    labels {s.machine with pending := []}

omit [Fintype Q] in
theorem batch_generated_le {s : State Q Label} (c : Components s.root s.machine.pending) :
    (batch s c).machine.pending.length ≤ batchRecords s c := by
  simpa [batch, batchRecords] using labelPasses_pending_le_records c.next
    c.vertices labels (m := {s.machine with pending := []})

structure Counters where
  batches : ℕ
  vertices : ℕ
  records : ℕ
  generated : ℕ
  consumed : ℕ
  retired : ℕ
  deriving DecidableEq

/-- Instrumentation of the same execution rules.  Generated and consumed
pairs are counted at their actual queue boundaries. -/
inductive CountedRun : State Q Label → State Q Label → List (Q × Q) → Counters → Prop
  | done (s : State Q Label) (empty : s.machine.pending = []) :
      CountedRun s s [] ⟨0, 0, 0, 0, 0, 0⟩
  | step {s t : State Q Label} (c : Components s.root s.machine.pending)
      (nonempty : s.machine.pending ≠ []) {edges : List (Q × Q)} {w : Counters}
      (tail : CountedRun (batch s c) t edges w) :
      CountedRun s t (emitted c ++ edges)
        ⟨1 + w.batches, (active s.machine.pending).card + w.vertices,
          batchRecords s c + w.records, (batch s c).machine.pending.length + w.generated,
          s.machine.pending.length + w.consumed, (retired c).card + w.retired⟩

theorem CountedRun.run {s t : State Q Label} {edges : List (Q × Q)} {w : Counters}
    (h : CountedRun s t edges w) : CloseRun s t edges := by
  induction h with
  | done s he => exact .done s he
  | step c hn _ ih => exact .step c hn ih

theorem CountedRun.edge_length {s t : State Q Label} {edges : List (Q × Q)} {w : Counters}
    (h : CountedRun s t edges w) : edges.length = 2 * w.retired := by
  induction h with
  | done => rfl
  | step c _ _ ih =>
      simp only [List.length_append, emitted_length, ih]
      omega

/-- Every initial or generated pending pair is consumed exactly once by a
completed run, independently of its semantic invariants. -/
theorem CountedRun.consumed {s t : State Q Label}
    {edges : List (Q × Q)} {w : Counters} (h : CountedRun s t edges w) :
    w.consumed = s.machine.pending.length + w.generated := by
  induction h with
  | done s he => simp [he]
  | step c hn tail ih =>
      dsimp at ih ⊢
      omega

/-- Retirements count exactly the old roots that disappear, independently
of the transition and pending-pair invariants. -/
theorem CountedRun.retirement {s t : State Q Label}
    {edges : List (Q × Q)} {w : Counters} (h : CountedRun s t edges w) :
    w.retired + (roots t.root).card = (roots s.root).card := by
  have hlength := h.run.edge_length
  rw [h.edge_length] at hlength
  omega

theorem CloseRun.counted {s t : State Q Label} {edges : List (Q × Q)}
    (h : CloseRun s t edges) : ∃ w, CountedRun s t edges w := by
  induction h with
  | done s he => exact ⟨_, .done s he⟩
  | step c hn _ ih =>
      obtain ⟨w, hw⟩ := ih
      exact ⟨_, .step c hn hw⟩

structure Bounds (s t : State Q Label) (w : Counters) : Prop where
  retirement : w.retired + (roots t.root).card = (roots s.root).card
  vertices : w.vertices ≤ 2 * w.retired
  records : w.records ≤ 2 * Fintype.card Label * w.vertices
  generated : w.generated ≤ w.records
  consumed : w.consumed = s.machine.pending.length + w.generated
  batches : w.batches ≤ w.retired

/-- All amortized bounds follow from the actual detach/reinsert and queue
counts.  No linear-cost hypothesis is included in an execution. -/
theorem CountedRun.bounds {P : Label → Equiv.Perm Q} {s t : State Q Label}
    {edges : List (Q × Q)} {w : Counters} (h : CountedRun s t edges w)
    (hs : WellFormed P s) : Bounds s t w := by
  induction h with
  | done s he =>
      constructor <;> simp [he]
  | @step s t c hn edges w tail ih =>
      have hb := ih (batch_wellFormed hs c)
      have hp := roots_partition c
      have hv := active_card_le_twice_retired c hs.pendingRoots
      have hr := batchRecords_le s c
      have hg := batch_generated_le c
      have hd := roots_decrease c hs.pendingRoots hn
      have hret : (retired c).card ≥ 1 := by omega
      constructor
      · exact (CountedRun.step c hn tail).retirement
      · dsimp
        have := hb.vertices
        omega
      · dsimp
        have := hb.records
        nlinarith
      · dsimp
        have := hb.generated
        omega
      · exact (CountedRun.step c hn tail).consumed
      · dsimp
        have := hb.batches
        omega

/-- A conservative RAM primitive budget.  The literal Work/Equalities search consumes two adjacency entries and one
Work entry per pending pair (`PendingSearch.search_adjacency_pops`), plus
constant work per visited root (`PendingSearch.search_vertices`).  The
other summands charge slot reads, record detach/reinsert, AddPair writes,
star-edge writes, and loop overhead. -/
def Counters.primitiveSteps (w : Counters) (p edgeCount : ℕ) : ℕ :=
  3 * w.consumed + 3 * w.vertices + 2 * p * w.vertices +
    12 * w.records + 3 * w.generated + edgeCount + w.batches

theorem CountedRun.primitiveSteps_le {P : Label → Equiv.Perm Q} {s t : State Q Label}
    {edges : List (Q × Q)} {w : Counters} (h : CountedRun s t edges w)
    (hs : WellFormed P s) :
    w.primitiveSteps (Fintype.card Label) edges.length ≤
      3 * s.machine.pending.length + (76 * Fintype.card Label + 9) * w.retired := by
  have hb := h.bounds hs
  have hrec : w.records ≤ 4 * Fintype.card Label * w.retired := by
    calc
      w.records ≤ 2 * Fintype.card Label * w.vertices := hb.records
      _ ≤ 2 * Fintype.card Label * (2 * w.retired) := Nat.mul_le_mul_left _ hb.vertices
      _ = 4 * Fintype.card Label * w.retired := by ring
  unfold Counters.primitiveSteps
  rw [hb.consumed, h.edge_length]
  calc
    _ = 3 * s.machine.pending.length + 6 * w.generated +
        (3 + 2 * Fintype.card Label) * w.vertices + 12 * w.records +
        2 * w.retired + w.batches := by ring
    _ ≤ 3 * s.machine.pending.length + 18 * w.records +
        (3 + 2 * Fintype.card Label) * w.vertices + 3 * w.retired := by
      have := hb.generated
      have := hb.batches
      omega
    _ ≤ 3 * s.machine.pending.length + 18 * (4 * Fintype.card Label * w.retired) +
        (3 + 2 * Fintype.card Label) * (2 * w.retired) + 3 * w.retired := by
      have hv := Nat.mul_le_mul_left (3 + 2 * Fintype.card Label) hb.vertices
      omega
    _ = 3 * s.machine.pending.length + (76 * Fintype.card Label + 9) * w.retired := by ring

theorem CountedRun.retired_cost {P : Label → Equiv.Perm Q} {s t : State Q Label}
    {edges : List (Q × Q)} {w : Counters} (h : CountedRun s t edges w)
    (hs : WellFormed P s) :
    w.primitiveSteps (Fintype.card Label) edges.length ≤
      3 * s.machine.pending.length + 80 * (Fintype.card Label + 1) * w.retired := by
  apply (h.primitiveSteps_le hs).trans
  exact Nat.add_le_add_left (Nat.mul_le_mul_right w.retired (by omega)) _

theorem CountedRun.retired_le_pred [Nonempty Q] {P : Label → Equiv.Perm Q}
    {s t : State Q Label} {edges : List (Q × Q)} {w : Counters}
    (h : CountedRun s t edges w) (hs : WellFormed P s) : w.retired ≤ Fintype.card Q - 1 := by
  obtain ⟨q⟩ := ‹Nonempty Q›
  have ht := h.run.wellFormed hs
  have hmem : t.root q ∈ roots t.root := by simp [roots, ht.idempotent q]
  have hpos := Finset.card_pos.mpr ⟨t.root q, hmem⟩
  have hsum := h.retirement
  have hc : (roots s.root).card ≤ Fintype.card Q := Finset.card_le_univ _
  omega

theorem CountedRun.linear_cost {P : Label → Equiv.Perm Q} {s t : State Q Label}
    {edges : List (Q × Q)} {w : Counters} (h : CountedRun s t edges w)
    (hs : WellFormed P s) :
    w.primitiveSteps (Fintype.card Label) edges.length ≤
      3 * s.machine.pending.length + 80 * (Fintype.card Label + 1) * Fintype.card Q := by
  have hb := h.retirement
  have hc : (roots s.root).card ≤ Fintype.card Q := Finset.card_le_univ _
  have hr : w.retired ≤ Fintype.card Q := by omega
  exact (h.retired_cost hs).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left (80 * (Fintype.card Label + 1)) hr) _)

end CompleteReachability.ClosureImplementation
