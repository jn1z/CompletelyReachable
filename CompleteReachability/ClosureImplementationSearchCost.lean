import CompleteReachability.ClosureImplementationSearchPending
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace CompleteReachability.ClosureImplementation.PendingSearch

universe u
variable {Q : Type u} [DecidableEq Q]

/-- Physical consumption of the Equalities lists in the queue's order. -/
def drain : (Q → List Q) → List Q → Q → List Q
  | adj, [] => adj
  | adj, q :: rest => drain (Function.update adj q []) rest

/-- One pop per remaining adjacency entry, counted before clearing its list. -/
def drainCost : (Q → List Q) → List Q → ℕ
  | _, [] => 0
  | adj, q :: rest => (adj q).length + drainCost (Function.update adj q []) rest

theorem drain_apply (adj : Q → List Q) (processed : List Q) (q : Q) :
    drain adj processed q = if q ∈ processed then [] else adj q := by
  induction processed generalizing adj with
  | nil => simp [drain]
  | cons v rest ih =>
      rw [drain, ih]
      by_cases hqv : q = v <;> by_cases hqr : q ∈ rest <;>
        simp [hqv, hqr, Function.update]

/-- Clearing a list makes later visits free, so the exact cost depends only
on the set of processed vertices. Repeated visits need no extra hypothesis. -/
theorem drainCost_eq_sum (adj : Q → List Q) (processed : List Q) :
    drainCost adj processed = ∑ q ∈ processed.toFinset, (adj q).length := by
  induction processed generalizing adj with
  | nil => simp [drainCost]
  | cons q rest ih =>
      rw [drainCost, ih, List.toFinset_cons]
      simp_rw [Function.apply_update (fun _ (xs : List Q) => xs.length)]
      by_cases hq : q ∈ rest.toFinset
      · rw [Finset.insert_eq_of_mem hq, Finset.sum_update_of_mem hq]
        simpa only [List.length_nil, zero_add] using
          (Finset.sum_eq_add_sum_sdiff_singleton_of_mem hq (fun x => (adj x).length)).symm
      · rw [Finset.sum_update_of_notMem hq, Finset.sum_insert hq]

theorem drainCost_of_nodup (adj : Q → List Q) (processed : List Q)
    (hn : processed.Nodup) :
    drainCost adj processed = (processed.map (fun q => (adj q).length)).sum :=
  (drainCost_eq_sum adj processed).trans (List.sum_toFinset _ hn)

theorem list_sum_eq_finset_sum (f : Q → ℕ) (xs : List Q) (hn : xs.Nodup) :
    (xs.map f).sum = ∑ q ∈ xs.toFinset, f q :=
  (List.sum_toFinset f hn).symm

theorem neighbors_eq_nil_of_inactive {pairs : List (Q × Q)} {q : Q}
    (hq : q ∉ active pairs) : neighbors pairs q = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  exact fun w hw => hq (neighbors_active hw).1

/-- At a Work boundary, lists of marked vertices have already been drained.
Since every Work seed was incident to its queued pair, the paper's test
Equalities[u]=[] is exactly the marked test in `WorkRun`. -/
theorem work_skip_test {pairs : List (Q × Q)} {s : State Q}
    (hs : Shape s) {u : Q} (hu : u ∈ pairs.map Prod.fst) :
    drain (neighbors pairs) s.vertices u = [] ↔ u ∈ s.seen := by
  have hnonempty : neighbors pairs u ≠ [] := by
    obtain ⟨pair, hp, rfl⟩ := List.mem_map.mp hu
    intro hempty
    have hm : pair.2 ∈ neighbors pairs pair.1 :=
      (mem_neighbors pairs _ _).mpr (Or.inl hp)
    simp only [hempty, List.not_mem_nil] at hm
  rw [drain_apply]
  by_cases hv : u ∈ s.vertices
  · simp [hv, (hs.seen u).mpr hv]
  · have hn : u ∉ s.seen := fun h => hv ((hs.seen u).mp h)
    simp [hv, hnonempty, hn]

/-- Resetting the marks by iterating exactly the Vertices array. -/
def clearMarks : Finset Q → List Q → Finset Q
  | marked, [] => marked
  | marked, v :: rest => clearMarks (marked.erase v) rest

theorem mem_clearMarks (marked : Finset Q) (vertices : List Q) (q : Q) :
    q ∈ clearMarks marked vertices ↔ q ∈ marked ∧ q ∉ vertices := by
  induction vertices generalizing marked with
  | nil => simp [clearMarks]
  | cons v rest ih =>
      simp only [clearMarks, ih, Finset.mem_erase, List.mem_cons, not_or]
      tauto

theorem search_clear_marks {pairs : List (Q × Q)} {t : State Q} {processed : List Q}
    (h : WorkRun (neighbors pairs) initial (pairs.map Prod.fst) t processed) :
    clearMarks t.seen t.vertices = ∅ := by
  ext q
  rw [mem_clearMarks, (h.shape initial_shape).seen]
  simp

/-- AddPair's two actual adjacency pushes agree with the pair-list
representation consumed by the searched closure. -/
theorem neighbors_push {pairs : List (Q × Q)} {x y : Q} (hxy : x ≠ y) :
    neighbors ((x, y) :: pairs) =
      Function.update (Function.update (neighbors pairs) x (y :: neighbors pairs x))
        y (x :: neighbors pairs y) := by
  funext q
  by_cases hqx : q = x
  · subst q
    simp [neighbors, Function.update, hxy]
  · by_cases hqy : q = y
    · subst q
      simp [neighbors, Function.update, Ne.symm hxy]
    · simp [neighbors, Function.update, hqx, hqy]

variable [Fintype Q]

theorem total_adjacency_entries (pairs : List (Q × Q)) :
    (∑ q : Q, (neighbors pairs q).length) = 2 * pairs.length := by
  induction pairs with
  | nil => simp [neighbors]
  | cons pair rest ih =>
      rcases pair with ⟨x, y⟩
      simp only [neighbors, List.length_append, List.length_cons]
      have hlen (p : Prop) [Decidable p] (q : Q) :
          (if p then [q] else []).length = if p then 1 else 0 := by
        by_cases hp : p <;> simp [hp]
      simp_rw [hlen]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ih]
      simp
      omega

/-- Every pending adjacency entry is consumed exactly once. -/
theorem search_adjacency_pops {pairs : List (Q × Q)} {t : State Q} {processed : List Q}
    (h : WorkRun (neighbors pairs) initial (pairs.map Prod.fst) t processed) :
    drainCost (neighbors pairs) processed = 2 * pairs.length := by
  obtain ⟨_, hset, hp⟩ := search_vertices h
  subst processed
  rw [drainCost_eq_sum, hset]
  have heq : (∑ q ∈ active pairs, (neighbors pairs q).length) =
      ∑ q : Q, (neighbors pairs q).length := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro q _ hq
    rw [neighbors_eq_nil_of_inactive hq]
    rfl
  rw [heq, total_adjacency_entries]

omit [Fintype Q] in
theorem search_no_equalities_remain {pairs : List (Q × Q)} {t : State Q}
    {processed : List Q}
    (h : WorkRun (neighbors pairs) initial (pairs.map Prod.fst) t processed) :
    drain (neighbors pairs) processed = fun _ => [] := by
  obtain ⟨hn, hset, hp⟩ := search_vertices h
  funext q
  rw [drain_apply]
  by_cases hq : q ∈ processed
  · simp [hq]
  · have hqa : q ∉ active pairs := by
      rw [← hset, List.mem_toFinset, ← hp]
      exact hq
    simp [hq, neighbors_eq_nil_of_inactive hqa]

omit [DecidableEq Q] [Fintype Q] in
/-- The input Work list contributes exactly one outer pop per AddPair. -/
theorem work_pop_count (pairs : List (Q × Q)) : (pairs.map Prod.fst).length = pairs.length :=
  by simp

/-- Exact search charges: Work pops, Equalities pops, marked vertices, and
bidirectional star writes; all are derived from the literal search trace. -/
theorem search_cost {root : Q → Q} {pairs : List (Q × Q)} {t : State Q}
    {processed : List Q} (hid : ∀ q, root (root q) = root q)
    (hp : PendingRoots root pairs)
    (h : WorkRun (neighbors pairs) initial (pairs.map Prod.fst) t processed) :
    (pairs.map Prod.fst).length + drainCost (neighbors pairs) processed +
      processed.length + (outputEdges t).length ≤
      3 * pairs.length + 4 * (retired (searchComponents hid hp h)).card := by
  have hv := search_vertices h
  have hc : processed.length = (active pairs).card := by
    rw [hv.2.2, ← List.toFinset_card_of_nodup hv.1, hv.2.1]
  have ha := active_card_le_twice_retired (searchComponents hid hp h) hp
  rw [work_pop_count, search_adjacency_pops h, hc, outputEdges_length, search_link_count hid hp h]
  omega

end CompleteReachability.ClosureImplementation.PendingSearch
