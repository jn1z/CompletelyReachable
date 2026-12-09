import CompleteReachability.ComponentGraph

/-!
# The marked traversal in `Outgoing`

The stack is the usual explicit-stack implementation of the recursive routine:
mark the first coordinate, emit the pair, then visit the generator children.
Only the first coordinate is marked. The second coordinate is carried through
the same word and is not used to decide whether a node has been visited.

The execution relation below contains only these operational rules. Termination,
word provenance, complete coverage, absence of repeated emissions, and the exact
number of stack pops are theorems about this relation.
-/

namespace CompleteReachability.ComponentMaintenance.Outgoing

universe u v w
variable {Key : Type u} {Target : Type v} {Label : Type w}

structure State (Key : Type u) (Target : Type v) where
  marked : Finset Key
  todo : List (Key × Target)
  pairs : List (Key × Target)

def children (out : Label → Key → Key) (act : Label → Target → Target)
    (labels : List Label) (pair : Key × Target) : List (Key × Target) :=
  labels.map (fun b => (out b pair.1, act b pair.2))

def CoupledEdge (out : Label → Key → Key) (act : Label → Target → Target)
    (labels : List Label) : Graph (Key × Target) :=
  fun pair next => ∃ b ∈ labels, next = (out b pair.1, act b pair.2)

def KeyEdge (out : Label → Key → Key) (labels : List Label) : Graph Key :=
  fun u v => ∃ b ∈ labels, v = out b u

variable [DecidableEq Key]

def skipped (marked : Finset Key) (rest pairs : List (Key × Target)) : State Key Target :=
  ⟨marked, rest, pairs⟩

def visited (out : Label → Key → Key) (act : Label → Target → Target)
    (labels : List Label) (marked : Finset Key) (pair : Key × Target)
    (rest pairs : List (Key × Target)) : State Key Target :=
  ⟨insert pair.1 marked, children out act labels pair ++ rest, pair :: pairs⟩

/-- A literal stack execution, with separate counts for first visits and pops. -/
inductive Run (out : Label → Key → Key) (act : Label → Target → Target)
    (labels : List Label) : State Key Target → State Key Target → ℕ → ℕ → Prop
  | done (marked : Finset Key) (pairs : List (Key × Target)) :
      Run out act labels ⟨marked, [], pairs⟩ ⟨marked, [], pairs⟩ 0 0
  | skip {marked : Finset Key} {pair : Key × Target} {rest pairs : List (Key × Target)}
      {final : State Key Target} {visits pops : ℕ} (already : pair.1 ∈ marked)
      (next : Run out act labels (skipped marked rest pairs) final visits pops) :
      Run out act labels ⟨marked, pair :: rest, pairs⟩ final visits (pops + 1)
  | visit {marked : Finset Key} {pair : Key × Target} {rest pairs : List (Key × Target)}
      {final : State Key Target} {visits pops : ℕ} (fresh : pair.1 ∉ marked)
      (next : Run out act labels (visited out act labels marked pair rest pairs)
        final visits pops) :
      Run out act labels ⟨marked, pair :: rest, pairs⟩ final (visits + 1) (pops + 1)

theorem Run.finished {out : Label → Key → Key} {act : Label → Target → Target}
    {labels : List Label} {initial final : State Key Target} {visits pops : ℕ}
    (run : Run out act labels initial final visits pops) : final.todo = [] := by
  induction run with
  | done => rfl
  | skip _ _ ih => exact ih
  | visit _ _ ih => exact ih

theorem Run.counts {out : Label → Key → Key} {act : Label → Target → Target}
    {labels : List Label} {initial final : State Key Target} {visits pops : ℕ}
    (run : Run out act labels initial final visits pops) :
    final.marked.card = initial.marked.card + visits ∧
    final.pairs.length = initial.pairs.length + visits ∧
    pops = initial.todo.length + labels.length * visits := by
  induction run with
  | done => simp
  | @skip marked pair rest pairs final visits pops already next ih =>
      simpa only [skipped, List.length_cons] using
        (show final.marked.card = marked.card + visits ∧
          final.pairs.length = pairs.length + visits ∧
          pops + 1 = (pair :: rest).length + labels.length * visits from by
          obtain ⟨hm, hp, hc⟩ := ih
          exact ⟨hm, hp, by simp only [skipped, List.length_cons] at hc ⊢; omega⟩)
  | @visit marked pair rest pairs final visits pops fresh next ih =>
      obtain ⟨hm, hp, hc⟩ := ih
      simp only [visited, children, Finset.card_insert_of_notMem fresh,
        List.length_append, List.length_map, List.length_cons] at hm hp hc ⊢
      refine ⟨by omega, by omega, ?_⟩
      rw [Nat.mul_add, Nat.mul_one]
      omega

def Pending (state : State Key Target) (u : Key) : Prop :=
  u ∈ state.marked ∨ ∃ z, (u, z) ∈ state.todo

omit [DecidableEq Key] in
theorem pending_skip {marked : Finset Key} {pair : Key × Target}
    {rest pairs : List (Key × Target)} (already : pair.1 ∈ marked) {u : Key}
    (h : Pending ⟨marked, pair :: rest, pairs⟩ u) :
    Pending (skipped marked rest pairs) u := by
  rcases h with h | ⟨z, h⟩
  · exact Or.inl h
  · rcases List.mem_cons.mp h with h | h
    · have hu : u = pair.1 := congrArg Prod.fst h
      exact Or.inl (hu.symm ▸ already)
    · exact Or.inr ⟨z, h⟩

theorem pending_visit {out : Label → Key → Key} {act : Label → Target → Target}
    {labels : List Label} {marked : Finset Key} {pair : Key × Target}
    {rest pairs : List (Key × Target)} {u : Key}
    (h : Pending ⟨marked, pair :: rest, pairs⟩ u) :
    Pending (visited out act labels marked pair rest pairs) u := by
  rcases h with h | ⟨z, h⟩
  · exact Or.inl (Finset.mem_insert_of_mem h)
  · rcases List.mem_cons.mp h with h | h
    · have hu : u = pair.1 := congrArg Prod.fst h
      exact Or.inl (hu.symm ▸ Finset.mem_insert_self pair.1 marked)
    · exact Or.inr ⟨z, List.mem_append.mpr (Or.inr h)⟩

structure Invariant (out : Label → Key → Key) (act : Label → Target → Target)
    (labels : List Label) (seed : Key × Target) (state : State Key Target) : Prop where
  seed_pending : Pending state seed.1
  frontier : ∀ u ∈ state.marked, ∀ b ∈ labels, Pending state (out b u)
  marked_pairs : ∀ u, u ∈ state.marked ↔ ∃ z, (u, z) ∈ state.pairs
  distinct_pairs : (state.pairs.map Prod.fst).Nodup
  todo_provenance : ∀ pair ∈ state.todo, Path (CoupledEdge out act labels) seed pair
  pair_provenance : ∀ pair ∈ state.pairs, Path (CoupledEdge out act labels) seed pair

omit [DecidableEq Key] in
theorem invariant_start (out : Label → Key → Key) (act : Label → Target → Target)
    (labels : List Label) (seed : Key × Target) :
    Invariant out act labels seed ⟨∅, [seed], []⟩ := by
  constructor
  · exact Or.inr ⟨seed.2, by simp⟩
  · simp
  · simp
  · simp
  · intro pair hp
    have heq : pair = seed := by simpa using hp
    subst pair
    exact .refl
  · simp

omit [DecidableEq Key] in
theorem invariant_skip {out : Label → Key → Key} {act : Label → Target → Target}
    {labels : List Label} {seed pair : Key × Target} {marked : Finset Key}
    {rest pairs : List (Key × Target)} (already : pair.1 ∈ marked)
    (h : Invariant out act labels seed ⟨marked, pair :: rest, pairs⟩) :
    Invariant out act labels seed (skipped marked rest pairs) := by
  refine ⟨pending_skip already h.seed_pending, ?_, h.marked_pairs,
    h.distinct_pairs, ?_, h.pair_provenance⟩
  · intro u hu b hb
    exact pending_skip already (h.frontier u hu b hb)
  · intro p hp
    exact h.todo_provenance p (List.mem_cons_of_mem pair hp)

theorem invariant_visit {out : Label → Key → Key} {act : Label → Target → Target}
    {labels : List Label} {seed pair : Key × Target} {marked : Finset Key}
    {rest pairs : List (Key × Target)} (fresh : pair.1 ∉ marked)
    (h : Invariant out act labels seed ⟨marked, pair :: rest, pairs⟩) :
    Invariant out act labels seed (visited out act labels marked pair rest pairs) := by
  refine ⟨pending_visit h.seed_pending, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu b hb
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact Or.inr ⟨act b pair.2, List.mem_append.mpr
        (Or.inl (List.mem_map.mpr ⟨b, hb, rfl⟩))⟩
    · exact pending_visit (h.frontier u hu b hb)
  · intro u
    constructor
    · intro hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact ⟨pair.2, List.mem_cons_self⟩
      · obtain ⟨z, hz⟩ := (h.marked_pairs u).mp hu
        exact ⟨z, List.mem_cons_of_mem pair hz⟩
    · rintro ⟨z, hz⟩
      rcases List.mem_cons.mp hz with hz | hz
      · have hu : u = pair.1 := congrArg Prod.fst hz
        exact hu.symm ▸ Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem ((h.marked_pairs u).mpr ⟨z, hz⟩)
  · change (pair.1 :: pairs.map Prod.fst).Nodup
    apply List.nodup_cons.mpr
    refine ⟨?_, h.distinct_pairs⟩
    intro hm
    obtain ⟨p, hp, heq⟩ := List.mem_map.mp hm
    exact fresh ((h.marked_pairs pair.1).mpr ⟨p.2, heq ▸ hp⟩)
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp
      exact (h.todo_provenance pair List.mem_cons_self).tail ⟨b, hb, rfl⟩
    · exact h.todo_provenance p (List.mem_cons_of_mem pair hp)
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h.todo_provenance p List.mem_cons_self
    · exact h.pair_provenance p hp

theorem Run.invariant {out : Label → Key → Key} {act : Label → Target → Target}
    {labels : List Label} {seed : Key × Target} {initial final : State Key Target}
    {visits pops : ℕ} (run : Run out act labels initial final visits pops)
    (h : Invariant out act labels seed initial) : Invariant out act labels seed final := by
  induction run with
  | done => exact h
  | skip already next ih => exact ih (invariant_skip already h)
  | visit fresh next ih => exact ih (invariant_visit fresh h)

omit [DecidableEq Key] in
theorem final_coverage {out : Label → Key → Key} {act : Label → Target → Target}
    {labels : List Label} {seed : Key × Target} {final : State Key Target}
    (h : Invariant out act labels seed final) (finished : final.todo = [])
    {u : Key} (hu : Path (KeyEdge out labels) seed.1 u) : u ∈ final.marked := by
  have pending_marked : ∀ v, Pending final v → v ∈ final.marked := by
    intro v hv
    rcases hv with hv | ⟨z, hz⟩
    · exact hv
    · simp only [finished, List.not_mem_nil] at hz
  induction hu with
  | refl => exact pending_marked seed.1 h.seed_pending
  | @tail v w _ hvw ih =>
      obtain ⟨b, hb, rfl⟩ := hvw
      exact pending_marked (out b v) (h.frontier v ih b hb)

variable [keyFinite : Fintype Key]

def fuel (labels : List Label) (state : State Key Target) : ℕ :=
  (Fintype.card Key - state.marked.card) * (labels.length + 1) + state.todo.length

theorem fuel_visit_lt (out : Label → Key → Key) (act : Label → Target → Target)
    (labels : List Label) (marked : Finset Key) (pair : Key × Target)
    (rest pairs : List (Key × Target)) (fresh : pair.1 ∉ marked) :
    fuel labels (visited out act labels marked pair rest pairs) <
      fuel labels (⟨marked, pair :: rest, pairs⟩ : State Key Target) := by
  have hbound := Finset.card_le_univ (insert pair.1 marked)
  rw [Finset.card_insert_of_notMem fresh] at hbound
  have hsub : Fintype.card Key - marked.card =
      (Fintype.card Key - (marked.card + 1)) + 1 := by omega
  simp only [fuel, visited, children, Finset.card_insert_of_notMem fresh,
    List.length_append, List.length_map, List.length_cons]
  rw [hsub, Nat.add_mul, Nat.one_mul]
  omega

omit keyFinite in
/-- The marked traversal always terminates, even when generator edges cycle. -/
theorem exists_run [finiteKeys : Fintype Key] (out : Label → Key → Key) (act : Label → Target → Target)
    (labels : List Label) (initial : State Key Target) :
    ∃ final visits pops, Run out act labels initial final visits pops := by
  classical
  rcases initial with ⟨marked, todo, pairs⟩
  cases todo with
  | nil => exact ⟨_, 0, 0, .done marked pairs⟩
  | cons pair rest =>
      by_cases h : pair.1 ∈ marked
      · obtain ⟨final, visits, pops, run⟩ :=
          exists_run out act labels (skipped marked rest pairs)
        exact ⟨final, visits, pops + 1, .skip h run⟩
      · obtain ⟨final, visits, pops, run⟩ :=
          exists_run out act labels (visited out act labels marked pair rest pairs)
        exact ⟨final, visits + 1, pops + 1, .visit h run⟩
termination_by fuel labels initial
decreasing_by
  · simp only [fuel, skipped, List.length_cons]
    omega
  · exact fuel_visit_lt out act labels marked pair rest pairs h

/-- Exact correctness and cost contract obtained from the operational run. -/
theorem run_from_seed (out : Label → Key → Key) (act : Label → Target → Target)
    (labels : List Label) (seed : Key × Target) :
    ∃ final visits pops,
      Run out act labels ⟨∅, [seed], []⟩ final visits pops ∧
      final.todo = [] ∧
      Invariant out act labels seed final ∧
      final.pairs.length = visits ∧ visits ≤ Fintype.card Key ∧
      pops = 1 + labels.length * visits ∧
      (∀ u, Path (KeyEdge out labels) seed.1 u → ∃ z, (u, z) ∈ final.pairs) := by
  obtain ⟨final, visits, pops, run⟩ := exists_run out act labels ⟨∅, [seed], []⟩
  have hinv := run.invariant (invariant_start out act labels seed)
  have hcounts := run.counts
  simp only [Finset.card_empty, List.length_nil, List.length_cons, zero_add] at hcounts
  refine ⟨final, visits, pops, run, run.finished, hinv, hcounts.2.1,
    ?_, hcounts.2.2, ?_⟩
  · rw [← hcounts.1]
    exact Finset.card_le_univ _
  · intro u hu
    exact (hinv.marked_pairs u).mp (final_coverage hinv run.finished hu)

end CompleteReachability.ComponentMaintenance.Outgoing
