import CompleteReachability.ClosureImplementationSearch

namespace CompleteReachability.ClosureImplementation.PendingSearch

universe u
variable {Q : Type u} [DecidableEq Q]

structure Complete (adj : Q → List Q) (s : State Q) : Prop where
  closed : Closed adj s.seen
  sound : ∀ q, Connected adj q (s.parent q)
  outside : ∀ q, q ∉ s.seen → s.parent q = q
  uniform : ∀ x ∈ s.seen, ∀ y, Connected adj x y → s.parent x = s.parent y

def initial : State Q := ⟨∅, id, [], []⟩

omit [DecidableEq Q] in
theorem initial_complete (adj : Q → List Q) : Complete adj (initial : State Q) := by
  refine ⟨by simp [Closed, initial], ?_, ?_, by simp [initial]⟩
  · exact fun q => (Connected adj).refl q
  · exact fun _ _ => rfl

/-- A completed FIFO search marks precisely one previously unmarked
connected component and assigns every discovered vertex to its first root. -/
theorem Flood.component {adj : Q → List Q}
    (hsym : ∀ x y, y ∈ adj x → x ∈ adj y)
    {s t : State Q} {u : Q} {fresh processed : List Q}
    (h : Flood adj u (start u s) [u] t fresh processed)
    (hs : Complete adj s) (hu : u ∉ s.seen) :
    Complete adj t ∧
      (∀ q, q ∈ t.seen ↔ q ∈ s.seen ∨ Connected adj u q) ∧
      (∀ q, q ∈ fresh ↔ Connected adj u q ∧ q ≠ u) := by
  classical
  have hf := h.facts
  have hi := h.frontier (frontier_start hs.closed)
  have hclosed : Closed adj t.seen := by
    intro q hq w hw
    exact (hi.frontier q hq).resolve_left (by simp) w hw
  have hseen (q : Q) : q ∈ t.seen ↔ q ∈ s.seen ∨ Connected adj u q := by
    constructor
    · exact hi.source q
    · rintro (hq | hq)
      · exact hi.old_subset hq
      · exact (closed_connected hsym hclosed hq).mp hi.seed
  have hdisjoint {q : Q} (hq : Connected adj u q) : q ∉ s.seen := by
    intro hqold
    exact hu ((closed_connected hsym hs.closed hq).mpr hqold)
  have hfresh (q : Q) : q ∈ fresh ↔ Connected adj u q ∧ q ≠ u := by
    constructor
    · intro hq
      have hn := hf.disjoint q hq
      have hqseen := (hf.seen q).mpr (Or.inr hq)
      have hconn : Connected adj u q := (hseen q).mp hqseen |>.resolve_left
        (fun h => hn (Finset.mem_insert_of_mem h))
      exact ⟨hconn, fun hqu => hn (hqu ▸ Finset.mem_insert_self u s.seen)⟩
    · rintro ⟨hq, hqu⟩
      have hqseen := (hseen q).mpr (Or.inr hq)
      rcases (hf.seen q).mp hqseen with hqold | hqnew
      · rcases Finset.mem_insert.mp hqold with hqu' | hqold
        · exact False.elim (hqu hqu')
        · exact False.elim (hdisjoint hq hqold)
      · exact hqnew
  have hp (q : Q) : t.parent q = if Connected adj u q then u else s.parent q := by
    rw [hf.parent]
    by_cases hq : Connected adj u q
    · by_cases hqu : q = u
      · subst q
        have hnot : u ∉ fresh := by simp [hfresh]
        simp [hnot, PendingSearch.start, hs.outside u hu]
      · simp [((hfresh q).mpr ⟨hq, hqu⟩), hq]
    · have hnot : q ∉ fresh := fun h => hq ((hfresh q).mp h).1
      simp [hnot, hq, PendingSearch.start]
  refine ⟨⟨hclosed, ?_, ?_, ?_⟩, hseen, hfresh⟩
  · intro q
    rw [hp]
    split
    · exact (Connected adj).symm ‹_›
    · exact hs.sound q
  · intro q hq
    have hnot := (not_or.mp (fun h => hq ((hseen q).mpr h)))
    simp [hp, hnot.2, hs.outside q hnot.1]
  · intro x hx y hxy
    rcases (hseen x).mp hx with hx | hx
    · have hy := (closed_connected hsym hs.closed hxy).mp hx
      have hnx : ¬Connected adj u x := fun h => hdisjoint h hx
      have hny : ¬Connected adj u y := fun h => hdisjoint h hy
      simpa [hp, hnx, hny] using hs.uniform x hx y hxy
    · have hy := (Connected adj).trans hx hxy
      simp [hp, hx, hy]

structure Shape (s : State Q) : Prop where
  vertices : s.vertices.Nodup
  seen : ∀ q, q ∈ s.seen ↔ q ∈ s.vertices
  targets : (s.links.map Prod.snd).Nodup
  links : ∀ pair ∈ s.links,
    pair.1 ∈ s.seen ∧ pair.2 ∈ s.seen ∧
      s.parent pair.1 = pair.1 ∧ s.parent pair.2 = pair.1 ∧ pair.1 ≠ pair.2
  changed : ∀ q, s.parent q ≠ q → ∃ u, (u, q) ∈ s.links

omit [DecidableEq Q] in
theorem initial_shape : Shape (initial : State Q) := by
  constructor <;> simp [initial]

theorem Shape.outside {s : State Q} (h : Shape s) {q : Q} (hq : q ∉ s.seen) :
    s.parent q = q := by
  by_contra hn
  obtain ⟨u, hu⟩ := h.changed q hn
  exact hq (h.links (u, q) hu).2.1

theorem Shape.start {s : State Q} (h : Shape s) {u : Q} (hu : u ∉ s.seen) :
    Shape (start u s) := by
  have hun : u ∉ s.vertices := fun hx => hu ((h.seen u).mpr hx)
  refine ⟨by simp [PendingSearch.start, List.nodup_append', h.vertices, hun], ?_, h.targets, ?_, h.changed⟩
  · intro q
    simp only [PendingSearch.start, Finset.mem_insert, List.mem_append, List.mem_singleton, h.seen]
    exact or_comm
  · intro pair hp
    have hv := h.links pair hp
    exact ⟨Finset.mem_insert_of_mem hv.1, Finset.mem_insert_of_mem hv.2.1,
      hv.2.2⟩

theorem Shape.discover {s : State Q} (h : Shape s) {u w : Q}
    (hu : u ∈ s.seen) (huf : s.parent u = u) (hw : w ∉ s.seen) :
    Shape (discover u w s) := by
  have huw : u ≠ w := fun heq => hw (heq ▸ hu)
  have hwv : w ∉ s.vertices := fun hx => hw ((h.seen w).mpr hx)
  have hwt : w ∉ s.links.map Prod.snd := by
    intro hx
    obtain ⟨pair, hp, heq⟩ := List.mem_map.mp hx
    exact hw (heq ▸ (h.links pair hp).2.1)
  refine ⟨by simp [PendingSearch.discover, List.nodup_append', h.vertices, hwv], ?_, ?_, ?_, ?_⟩
  · intro q
    simp only [PendingSearch.discover, Finset.mem_insert, List.mem_append, List.mem_singleton, h.seen]
    exact or_comm
  · simp [PendingSearch.discover, List.nodup_append', h.targets, hwt]
  · intro pair hp
    rcases List.mem_append.mp hp with hp | hp
    · have hv := h.links pair hp
      have hn₁ : pair.1 ≠ w := fun heq => hw (heq ▸ hv.1)
      have hn₂ : pair.2 ≠ w := fun heq => hw (heq ▸ hv.2.1)
      refine ⟨Finset.mem_insert_of_mem hv.1, Finset.mem_insert_of_mem hv.2.1, ?_, ?_, hv.2.2.2.2⟩
      · simpa [PendingSearch.discover, Function.update, hn₁] using hv.2.2.1
      · simpa [PendingSearch.discover, Function.update, hn₂] using hv.2.2.2.1
    · have heq := List.mem_singleton.mp hp
      subst pair
      simp [PendingSearch.discover, Function.update, huw, hu, huf]
  · intro q hq
    by_cases hqw : q = w
    · subst q
      exact ⟨u, List.mem_append_right _ (List.mem_singleton_self _)⟩
    · have hold : s.parent q ≠ q := by simpa [PendingSearch.discover, Function.update, hqw] using hq
      obtain ⟨v, hv⟩ := h.changed q hold
      exact ⟨v, List.mem_append_left _ hv⟩

theorem Scan.shape {u : Q} {s t : State Q} {input fresh : List Q}
    (h : Scan u s input t fresh) (hs : Shape s) (hu : u ∈ s.seen)
    (huf : s.parent u = u) : Shape t := by
  induction h with
  | done => exact hs
  | skip _ _ ih => exact ih hs hu huf
  | @visit s t w rest fresh hw tail ih =>
      have huw : u ≠ w := fun heq => hw (heq ▸ hu)
      exact ih (hs.discover hu huf hw) (Finset.mem_insert_of_mem hu)
        (by simp [PendingSearch.discover, Function.update, huw, huf])

theorem Flood.shape {adj : Q → List Q} {u : Q} {s t : State Q}
    {todo fresh processed : List Q} (h : Flood adj u s todo t fresh processed)
    (hs : Shape s) (hu : u ∈ s.seen) (huf : s.parent u = u) : Shape t :=
  h.scan.shape hs hu huf

/-- The outer Work loop.  At its boundaries all previously marked
components have had their Equalities lists fully consumed. -/
inductive WorkRun (adj : Q → List Q) : State Q → List Q → State Q → List Q → Prop
  | done (s) : WorkRun adj s [] s []
  | skip {s t u work processed} (marked : u ∈ s.seen)
      (tail : WorkRun adj s work t processed) : WorkRun adj s (u :: work) t processed
  | component {s mid t u work fresh first later} (unmarked : u ∉ s.seen)
      (flood : Flood adj u (start u s) [u] mid fresh first)
      (tail : WorkRun adj mid work t later) :
      WorkRun adj s (u :: work) t (first ++ later)

theorem WorkRun.complete {adj : Q → List Q}
    (hsym : ∀ x y, y ∈ adj x → x ∈ adj y)
    {s t : State Q} {work processed : List Q} (h : WorkRun adj s work t processed)
    (hs : Complete adj s) : Complete adj t := by
  induction h with
  | done => exact hs
  | skip _ _ ih => exact ih hs
  | component hu hf _ ih => exact ih (hf.component hsym hs hu).1

theorem WorkRun.shape {adj : Q → List Q} {s t : State Q} {work processed : List Q}
    (h : WorkRun adj s work t processed) (hs : Shape s) : Shape t := by
  induction h with
  | done => exact hs
  | skip _ _ ih => exact ih hs
  | component hu hf _ ih =>
      exact ih (hf.shape (hs.start hu) (Finset.mem_insert_self _ _) (hs.outside hu))

theorem WorkRun.seen_mono {adj : Q → List Q} {s t : State Q} {work processed : List Q}
    (h : WorkRun adj s work t processed) : s.seen ⊆ t.seen := by
  induction h with
  | done => exact Finset.Subset.refl _
  | skip _ _ ih => exact ih
  | component _ hf _ ih =>
      intro q hq
      exact ih ((hf.facts.seen q).mpr (Or.inl (Finset.mem_insert_of_mem hq)))

theorem WorkRun.covered {adj : Q → List Q} {s t : State Q} {work processed : List Q}
    (h : WorkRun adj s work t processed) : ∀ q ∈ work, q ∈ t.seen := by
  induction h with
  | done => simp
  | @skip s t u work processed hu tail ih =>
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact tail.seen_mono hu
      · exact ih q hq
  | @component s mid t u work fresh first later hu flood tail ih =>
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact tail.seen_mono ((flood.facts.seen _).mpr (Or.inl (Finset.mem_insert_self _ _)))
      · exact ih q hq

theorem WorkRun.vertices {adj : Q → List Q} {s t : State Q} {work processed : List Q}
    (h : WorkRun adj s work t processed) : t.vertices = s.vertices ++ processed := by
  induction h with
  | done => simp
  | skip _ _ ih => exact ih
  | component _ hf _ ih =>
      rw [ih, hf.facts.vertices, hf.facts.processed]
      simp [PendingSearch.start, List.append_assoc]

variable [Fintype Q]

theorem work_exists (adj : Q → List Q) (s : State Q) (work : List Q) :
    ∃ t processed, WorkRun adj s work t processed := by
  induction work generalizing s with
  | nil => exact ⟨s, [], .done s⟩
  | cons u rest ih =>
      by_cases hu : u ∈ s.seen
      · obtain ⟨t, processed, ht⟩ := ih s
        exact ⟨t, processed, .skip hu ht⟩
      · obtain ⟨mid, fresh, first, hf, _⟩ := flood_exists adj u (start u s) [u]
        obtain ⟨t, later, ht⟩ := ih mid
        exact ⟨t, first ++ later, .component hu hf ht⟩

end CompleteReachability.ClosureImplementation.PendingSearch
