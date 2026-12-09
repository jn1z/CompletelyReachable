import CompleteReachability.ClosureImplementationSearchContract

namespace CompleteReachability.ClosureImplementation.PendingSearch

universe u
variable {Q : Type u} [DecidableEq Q]

/-- Exactly the two adjacency-list pushes made by AddPair. -/
def neighbors : List (Q × Q) → Q → List Q
  | [], _ => []
  | (x, y) :: rest, q =>
      (if q = x then [y] else []) ++ (if q = y then [x] else []) ++ neighbors rest q

theorem mem_neighbors (pairs : List (Q × Q)) (x y : Q) :
    y ∈ neighbors pairs x ↔ (x, y) ∈ pairs ∨ (y, x) ∈ pairs := by
  induction pairs with
  | nil => simp [neighbors]
  | cons pair rest ih =>
      rcases pair with ⟨a, b⟩
      have hmif (p : Prop) [Decidable p] (z : Q) :
          y ∈ (if p then [z] else []) ↔ p ∧ y = z := by
        by_cases hp : p <;> simp [hp]
      simp only [neighbors, List.mem_append, hmif, ih, List.mem_cons, Prod.mk.injEq]
      tauto

theorem neighbors_symmetric (pairs : List (Q × Q)) (x y : Q)
    (h : y ∈ neighbors pairs x) : x ∈ neighbors pairs y :=
  (mem_neighbors pairs y x).mpr (((mem_neighbors pairs x y).mp h).symm)

theorem neighbors_active {pairs : List (Q × Q)} {x y : Q}
    (h : y ∈ neighbors pairs x) : x ∈ active pairs ∧ y ∈ active pairs := by
  rcases (mem_neighbors pairs x y).mp h with h | h
  · exact ⟨mem_active.mpr (Or.inl ⟨(x, y), h, rfl⟩),
      mem_active.mpr (Or.inr ⟨(x, y), h, rfl⟩)⟩
  · exact ⟨mem_active.mpr (Or.inr ⟨(y, x), h, rfl⟩),
      mem_active.mpr (Or.inl ⟨(y, x), h, rfl⟩)⟩

theorem Scan.seen_subset {A : Finset Q} {u : Q} {s t : State Q} {input fresh : List Q}
    (h : Scan u s input t fresh) (hs : s.seen ⊆ A) (hi : ∀ q ∈ input, q ∈ A) : t.seen ⊆ A := by
  intro q hq
  rcases (h.facts.seen q).mp hq with hq | hq
  · exact hs hq
  · exact hi q (h.facts.source q hq)

theorem Flood.seen_subset {A : Finset Q} {adj : Q → List Q} {u : Q}
    {s t : State Q} {todo fresh processed : List Q}
    (h : Flood adj u s todo t fresh processed) (hs : s.seen ⊆ A)
    (ha : ∀ v q, q ∈ adj v → q ∈ A) : t.seen ⊆ A := by
  induction h with
  | done => exact hs
  | step scan _ ih => exact ih (scan.seen_subset hs (ha _))

theorem WorkRun.seen_subset {A : Finset Q} {adj : Q → List Q}
    {s t : State Q} {work processed : List Q} (h : WorkRun adj s work t processed)
    (hs : s.seen ⊆ A) (hw : ∀ q ∈ work, q ∈ A)
    (ha : ∀ v q, q ∈ adj v → q ∈ A) : t.seen ⊆ A := by
  induction h with
  | done => exact hs
  | skip _ _ ih => exact ih hs (fun q hq => hw q (List.mem_cons_of_mem _ hq))
  | @component s mid t u work fresh first later hu flood tail ih =>
      have hs' : (start u s).seen ⊆ A := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hw _ List.mem_cons_self
        · exact hs hq
      exact ih (flood.seen_subset hs' ha) (fun q hq => hw q (List.mem_cons_of_mem _ hq))

theorem search_seen {pairs : List (Q × Q)} {t : State Q} {processed : List Q}
    (h : WorkRun (neighbors pairs) initial (pairs.map Prod.fst) t processed) :
    t.seen = active pairs := by
  apply Finset.Subset.antisymm
  · apply h.seen_subset (by simp [initial])
    · intro q hq
      obtain ⟨pair, hp, rfl⟩ := List.mem_map.mp hq
      exact mem_active.mpr (Or.inl ⟨pair, hp, rfl⟩)
    · exact fun _ _ hn => (neighbors_active hn).2
  · have hc := h.complete (neighbors_symmetric pairs) (initial_complete _)
    have hf (pair : Q × Q) (hp : pair ∈ pairs) : pair.1 ∈ t.seen :=
      h.covered pair.1 (List.mem_map.mpr ⟨pair, hp, rfl⟩)
    intro q hq
    rcases mem_active.mp hq with ⟨pair, hp, rfl⟩ | ⟨pair, hp, rfl⟩
    · exact hf pair hp
    · exact hc.closed pair.1 (hf pair hp) pair.2
        ((mem_neighbors pairs _ _).mpr (Or.inl hp))

theorem search_vertices {pairs : List (Q × Q)} {t : State Q} {processed : List Q}
    (h : WorkRun (neighbors pairs) initial (pairs.map Prod.fst) t processed) :
    t.vertices.Nodup ∧ t.vertices.toFinset = active pairs ∧ processed = t.vertices := by
  have hs := h.shape initial_shape
  refine ⟨hs.vertices, ?_, ?_⟩
  · ext q
    rw [List.mem_toFinset, ← hs.seen, search_seen h]
  · simpa [initial] using h.vertices.symm

theorem connected_pending_le (root : Q → Q) (pairs : List (Q × Q)) :
    Connected (neighbors pairs) ≤ pendingSetoid (rootSetoid root) pairs := by
  apply Setoid.eqvGen_le
  intro x y h
  rcases (mem_neighbors pairs x y).mp h with h | h
  · exact pair_pendingSetoid _ h
  · exact (pendingSetoid _ _).symm (pair_pendingSetoid _ h)

theorem connected_preserves_root {root : Q → Q} {pairs : List (Q × Q)}
    (hp : PendingRoots root pairs) {x y : Q} (h : Connected (neighbors pairs) x y) :
    root x = x ↔ root y = y := by
  induction h with
  | rel x y he =>
      have ha := neighbors_active he
      exact ⟨fun _ => active_root hp ha.2, fun _ => active_root hp ha.1⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The ordinary connected-component map is now produced by the actual
Work/Equalities search, with parent assignments made on discovery. -/
def searchComponents {root : Q → Q} {pairs : List (Q × Q)} {t : State Q}
    {processed : List Q} (hid : ∀ q, root (root q) = root q)
    (hp : PendingRoots root pairs)
    (h : WorkRun (neighbors pairs) initial (pairs.map Prod.fst) t processed) :
    Components root pairs := by
  let next := fun q => t.parent (root q)
  have hc := h.complete (neighbors_symmetric pairs) (initial_complete _)
  have hseen := search_seen h
  refine ⟨next, ?_, ?_, ?_, t.vertices, (search_vertices h).1, ?_⟩
  · intro q
    exact (pendingSetoid _ _).trans (le_pendingSetoid _ _ (hid q).symm)
      (connected_pending_le root pairs (hc.sound (root q)))
  · have hle : pendingSetoid (rootSetoid root) pairs ≤ rootSetoid next := by
      apply Setoid.eqvGen_le
      intro x y he
      rcases he with he | he
      · exact congrArg t.parent he
      · have hx := (hp (x, y) he).1
        have hy := (hp (x, y) he).2.1
        change t.parent (root x) = t.parent (root y)
        rw [hx, hy]
        apply hc.uniform x
        · rw [hseen]
          exact mem_active.mpr (Or.inl ⟨(x, y), he, rfl⟩)
        · exact Relation.EqvGen.rel _ _ ((mem_neighbors pairs x y).mpr (Or.inl he))
    exact fun x y hxy => hle hxy
  · intro q
    exact (connected_preserves_root hp (hc.sound (root q))).mp (hid q)
  · intro q
    rw [← List.mem_toFinset, (search_vertices h).2.1]
    exact mem_active

def outputEdges (s : State Q) : List (Q × Q) :=
  s.links.flatMap (fun pair => [(pair.1, pair.2), (pair.2, pair.1)])

omit [DecidableEq Q] in
theorem mem_outputEdges {s : State Q} {x y : Q} : (x, y) ∈ outputEdges s ↔
    (x, y) ∈ s.links ∨ (y, x) ∈ s.links := by
  simp only [outputEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro ⟨pair, hp, hxy | hyx⟩
    · have he : pair = (x, y) := Prod.ext hxy.1.symm hxy.2.symm
      exact Or.inl (he ▸ hp)
    · have he : pair = (y, x) := Prod.ext hyx.2.symm hyx.1.symm
      exact Or.inr (he ▸ hp)
  · rintro (h | h)
    · exact ⟨(x, y), h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(y, x), h, Or.inr ⟨rfl, rfl⟩⟩

variable [Fintype Q]

/-- Each discovery link records exactly one retired root and its surviving
representative. This single characterization controls edge output and parent writes. -/
theorem search_link_iff {root : Q → Q} {pairs : List (Q × Q)} {t : State Q}
    {processed : List Q} (hid : ∀ q, root (root q) = root q)
    (hp : PendingRoots root pairs)
    (h : WorkRun (neighbors pairs) initial (pairs.map Prod.fst) t processed) (u q : Q) :
    (u, q) ∈ t.links ↔ q ∈ retired (searchComponents hid hp h) ∧
      (searchComponents hid hp h).next q = u := by
  have hs := h.shape initial_shape
  constructor
  · intro hlink
    have hv := hs.links (u, q) hlink
    have hr : root q = q := active_root hp (search_seen h ▸ hv.2.1)
    have hnext : (searchComponents hid hp h).next q = u := by
      change t.parent (root q) = u
      rw [hr]
      exact hv.2.2.2.1
    exact ⟨by simp [retired, roots, hr, hnext, hv.2.2.2.2], hnext⟩
  · rintro ⟨hq, hnext⟩
    have hr := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
    have hneq := (Finset.mem_filter.mp hq).2
    change t.parent (root q) ≠ q at hneq
    rw [hr] at hneq
    obtain ⟨v, hv⟩ := hs.changed q hneq
    change t.parent (root q) = u at hnext
    rw [hr] at hnext
    have hvu : v = u := (hs.links (v, q) hv).2.2.2.1.symm.trans hnext
    exact hvu ▸ hv

theorem search_targets {root : Q → Q} {pairs : List (Q × Q)} {t : State Q}
    {processed : List Q} (hid : ∀ q, root (root q) = root q)
    (hp : PendingRoots root pairs)
    (h : WorkRun (neighbors pairs) initial (pairs.map Prod.fst) t processed) (q : Q) :
    q ∈ t.links.map Prod.snd ↔ q ∈ retired (searchComponents hid hp h) := by
  constructor
  · intro hq
    obtain ⟨⟨u, q⟩, hu, rfl⟩ := List.mem_map.mp hq
    exact ((search_link_iff hid hp h u q).mp hu).1
  · intro hq
    exact List.mem_map.mpr ⟨(_, q), (search_link_iff hid hp h _ q).mpr ⟨hq, rfl⟩, rfl⟩

/-- Discovery links enumerate the retired roots, paired with their surviving
representatives. The actual discovery order is retained on the left. -/
theorem search_links_perm {root : Q → Q} {pairs : List (Q × Q)} {t : State Q}
    {processed : List Q} (hid : ∀ q, root (root q) = root q)
    (hp : PendingRoots root pairs)
    (h : WorkRun (neighbors pairs) initial (pairs.map Prod.fst) t processed) :
    t.links.Perm ((retired (searchComponents hid hp h)).toList.map
      (fun q => ((searchComponents hid hp h).next q, q))) := by
  let c := searchComponents hid hp h
  have htargets : (t.links.map Prod.snd).Perm (retired c).toList := by
    apply (List.perm_ext_iff_of_nodup (h.shape initial_shape).targets (Finset.nodup_toList _)).mpr
    intro q
    exact (search_targets hid hp h q).trans Finset.mem_toList.symm
  have hlinks : (t.links.map Prod.snd).map (fun q => (c.next q, q)) = t.links := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id t.links]
    apply List.map_congr_left
    intro pair hpair
    exact Prod.ext ((search_link_iff hid hp h pair.1 pair.2).mp hpair).2 rfl
  exact hlinks ▸ htargets.map (fun q => (c.next q, q))

/-- Expanding each discovery link into its two directed stars preserves the
full multiset, not just edge membership and total length separately. -/
theorem search_output_perm {root : Q → Q} {pairs : List (Q × Q)} {t : State Q}
    {processed : List Q} (hid : ∀ q, root (root q) = root q)
    (hp : PendingRoots root pairs)
    (h : WorkRun (neighbors pairs) initial (pairs.map Prod.fst) t processed) :
    (outputEdges t).Perm (emitted (searchComponents hid hp h)) := by
  simpa [outputEdges, emitted, List.flatMap_map] using
    (search_links_perm hid hp h).flatMap_right
      (fun pair => [(pair.1, pair.2), (pair.2, pair.1)])


/-- The literal star-edge output has exactly the canonical emitted-edge
relation used by the closure refinement. -/
theorem search_output_exact {root : Q → Q} {pairs : List (Q × Q)} {t : State Q}
    {processed : List Q} (hid : ∀ q, root (root q) = root q)
    (hp : PendingRoots root pairs)
    (h : WorkRun (neighbors pairs) initial (pairs.map Prod.fst) t processed) (x y : Q) :
    (x, y) ∈ outputEdges t ↔ (x, y) ∈ emitted (searchComponents hid hp h) :=
  (search_output_perm hid hp h).mem_iff

omit [DecidableEq Q] [Fintype Q] in
theorem outputEdges_length (s : State Q) : (outputEdges s).length = 2 * s.links.length := by
  simp [outputEdges, Nat.mul_comm]

theorem search_link_count {root : Q → Q} {pairs : List (Q × Q)} {t : State Q}
    {processed : List Q} (hid : ∀ q, root (root q) = root q)
    (hp : PendingRoots root pairs)
    (h : WorkRun (neighbors pairs) initial (pairs.map Prod.fst) t processed) :
    t.links.length = (retired (searchComponents hid hp h)).card := by
  simpa using (search_links_perm hid hp h).length_eq

end CompleteReachability.ClosureImplementation.PendingSearch
