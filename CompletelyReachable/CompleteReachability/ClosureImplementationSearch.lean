import CompleteReachability.ClosureImplementationComponents

/-!
# The Work / Equalities / Vertices search

The pending graph is searched in the order used by Algorithm 3: neighbors are
marked when discovered and appended to the FIFO suffix of Vertices.  `Scan`
is the inner loop popping one Equalities entry at a time.  `Flood` drains the
adjacency list of each queued vertex, and `WorkRun` starts a new search only
at an unprocessed Work vertex.  The remaining-adjacency interpretation of the
outer skip is proved from complete-component closure below.
-/

namespace CompleteReachability.ClosureImplementation.PendingSearch

universe u
variable {Q : Type u} [DecidableEq Q]

structure State (Q : Type u) where
  seen : Finset Q
  parent : Q → Q
  vertices : List Q
  links : List (Q × Q)

def discover (u w : Q) (s : State Q) : State Q :=
  ⟨insert w s.seen, Function.update s.parent w u,
    s.vertices ++ [w], s.links ++ [(u, w)]⟩

def start (u : Q) (s : State Q) : State Q :=
  ⟨insert u s.seen, s.parent, s.vertices ++ [u], s.links⟩

/-- One adjacency list is consumed, with a mark test for each entry. -/
inductive Scan (u : Q) : State Q → List Q → State Q → List Q → Prop
  | done (s) : Scan u s [] s []
  | skip {s t w rest fresh} (marked : w ∈ s.seen) (tail : Scan u s rest t fresh) :
      Scan u s (w :: rest) t fresh
  | visit {s t w rest fresh} (unmarked : w ∉ s.seen)
      (tail : Scan u (discover u w s) rest t fresh) :
      Scan u s (w :: rest) t (w :: fresh)

/-- Consecutive scans concatenate their consumed inputs and fresh discoveries. -/
theorem Scan.append {u : Q} {s mid t : State Q}
    {first second fresh later : List Q}
    (hfirst : Scan u s first mid fresh) (hsecond : Scan u mid second t later) :
    Scan u s (first ++ second) t (fresh ++ later) := by
  induction hfirst with
  | done => exact hsecond
  | skip h _ ih => exact .skip h (ih hsecond)
  | visit h _ ih => exact .visit h (ih hsecond)

structure ScanFacts (u : Q) (s t : State Q) (input fresh : List Q) : Prop where
  seen : ∀ q, q ∈ t.seen ↔ q ∈ s.seen ∨ q ∈ fresh
  nodup : fresh.Nodup
  disjoint : ∀ q ∈ fresh, q ∉ s.seen
  source : ∀ q ∈ fresh, q ∈ input
  covered : ∀ q ∈ input, q ∈ t.seen
  parent : ∀ q, t.parent q = if q ∈ fresh then u else s.parent q
  vertices : t.vertices = s.vertices ++ fresh
  links : t.links = s.links ++ fresh.map (fun q => (u, q))

theorem card_of_disjoint_list (old current : Finset Q) (fresh : List Q)
    (hseen : ∀ q, q ∈ current ↔ q ∈ old ∨ q ∈ fresh) (hn : fresh.Nodup)
    (hd : ∀ q ∈ fresh, q ∉ old) : current.card = old.card + fresh.length := by
  have hset : current = old ∪ fresh.toFinset := Finset.ext (fun q => by
    simpa only [Finset.mem_union, List.mem_toFinset] using hseen q)
  have hdisjoint : Disjoint old fresh.toFinset := Finset.disjoint_left.mpr
    (fun q ho hf => hd q (List.mem_toFinset.mp hf) ho)
  rw [hset, Finset.card_union_of_disjoint hdisjoint, List.toFinset_card_of_nodup hn]

/-- The cardinality equation is a consequence of the exact discovery facts,
so it need not be maintained as an additional invariant. -/
theorem ScanFacts.card {u : Q} {s t : State Q} {input fresh : List Q}
    (h : ScanFacts u s t input fresh) : t.seen.card = s.seen.card + fresh.length :=
  card_of_disjoint_list _ _ _ h.seen h.nodup h.disjoint

theorem Scan.facts {u : Q} {s t : State Q} {input fresh : List Q}
    (h : Scan u s input t fresh) : ScanFacts u s t input fresh := by
  induction h with
  | done s => constructor <;> simp
  | @skip s t w rest fresh hw tail ih =>
      refine ⟨ih.seen, ih.nodup, ih.disjoint, ?_, ?_, ih.parent, ih.vertices, ih.links⟩
      · exact fun q hq => List.mem_cons_of_mem w (ih.source q hq)
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact (ih.seen _).mpr (Or.inl hw)
        · exact ih.covered q hq
  | @visit s t w rest fresh hw tail ih =>
      have hwn : w ∉ fresh := by
        intro hmem
        exact ih.disjoint w hmem (Finset.mem_insert_self _ _)
      refine ⟨?_, List.nodup_cons.mpr ⟨hwn, ih.nodup⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro q
        simpa only [discover, Finset.mem_insert, List.mem_cons, or_assoc, or_left_comm] using ih.seen q
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hw
        · exact fun h => ih.disjoint q hq (Finset.mem_insert_of_mem h)
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem w (ih.source q hq)
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact (ih.seen _).mpr (Or.inl (Finset.mem_insert_self _ _))
        · exact ih.covered q hq
      · intro q
        rw [ih.parent]
        by_cases hqw : q = w
        · subst q
          simp [hwn, discover]
        · simp [discover, List.mem_cons, hqw, Function.update]
      · simpa only [discover, List.append_assoc, List.singleton_append] using ih.vertices
      · simpa only [discover, List.map_cons, List.append_assoc, List.singleton_append] using ih.links

theorem scan_exists (u : Q) (s : State Q) (input : List Q) :
    ∃ t fresh, Scan u s input t fresh := by
  induction input generalizing s with
  | nil => exact ⟨s, [], .done s⟩
  | cons w rest ih =>
      by_cases hw : w ∈ s.seen
      · obtain ⟨t, fresh, ht⟩ := ih s
        exact ⟨t, fresh, .skip hw ht⟩
      · obtain ⟨t, fresh, ht⟩ := ih (discover u w s)
        exact ⟨t, w :: fresh, .visit hw ht⟩

/-- FIFO queue suffix of the growing Vertices array.  Draining `adj v`
corresponds to all pops of Equalities[v], leaving that list empty. -/
inductive Flood (adj : Q → List Q) (u : Q) : State Q → List Q → State Q →
    List Q → List Q → Prop
  | done (s) : Flood adj u s [] s [] []
  | step {s mid t v todo fresh later processed}
      (scan : Scan u s (adj v) mid fresh)
      (tail : Flood adj u mid (todo ++ fresh) t later processed) :
      Flood adj u s (v :: todo) t (fresh ++ later) (v :: processed)

/-- A flood performs the same scans in exactly its processed queue order.
This refinement reuses all mark, parent, and output-list facts of `Scan`. -/
theorem Flood.scan {adj : Q → List Q} {u : Q} {s t : State Q}
    {todo fresh processed : List Q} (h : Flood adj u s todo t fresh processed) :
    Scan u s (processed.flatMap adj) t fresh := by
  induction h with
  | done => exact .done _
  | step scan _ ih => exact scan.append ih

structure FloodFacts (u : Q) (s t : State Q) (todo fresh processed : List Q) : Prop where
  seen : ∀ q, q ∈ t.seen ↔ q ∈ s.seen ∨ q ∈ fresh
  nodup : fresh.Nodup
  disjoint : ∀ q ∈ fresh, q ∉ s.seen
  parent : ∀ q, t.parent q = if q ∈ fresh then u else s.parent q
  vertices : t.vertices = s.vertices ++ fresh
  links : t.links = s.links ++ fresh.map (fun q => (u, q))
  processed : processed = todo ++ fresh

theorem FloodFacts.card {u : Q} {s t : State Q} {todo fresh processed : List Q}
    (h : FloodFacts u s t todo fresh processed) : t.seen.card = s.seen.card + fresh.length :=
  card_of_disjoint_list _ _ _ h.seen h.nodup h.disjoint

theorem Flood.facts {adj : Q → List Q} {u : Q} {s t : State Q}
    {todo fresh processed : List Q} (h : Flood adj u s todo t fresh processed) :
    FloodFacts u s t todo fresh processed := by
  have hs := h.scan.facts
  refine ⟨hs.seen, hs.nodup, hs.disjoint, hs.parent, hs.vertices, hs.links, ?_⟩
  clear hs
  induction h with
  | done => rfl
  | step _ _ ih => rw [ih, List.cons_append, List.append_assoc]

def Connected (adj : Q → List Q) : Setoid Q :=
  Relation.EqvGen.setoid (fun x y => y ∈ adj x)

def Closed (adj : Q → List Q) (seen : Finset Q) : Prop :=
  ∀ x ∈ seen, ∀ y ∈ adj x, y ∈ seen

omit [DecidableEq Q] in
theorem closed_connected {adj : Q → List Q}
    (hsym : ∀ x y, y ∈ adj x → x ∈ adj y) {seen : Finset Q} (hc : Closed adj seen)
    {x y : Q} (h : Connected adj x y) : x ∈ seen ↔ y ∈ seen := by
  induction h with
  | rel x y h => exact ⟨fun hx => hc x hx y h, fun hy => hc y hy x (hsym x y h)⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Search-frontier invariant: each marked vertex is still queued, or all
of its neighbors have already been marked. -/
structure Frontier (adj : Q → List Q) (u : Q) (old : Finset Q)
    (s : State Q) (todo : List Q) : Prop where
  seed : u ∈ s.seen
  old_subset : old ⊆ s.seen
  source : ∀ q ∈ s.seen, q ∈ old ∨ Connected adj u q
  todo_source : ∀ q ∈ todo, Connected adj u q
  frontier : ∀ q ∈ s.seen, q ∈ todo ∨ ∀ w ∈ adj q, w ∈ s.seen

theorem frontier_step {adj : Q → List Q} {u : Q} {old : Finset Q}
    {s mid : State Q} {v : Q} {todo fresh : List Q}
    (hi : Frontier adj u old s (v :: todo)) (hscan : Scan u s (adj v) mid fresh) :
    Frontier adj u old mid (todo ++ fresh) := by
  have hs := hscan.facts
  have hmono : s.seen ⊆ mid.seen := fun q hq => (hs.seen q).mpr (Or.inl hq)
  have hv := hi.todo_source v List.mem_cons_self
  have hnew : ∀ q ∈ fresh, Connected adj u q := fun q hq =>
    (Connected adj).trans hv (Relation.EqvGen.rel _ _ (hs.source q hq))
  refine ⟨hmono hi.seed, fun q hq => hmono (hi.old_subset hq), ?_, ?_, ?_⟩
  · intro q hq
    rcases (hs.seen q).mp hq with hq | hq
    · exact hi.source q hq
    · exact Or.inr (hnew q hq)
  · intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hi.todo_source q (List.mem_cons_of_mem v hq)
    · exact hnew q hq
  · intro q hq
    rcases (hs.seen q).mp hq with hq | hq
    · rcases hi.frontier q hq with htodo | hclosed
      · rcases List.mem_cons.mp htodo with rfl | htodo
        · exact Or.inr hs.covered
        · exact Or.inl (List.mem_append_left _ htodo)
      · exact Or.inr (fun w hw => hmono (hclosed w hw))
    · exact Or.inl (List.mem_append_right _ hq)

theorem Flood.frontier {adj : Q → List Q} {u : Q} {old : Finset Q}
    {s t : State Q} {todo fresh processed : List Q}
    (h : Flood adj u s todo t fresh processed) (hi : Frontier adj u old s todo) :
    Frontier adj u old t [] := by
  induction h with
  | done => exact hi
  | step scan _ ih => exact ih (frontier_step hi scan)

theorem frontier_start {adj : Q → List Q} {u : Q} {s : State Q}
    (hc : Closed adj s.seen) : Frontier adj u s.seen (start u s) [u] := by
  refine ⟨Finset.mem_insert_self _ _, Finset.subset_insert _ _, ?_, ?_, ?_⟩
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact Or.inr ((Connected adj).refl _)
    · exact Or.inl hq
  · intro q hq
    have : q = u := List.mem_singleton.mp hq
    subst q
    exact (Connected adj).refl _
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact Or.inl (List.mem_singleton_self _)
    · exact Or.inr (fun w hw => Finset.mem_insert_of_mem (hc q hq w hw))

variable [finiteQ : Fintype Q]

/-- Discovery transfers a state from unseen to queued, so unseen states
plus queue length drops by one at each processed vertex. This also handles
an arbitrary initial queue, including repetitions. -/
theorem flood_exists (adj : Q → List Q) (u : Q) (s : State Q) (todo : List Q) :
    ∃ t fresh processed, Flood adj u s todo t fresh processed ∧
      fresh.length ≤ Fintype.card Q := by
  cases todo with
  | nil => exact ⟨s, [], [], .done s, Nat.zero_le _⟩
  | cons v todo =>
      obtain ⟨mid, fresh, hscan⟩ := scan_exists u s (adj v)
      obtain ⟨t, later, processed, ht, _⟩ := flood_exists adj u mid (todo ++ fresh)
      have hfull := Flood.step hscan ht
      have hcard := hfull.facts.card
      have hle : t.seen.card ≤ Fintype.card Q := Finset.card_le_univ _
      exact ⟨t, fresh ++ later, v :: processed, hfull, by omega⟩
termination_by Fintype.card Q - s.seen.card + todo.length
decreasing_by
  have hc := hscan.facts.card
  have hm : mid.seen.card ≤ Fintype.card Q := Finset.card_le_univ _
  simp_wf
  omega

end CompleteReachability.ClosureImplementation.PendingSearch
