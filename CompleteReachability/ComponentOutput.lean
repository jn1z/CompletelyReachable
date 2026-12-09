import CompleteReachability.Graph
import Mathlib.Data.List.Flatten

/-!
# Linear selection of all minimum sink lists

The standard SCC routine supplies disjoint lists of its sink components.
`scan` traverses these lists once, counts each list once, caches the current
minimum length, and retains every tie. No powerset or search over subsets is
executed. The finite-set expressions in the correctness theorem describe the
family represented by the returned lists.
-/

namespace CompleteReachability.ComponentOutput

universe u
variable {Q : Type u}

structure MinimumLists (Q : Type u) where
  size : ℕ
  kept : List (List Q)

def consider (size : ℕ) (states : List Q) : Option (MinimumLists Q) → Option (MinimumLists Q)
  | none => some ⟨size, [states]⟩
  | some old =>
      if size < old.size then some ⟨size, [states]⟩
      else if size = old.size then some ⟨old.size, states :: old.kept⟩
      else some old

/-- One length traversal and constant loop work per list. The cached minimum
means that a retained list is never recounted when another list is examined. -/
def scan : List (List Q) → Option (MinimumLists Q) → Option (MinimumLists Q) × ℕ
  | [], current => (current, 0)
  | states :: rest, current =>
      let size := states.length
      let result := scan rest (consider size states current)
      (result.1, result.2 + size + 1)

def Best (input : List (List Q)) : Option (MinimumLists Q) → Prop
  | none => input = []
  | some result =>
      result.kept ≠ [] ∧
      (∀ states, states ∈ result.kept ↔ states ∈ input ∧ states.length = result.size) ∧
      ∀ states ∈ input, result.size ≤ states.length

def keptLists : Option (MinimumLists Q) → List (List Q)
  | none => []
  | some result => result.kept

theorem consider_sublist (size : ℕ) (states : List Q)
    (current : Option (MinimumLists Q)) :
    (keptLists (consider size states current)).Sublist (states :: keptLists current) := by
  cases current with
  | none => exact List.Sublist.refl _
  | some old =>
      by_cases hlt : size < old.size
      · simp only [consider, ite_eq_left hlt, keptLists]
        exact List.Sublist.cons_cons states (List.nil_sublist _)
      · by_cases heq : size = old.size
        · simp only [consider, ite_eq_right hlt, ite_eq_left heq, keptLists]
          exact List.Sublist.refl _
        · simp only [consider, ite_eq_right hlt, ite_eq_right heq, keptLists]
          exact List.Sublist.cons states (List.Sublist.refl _)

/-- Retaining ties never duplicates an input occurrence. -/
theorem scan_kept_sublist (todo : List (List Q)) (current : Option (MinimumLists Q)) :
    (keptLists (scan todo current).1).Sublist (todo.reverse ++ keptLists current) := by
  induction todo generalizing current with
  | nil => exact List.Sublist.refl _
  | cons states rest ih =>
      have h := (ih (consider states.length states current)).trans
        ((consider_sublist states.length states current).append_left rest.reverse)
      simpa only [scan, List.reverse_cons, List.append_assoc, List.singleton_append] using h

theorem Best.congr {input other : List (List Q)} {result : Option (MinimumLists Q)}
    (h : Best input result) (heq : ∀ states, states ∈ input ↔ states ∈ other) :
    Best other result := by
  cases result with
  | none =>
      change other = []
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro states hs
      have hi := (heq states).mpr hs
      simp only [show input = [] from h, List.not_mem_nil] at hi
  | some result =>
      exact ⟨h.1, fun states => (h.2.1 states).trans (and_congr_left (fun _ => heq states)),
        fun states hs => h.2.2 states ((heq states).mpr hs)⟩

theorem Best.cons {input : List (List Q)} {current : Option (MinimumLists Q)}
    (h : Best input current) (states : List Q) :
    Best (states :: input) (consider states.length states current) := by
  cases current with
  | none =>
      have hi : input = [] := h
      subst input
      simp [Best, consider]
  | some old =>
      change old.kept ≠ [] ∧
        (∀ xs, xs ∈ old.kept ↔ xs ∈ input ∧ xs.length = old.size) ∧
        (∀ xs ∈ input, old.size ≤ xs.length) at h
      by_cases hlt : states.length < old.size
      · simp only [consider, ite_eq_left hlt, Best]
        refine ⟨by simp, ?_, ?_⟩
        · intro xs
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro rfl
            exact ⟨Or.inl rfl, rfl⟩
          · rintro ⟨rfl | hx, hlen⟩
            · rfl
            · have hmin := h.2.2 xs hx
              omega
        · intro xs hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact le_rfl
          · exact Nat.le_trans (Nat.le_of_lt hlt) (h.2.2 xs hx)
      · by_cases heq : states.length = old.size
        · simp only [consider, ite_eq_right hlt, ite_eq_left heq, Best]
          refine ⟨by simp, ?_, ?_⟩
          · intro xs
            simp only [List.mem_cons, h.2.1 xs]
            constructor
            · rintro (rfl | ⟨hx, hlen⟩)
              · exact ⟨Or.inl rfl, heq⟩
              · exact ⟨Or.inr hx, hlen⟩
            · rintro ⟨rfl | hx, hlen⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hx, hlen⟩
          · intro xs hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact heq.ge
            · exact h.2.2 xs hx
        · simp only [consider, ite_eq_right hlt, ite_eq_right heq, Best]
          refine ⟨h.1, ?_, ?_⟩
          · intro xs
            rw [h.2.1 xs]
            constructor
            · rintro ⟨hx, hlen⟩
              exact ⟨List.mem_cons_of_mem states hx, hlen⟩
            · rintro ⟨hx, hlen⟩
              rcases List.mem_cons.mp hx with rfl | hx
              · exact False.elim (heq hlen)
              · exact ⟨hx, hlen⟩
          · intro xs hx
            rcases List.mem_cons.mp hx with rfl | hx
            · omega
            · exact h.2.2 xs hx

theorem scan_best (todo processed : List (List Q)) (current : Option (MinimumLists Q))
    (h : Best processed current) : Best (processed ++ todo) (scan todo current).1 := by
  induction todo generalizing processed current with
  | nil => simpa [scan] using h
  | cons states rest ih =>
      have hnext : Best (processed ++ [states]) (consider states.length states current) :=
        (h.cons states).congr (fun xs => by simp [or_comm])
      have hrest := ih (processed ++ [states]) _ hnext
      simpa only [scan, List.append_assoc, List.singleton_append] using hrest

theorem scan_work (todo : List (List Q)) (current : Option (MinimumLists Q)) :
    (scan todo current).2 = todo.length + todo.flatten.length := by
  induction todo generalizing current with
  | nil => rfl
  | cons states rest ih =>
      simp only [scan, ih, List.length_cons, List.flatten_cons, List.length_append]
      omega

variable [DecidableEq Q]

/-- Representation contract for the standard SCC routine's sink lists. -/
structure SinkLists (G : Graph Q) (lists : List (List Q)) : Prop where
  disjoint : lists.flatten.Nodup
  sound : ∀ states ∈ lists, Sink G states.toFinset
  complete : ∀ C, Sink G C → ∃ states ∈ lists, states.toFinset = C

theorem SinkLists.each_nodup {G : Graph Q} {lists : List (List Q)} (h : SinkLists G lists)
    {states : List Q} (hs : states ∈ lists) : states.Nodup :=
  (List.nodup_flatten.mp h.disjoint).1 states hs

theorem SinkLists.nonempty_list {G : Graph Q} {lists : List (List Q)} (h : SinkLists G lists)
    {states : List Q} (hs : states ∈ lists) : states ≠ [] := by
  intro he
  have hn := (h.sound states hs).1
  simp only [he, List.toFinset_nil, Finset.not_nonempty_empty] at hn

theorem SinkLists.number_le_entries {G : Graph Q} {lists : List (List Q)}
    (h : SinkLists G lists) : lists.length ≤ lists.flatten.length := by
  rw [List.length_flatten]
  simpa only [List.length_map] using List.length_le_sum_of_one_le
    (lists.map List.length) (by
      intro n hn
      obtain ⟨states, hs, rfl⟩ := List.mem_map.mp hn
      exact List.length_pos_iff.mpr (h.nonempty_list hs))

variable [Fintype Q]

theorem SinkLists.scan_work_le {G : Graph Q} {lists : List (List Q)}
    (h : SinkLists G lists) (current : Option (MinimumLists Q)) :
    (scan lists current).2 ≤ 2 * Fintype.card Q := by
  have hentries : lists.flatten.length ≤ Fintype.card Q := by
    rw [← List.toFinset_card_of_nodup h.disjoint]
    exact Finset.card_le_univ _
  rw [scan_work]
  have hcount := h.number_le_entries
  omega

omit [Fintype Q] in
theorem SinkLists.returned_nodup {G : Graph Q} {lists : List (List Q)}
    (h : SinkLists G lists) :
    (keptLists (scan lists none).1).flatten.Nodup := by
  have hs : (keptLists (scan lists none).1).Sublist lists.reverse := by
    simpa only [keptLists, List.append_nil] using scan_kept_sublist lists none
  exact hs.flatten.nodup ((List.reverse_perm lists).flatten.nodup_iff.mpr h.disjoint)

/-- The concrete returned lists, before any finite-set interpretation, hold
at most n state occurrences. -/
theorem SinkLists.returned_entries_le {G : Graph Q} {lists : List (List Q)}
    (h : SinkLists G lists) :
    (keptLists (scan lists none).1).flatten.length ≤ Fintype.card Q := by
  rw [← List.toFinset_card_of_nodup h.returned_nodup]
  exact Finset.card_le_univ _

theorem scan_exact_minimumSinks {G : Graph Q} {lists : List (List Q)}
    (h : SinkLists G lists) {result : MinimumLists Q}
    (hresult : (scan lists none).1 = some result) :
    (result.kept.map List.toFinset).toFinset = minimumSinks G := by
  have hb := scan_best lists [] none rfl
  simp only [List.nil_append, hresult] at hb
  change result.kept ≠ [] ∧
    (∀ states, states ∈ result.kept ↔ states ∈ lists ∧ states.length = result.size) ∧
    (∀ states ∈ lists, result.size ≤ states.length) at hb
  apply Finset.ext
  intro C
  simp only [List.mem_toFinset, List.mem_map, mem_minimumSinks]
  constructor
  · rintro ⟨states, hs, rfl⟩
    obtain ⟨hin, hsize⟩ := (hb.2.1 states).mp hs
    refine ⟨h.sound states hin, ?_⟩
    intro D hD
    obtain ⟨other, ho, rfl⟩ := h.complete D hD
    rw [List.toFinset_card_of_nodup (h.each_nodup hin),
      List.toFinset_card_of_nodup (h.each_nodup ho), hsize]
    exact hb.2.2 other ho
  · intro hC
    obtain ⟨states, hin, hset⟩ := h.complete C hC.1
    refine ⟨states, (hb.2.1 states).mpr ⟨hin, ?_⟩, hset⟩
    obtain ⟨chosen, hchosen⟩ := List.exists_mem_of_ne_nil result.kept hb.1
    obtain ⟨hchosenIn, hchosenSize⟩ := (hb.2.1 chosen).mp hchosen
    have hmin := hC.2 chosen.toFinset (h.sound chosen hchosenIn)
    rw [← hset, List.toFinset_card_of_nodup (h.each_nodup hin),
      List.toFinset_card_of_nodup (h.each_nodup hchosenIn), hchosenSize] at hmin
    exact Nat.le_antisymm hmin (hb.2.2 states hin)

variable [Nonempty Q]

/-- The actual linear list scan returns precisely all minimum sink lists. -/
theorem select_sink_lists {G : Graph Q} {lists : List (List Q)} (h : SinkLists G lists) :
    ∃ result, (scan lists none).1 = some result ∧
      (result.kept.map List.toFinset).toFinset = minimumSinks G ∧
      (scan lists none).2 ≤ 2 * Fintype.card Q := by
  cases hr : (scan lists none).1 with
  | none =>
      have hb := scan_best lists [] none rfl
      simp only [List.nil_append, hr] at hb
      have he : lists = [] := hb
      obtain ⟨C, hC⟩ := exists_minimumSink G
      obtain ⟨states, hs, _⟩ := h.complete C hC.1
      simp only [he, List.not_mem_nil] at hs
  | some result => exact ⟨result, rfl, scan_exact_minimumSinks h hr, h.scan_work_le none⟩

/-- The cached minimum length also implements the acceptance test: a sink
list of n distinct states is the whole state set. Under the SCC-list contract
this is equivalent to the paper's singleton-family test `{Q}`. -/
theorem scan_accept_iff {G : Graph Q} {lists : List (List Q)} (h : SinkLists G lists)
    {result : MinimumLists Q} (hresult : (scan lists none).1 = some result) :
    result.size = Fintype.card Q ↔ ∀ x y : Q, Path G x y := by
  have hb := scan_best lists [] none rfl
  simp only [List.nil_append, hresult] at hb
  change result.kept ≠ [] ∧
    (∀ states, states ∈ result.kept ↔ states ∈ lists ∧ states.length = result.size) ∧
    (∀ states ∈ lists, result.size ≤ states.length) at hb
  obtain ⟨states, hs⟩ := List.exists_mem_of_ne_nil result.kept hb.1
  obtain ⟨hin, hsize⟩ := (hb.2.1 states).mp hs
  have hS := h.sound states hin
  have hcard : states.toFinset.card = result.size :=
    (List.toFinset_card_of_nodup (h.each_nodup hin)).trans hsize
  constructor
  · intro hsizeN
    have hU : states.toFinset = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by simp only [Finset.card_univ, hcard, hsizeN, le_refl])
    rw [hU] at hS
    exact (sink_univ_iff G).mp hS
  · intro hconn
    have hU : states.toFinset = Finset.univ := by
      apply Finset.Subset.antisymm (Finset.subset_univ _)
      obtain ⟨x, hx⟩ := hS.1
      intro y _
      exact closed_path hS.2.1 hx (hconn x y)
    rw [hU, Finset.card_univ] at hcard
    exact hcard.symm

end CompleteReachability.ComponentOutput
