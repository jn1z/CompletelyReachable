import CompleteReachability.Preprocessing
import CompleteReachability.Main

/-!
# The permutation graph and the preliminary marking scan

The orbit computation uses exactly one graph-edge occurrence per permutation
letter and state. Its SCC partition equals the action's orbit partition, so a
standard SCC primitive computes the required orbit table without enumerating
the permutation group. The preliminary test then inspects the already built
excluded lists once per letter and the orbit mark once per state.
-/

namespace CompleteReachability.PreprocessingOrbit

open PermutationAction DraftV30

universe u v
variable {Q : Type u} {Alphabet : Type v}
variable [Fintype Q] [DecidableEq Q] [Fintype Alphabet] [DecidableEq Alphabet]

noncomputable def permutationEdges (A : Automaton Q Alphabet) : List (Q × Q) :=
  (Finset.univ : Finset (Label A × Q)).toList.map
    (fun aq => (aq.2, A.step aq.1.val aq.2))

def permutationGraph (A : Automaton Q Alphabet) : Graph Q :=
  fun x y => (x, y) ∈ permutationEdges A

omit [DecidableEq Alphabet] in
theorem permutationEdges_length (A : Automaton Q Alphabet) :
    (permutationEdges A).length = Fintype.card (Label A) * Fintype.card Q := by
  simp [permutationEdges]

omit [DecidableEq Alphabet] in
theorem permutationGraph_iff (A : Automaton Q Alphabet) (x y : Q) :
    permutationGraph A x y ↔ ∃ a : Label A, A.step a.val x = y := by
  simp only [permutationGraph, permutationEdges, List.mem_map, Finset.mem_toList,
    Finset.mem_univ, true_and, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨a, q, rfl, h⟩
    exact ⟨a, h⟩
  · rintro ⟨a, h⟩
    exact ⟨a, x, rfl, h⟩

omit [DecidableEq Alphabet] in
theorem word_path (A : Automaton Q Alphabet) (w : List (Label A)) (q : Q) :
    Path (permutationGraph A) q (wordPerm A w q) := by
  induction w generalizing q with
  | nil => exact .refl
  | cons a w ih =>
      have edge := path_of_edge ((permutationGraph_iff A q (A.step a.val q)).mpr ⟨a, rfl⟩)
      simpa only [wordPerm, Equiv.Perm.mul_apply, letterPerm_apply]
        using edge.trans (ih (A.step a.val q))

omit [DecidableEq Alphabet] in
/-- Both directions are proved from the finite permutation action; there is
no group-enumeration subroutine in the implementation. -/
theorem permutation_path_iff (A : Automaton Q Alphabet) (x y : Q) :
    Path (permutationGraph A) x y ↔ orbit A x = orbit A y := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | @tail y z _ edge ih =>
        obtain ⟨a, rfl⟩ := (permutationGraph_iff A y z).mp edge
        exact ih.trans (orbit_smul A (generator A a) y).symm
  · intro h
    obtain ⟨g, hg⟩ := orbit_transitive A x y h
    obtain ⟨w, hw⟩ := group_element_word A g
    have hp := word_path A w x
    rw [hw] at hp
    change Path (permutationGraph A) x (g • x) at hp
    simpa only [hg] using hp

omit [DecidableEq Alphabet] in
theorem permutation_components_iff (A : Automaton Q Alphabet) (x y : Q) :
    componentSetoid (permutationGraph A) x y ↔ orbit A x = orbit A y := by
  constructor
  · exact fun h => (permutation_path_iff A x y).mp h.1
  · exact fun h => ⟨(permutation_path_iff A x y).mpr h,
      (permutation_path_iff A y x).mpr h.symm⟩

omit [DecidableEq Alphabet] in
/-- An SCC primitive may choose any indices; its returned equality test is
exactly the equality test on the mathematical orbit partition. -/
theorem scc_indices_iff (A : Automaton Q Alphabet) {Index : Type*} (owner : Q → Index)
    (howner : ∀ x y, owner x = owner y ↔ componentSetoid (permutationGraph A) x y)
    (x y : Q) : owner x = owner y ↔ orbit A x = orbit A y :=
  (howner x y).trans (permutation_components_iff A x y)

omit [Fintype Alphabet] [DecidableEq Alphabet] in
theorem excludedList_singleton (A : Automaton Q Alphabet) (a : Alphabet) (e : Q) :
    Preprocessing.excludedList (A.step a) = [e] ↔ excluded A a = {e} := by
  constructor
  · intro h
    apply Finset.ext
    intro q
    rw [← Preprocessing.mem_excludedList, h]
    simp
  · intro h
    apply List.Perm.eq_singleton
    apply (List.perm_ext_iff_of_nodup
      ((Finset.nodup_toList _).filter _) (by simp)).mpr
    intro q
    change q ∈ Preprocessing.excludedList (A.step a) ↔ q ∈ [e]
    rw [Preprocessing.mem_excludedList, h]
    simp

/-- A singleton test reads at most two list cells. -/
def singletonState : List Q → Option Q
  | [e] => some e
  | _ => none

omit [Fintype Q] [DecidableEq Q] [Fintype Alphabet] [DecidableEq Alphabet] in
theorem singletonState_some (xs : List Q) (e : Q) :
    singletonState xs = some e ↔ xs = [e] := by
  cases xs with
  | nil => simp [singletonState]
  | cons x rest =>
      cases rest with
      | nil => simp [singletonState]
      | cons y rest => simp [singletonState]

noncomputable def markOne (A : Automaton Q Alphabet) (a : Alphabet)
    (marked : Finset (OrbitIndex A)) : Finset (OrbitIndex A) :=
  match singletonState (Preprocessing.excludedList (A.step a)) with
  | none => marked
  | some e => insert (orbit A e) marked

omit [Fintype Alphabet] [DecidableEq Alphabet] in
theorem mem_markOne (A : Automaton Q Alphabet) (a : Alphabet)
    (marked : Finset (OrbitIndex A)) (i : OrbitIndex A) :
    i ∈ markOne A a marked ↔ i ∈ marked ∨ ∃ e, excluded A a = {e} ∧ orbit A e = i := by
  classical
  cases hs : singletonState (Preprocessing.excludedList (A.step a)) with
  | none =>
      simp only [markOne, hs]
      constructor
      · exact Or.inl
      · rintro (hi | ⟨e, he, _⟩)
        · exact hi
        · have hh := (singletonState_some _ e).mpr ((excludedList_singleton A a e).mpr he)
          rw [hs] at hh
          cases hh
  | some e =>
      have he := (excludedList_singleton A a e).mp ((singletonState_some _ e).mp hs)
      simp only [markOne, hs, Finset.mem_insert]
      constructor
      · rintro (hi | hi)
        · exact Or.inr ⟨e, he, hi.symm⟩
        · exact Or.inl hi
      · rintro (hi | ⟨f, hf, hi⟩)
        · exact Or.inr hi
        · have hef : e = f := Finset.singleton_inj.mp (he.symm.trans hf)
          exact Or.inl (hi.symm.trans (congrArg (orbit A) hef).symm)

noncomputable def markScan (A : Automaton Q Alphabet) :
    List Alphabet → Finset (OrbitIndex A) → Finset (OrbitIndex A) × ℕ
  | [], marked => (marked, 0)
  | a :: rest, marked =>
      let result := markScan A rest (markOne A a marked)
      (result.1, result.2 + 1)

omit [Fintype Alphabet] [DecidableEq Alphabet] in
theorem markScan_work (A : Automaton Q Alphabet) (letters : List Alphabet)
    (marked : Finset (OrbitIndex A)) : (markScan A letters marked).2 = letters.length := by
  induction letters generalizing marked with
  | nil => rfl
  | cons a rest ih => simp only [markScan, ih, List.length_cons]

omit [Fintype Alphabet] [DecidableEq Alphabet] in
theorem mem_markScan (A : Automaton Q Alphabet) (letters : List Alphabet)
    (marked : Finset (OrbitIndex A)) (i : OrbitIndex A) :
    i ∈ (markScan A letters marked).1 ↔
      i ∈ marked ∨ ∃ a ∈ letters, ∃ e, excluded A a = {e} ∧ orbit A e = i := by
  induction letters generalizing marked with
  | nil => simp [markScan]
  | cons a rest ih =>
      simp only [markScan, ih, mem_markOne]
      constructor
      · rintro ((hi | ⟨e, he, hi⟩) | ⟨b, hb, e, he, hi⟩)
        · exact Or.inl hi
        · exact Or.inr ⟨a, List.mem_cons_self, e, he, hi⟩
        · exact Or.inr ⟨b, List.mem_cons_of_mem a hb, e, he, hi⟩
      · rintro (hi | ⟨b, hb, e, he, hi⟩)
        · exact Or.inl (Or.inl hi)
        · rcases List.mem_cons.mp hb with rfl | hb
          · exact Or.inl (Or.inr ⟨e, he, hi⟩)
          · exact Or.inr ⟨b, hb, e, he, hi⟩

noncomputable def markedOrbits (A : Automaton Q Alphabet) : Finset (OrbitIndex A) :=
  (markScan A Finset.univ.toList ∅).1

omit [DecidableEq Alphabet] in
theorem mem_markedOrbits (A : Automaton Q Alphabet) (i : OrbitIndex A) :
    i ∈ markedOrbits A ↔ ∃ a e, excluded A a = {e} ∧ orbit A e = i := by
  simp only [markedOrbits, mem_markScan, Finset.notMem_empty, false_or,
    Finset.mem_toList, Finset.mem_univ, true_and]

omit [DecidableEq Alphabet] in
theorem marked_test_iff (A : Automaton Q Alphabet) :
    (∀ i, i ∈ markedOrbits A) ↔ DraftV30.OrbitTest A (orbit A) := by
  simp only [mem_markedOrbits, DraftV30.OrbitTest]

noncomputable def failedScan (A : Automaton Q Alphabet) (marked : Finset (OrbitIndex A)) :
    List Q → List Q × ℕ
  | [] => ([], 0)
  | q :: rest =>
      let result := failedScan A marked rest
      (if orbit A q ∈ marked then result.1 else q :: result.1, result.2 + 1)

omit [Fintype Alphabet] [DecidableEq Alphabet] in
theorem failedScan_result (A : Automaton Q Alphabet) (marked : Finset (OrbitIndex A))
    (states : List Q) : (failedScan A marked states).1 =
      states.filter (fun q => orbit A q ∉ marked) := by
  induction states with
  | nil => rfl
  | cons q rest ih =>
      classical
      by_cases h : orbit A q ∈ marked <;> simp [failedScan, ih, h]

omit [Fintype Alphabet] [DecidableEq Alphabet] in
theorem failedScan_work (A : Automaton Q Alphabet) (marked : Finset (OrbitIndex A))
    (states : List Q) : (failedScan A marked states).2 = states.length := by
  induction states with
  | nil => rfl
  | cons q rest ih => simp only [failedScan, ih, List.length_cons]

/-- The charged operations are one cached singleton inspection per letter
and one orbit-flag lookup per state. The inverse lists were built earlier. -/
noncomputable def screen (A : Automaton Q Alphabet) : List Q × ℕ :=
  let marked := markScan A Finset.univ.toList ∅
  let failed := failedScan A marked.1 Finset.univ.toList
  (failed.1, marked.2 + failed.2)

omit [DecidableEq Alphabet] in
theorem screen_work (A : Automaton Q Alphabet) :
    (screen A).2 = Fintype.card Alphabet + Fintype.card Q := by
  simp only [screen, markScan_work, failedScan_work, Finset.length_toList, Finset.card_univ]

omit [DecidableEq Alphabet] in
theorem screen_failedStates (A : Automaton Q Alphabet) :
    (screen A).1.toFinset = Main.failedStates A := by
  classical
  apply Finset.ext
  intro q
  simp only [screen, failedScan_result, List.mem_toFinset, List.mem_filter,
    Finset.mem_toList, Finset.mem_univ, true_and, decide_eq_true_eq]
  change (orbit A q ∉ markedOrbits A) ↔ q ∈ Main.failedStates A
  simp only [mem_markedOrbits, Main.failedStates, Finset.mem_filter,
    Finset.mem_univ, true_and]

omit [DecidableEq Alphabet] in
theorem screen_pass_iff (A : Automaton Q Alphabet) :
    (screen A).1 = [] ↔ DraftV30.OrbitTest A (orbit A) := by
  classical
  rw [← List.toFinset_eq_empty_iff, screen_failedStates]
  rw [← Finset.not_nonempty_iff_eq_empty, Main.failedStates_nonempty_iff]
  exact not_not

omit [DecidableEq Alphabet] in
theorem screen_nodup (A : Automaton Q Alphabet) : (screen A).1.Nodup := by
  simp only [screen, failedScan_result]
  exact (Finset.nodup_toList _).filter _

omit [DecidableEq Alphabet] in
theorem screen_output_length (A : Automaton Q Alphabet) :
    ((screen A).1.map (fun q => [q])).flatten.length ≤ Fintype.card Q := by
  have hlen : (screen A).1.length ≤ Fintype.card Q := by
    rw [← List.toFinset_card_of_nodup (screen_nodup A)]
    exact Finset.card_le_univ _
  simpa only [List.length_flatten, List.map_map, Function.comp_def,
    List.length_singleton, List.map_const', List.sum_replicate_nat, Nat.mul_one] using hlen

omit [DecidableEq Alphabet] in
theorem screen_output_family (A : Automaton Q Alphabet) :
    ((screen A).1.map (fun q => ({q} : Finset Q))).toFinset =
      (Main.earlyOutput A).complements := by
  change ((screen A).1.map (fun q => ({q} : Finset Q))).toFinset =
    (Main.failedStates A).image (fun q => {q})
  apply Finset.ext
  intro C
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
  have hm : ∀ q, q ∈ (screen A).1 ↔ q ∈ Main.failedStates A := by
    intro q
    rw [← List.mem_toFinset, screen_failedStates]
  simp only [hm]

end CompleteReachability.PreprocessingOrbit
