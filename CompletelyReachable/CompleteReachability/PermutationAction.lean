import CompleteReachability.OrbitCount
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Finite

/-!
# The permutation action belonging to the input automaton

This supplies the concrete group and orbit partition used by component
maintenance. The generated group uses exactly the permutation input letters.
Finiteness makes every group element a positive word, connecting the action
back to the word-based preliminary criterion.
-/

namespace CompleteReachability.PermutationAction

open DraftV30

universe u v
variable {Q : Type u} {Alphabet : Type v} [Fintype Q] [DecidableEq Q]

abbrev Label (A : Automaton Q Alphabet) := {a : Alphabet // excluded A a = ∅}

noncomputable def letterPerm (A : Automaton Q Alphabet) (a : Label A) : Equiv.Perm Q :=
  Equiv.ofBijective (A.step a.val) (bijective_of_excluded_empty a.property)

@[simp] theorem letterPerm_apply (A : Automaton Q Alphabet) (a : Label A) (q : Q) :
    letterPerm A a q = A.step a.val q := rfl

noncomputable def generated (A : Automaton Q Alphabet) : Subgroup (Equiv.Perm Q) :=
  Subgroup.closure (Set.range (letterPerm A))

abbrev ActionGroup (A : Automaton Q Alphabet) := ↥(generated A)

noncomputable def generator (A : Automaton Q Alphabet) (a : Label A) : ActionGroup A :=
  ⟨letterPerm A a, Subgroup.subset_closure (Set.mem_range_self a)⟩

@[simp] theorem generator_smul (A : Automaton Q Alphabet) (a : Label A) (q : Q) :
    generator A a • q = A.step a.val q := rfl

theorem generators_generate (A : Automaton Q Alphabet) :
    Subgroup.closure (Set.range (generator A)) = ⊤ := by
  have heq : Set.range (generator A) = (generated A).subtype ⁻¹' Set.range (letterPerm A) := by
    ext g
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, rfl⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, Subtype.ext ha⟩
  rw [heq]
  exact Subgroup.closure_preimage_eq_top _

noncomputable def wordPerm (A : Automaton Q Alphabet) : List (Label A) → Equiv.Perm Q
  | [] => 1
  | a :: w => wordPerm A w * letterPerm A a

theorem wordPerm_append (A : Automaton Q Alphabet) (v w : List (Label A)) :
    wordPerm A (v ++ w) = wordPerm A w * wordPerm A v := by
  induction v with
  | nil => simp [wordPerm]
  | cons a v ih => simp only [List.cons_append, wordPerm, ih, mul_assoc]

theorem wordPerm_apply (A : Automaton Q Alphabet) (w : List (Label A)) (q : Q) :
    wordPerm A w q = stateWord A q (w.map Subtype.val) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
      simpa only [wordPerm, Equiv.Perm.mul_apply, letterPerm_apply,
        List.map_cons, stateWord_cons] using ih (A.step a.val q)

theorem wordPerm_word (A : Automaton Q Alphabet) (w : List (Label A)) :
    PermutationWord A (w.map Subtype.val) := by
  intro a ha
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
  exact b.property

/-- Positive words suffice even for inverses, because the state action is
finite. This does not enumerate the generated permutation group. -/
theorem group_element_word (A : Automaton Q Alphabet) (g : ActionGroup A) :
    ∃ w, wordPerm A w = g.val := by
  have hmem : g.val ∈ Submonoid.closure (Set.range (letterPerm A)) := by
    rw [← Subgroup.closure_toSubmonoid_of_finite]
    exact g.property
  generalize g.val = x at hmem ⊢
  induction hmem using Submonoid.closure_induction_right with
  | one => exact ⟨[], rfl⟩
  | mul_right x _ y hy ih =>
      obtain ⟨a, rfl⟩ := hy
      obtain ⟨w, rfl⟩ := ih
      exact ⟨a :: w, rfl⟩

theorem safe_action_image {A : Automaton Q Alphabet} (g : ActionGroup A)
    {s t : Q} (hst : EdgeSound A s t) : EdgeSound A (g • s) (g • t) := by
  obtain ⟨w, hw⟩ := group_element_word A g
  have hs := safe_permutationWord_image (wordPerm_word A w) hst
  rw [← wordPerm_apply, ← wordPerm_apply, hw] at hs
  exact hs

theorem permutationWord_action (A : Automaton Q Alphabet) (w : List Alphabet)
    (hw : PermutationWord A w) :
    ∃ g : ActionGroup A, ∀ q, g • q = stateWord A q w := by
  induction w with
  | nil => exact ⟨1, fun _ => rfl⟩
  | cons a w ih =>
      have ha : excluded A a = ∅ := hw a (List.mem_cons_self ..)
      obtain ⟨g, hg⟩ := ih (fun b hb => hw b (List.mem_cons_of_mem _ hb))
      refine ⟨g * generator A ⟨a, ha⟩, ?_⟩
      intro q
      rw [mul_smul, generator_smul, stateWord_cons, hg]

abbrev OrbitIndex (A : Automaton Q Alphabet) := MulAction.orbitRel.Quotient (ActionGroup A) Q

noncomputable instance orbitFintype (A : Automaton Q Alphabet) : Fintype (OrbitIndex A) :=
  Fintype.ofFinite _

noncomputable instance orbitDecidableEq (A : Automaton Q Alphabet) : DecidableEq (OrbitIndex A) :=
  Classical.decEq _

noncomputable def orbit (A : Automaton Q Alphabet) (q : Q) : OrbitIndex A := Quotient.mk'' q

theorem orbit_surjective (A : Automaton Q Alphabet) : Function.Surjective (orbit A) :=
  Quotient.mk_surjective

theorem orbit_smul (A : Automaton Q Alphabet) (g : ActionGroup A) (q : Q) :
    orbit A (g • q) = orbit A q := MulAction.orbitRel.Quotient.quotient_smul_eq

theorem orbit_transitive (A : Automaton Q Alphabet) (x y : Q)
    (h : orbit A x = orbit A y) : ∃ g : ActionGroup A, g • x = y := by
  obtain ⟨g, hg⟩ := (MulAction.orbitRel_apply.mp (Quotient.exact h))
  refine ⟨g⁻¹, ?_⟩
  rw [← hg]
  exact inv_smul_smul g y

theorem permutationOrbit_iff (A : Automaton Q Alphabet) (x y : Q) :
    PermutationOrbit A x y ↔ orbit A x = orbit A y := by
  constructor
  · rintro ⟨w, hw, hxy⟩
    obtain ⟨g, hg⟩ := permutationWord_action A w hw
    have heq : g • x = y := (hg x).trans hxy
    exact (orbit_smul A g x).symm.trans (congrArg (orbit A) heq)
  · intro hxy
    obtain ⟨g, hg⟩ := orbit_transitive A x y hxy
    obtain ⟨w, hw⟩ := group_element_word A g
    refine ⟨w.map Subtype.val, wordPerm_word A w, ?_⟩
    rw [← wordPerm_apply, hw]
    exact hg

noncomputable def anchor (A : Automaton Q Alphabet) (i : OrbitIndex A) : Q :=
  (orbit_surjective A i).choose

@[simp] theorem orbit_anchor (A : Automaton Q Alphabet) (i : OrbitIndex A) :
    orbit A (anchor A i) = i := (orbit_surjective A i).choose_spec

theorem orbit_count_le_states (A : Automaton Q Alphabet) :
    Fintype.card (OrbitIndex A) ≤ Fintype.card Q :=
  Fintype.card_le_of_surjective _ (orbit_surjective A)

theorem preliminary_test_iff (A : Automaton Q Alphabet) :
    OrbitTest A (orbit A) ↔ ∀ q, Reachable A (Finset.univ.erase q) := by
  constructor
  · intro hpass q
    obtain ⟨a, e, hae, hoe⟩ := hpass (orbit A q)
    exact (orbit_criterion A q).mpr ⟨a, e, hae, (permutationOrbit_iff A e q).mpr hoe⟩
  · intro hreach i
    obtain ⟨a, e, hae, he⟩ := (orbit_criterion A (anchor A i)).mp (hreach (anchor A i))
    exact ⟨a, e, hae, ((permutationOrbit_iff A e (anchor A i)).mp he).trans (orbit_anchor A i)⟩

end CompleteReachability.PermutationAction
