import CompleteReachability.PermutationAction
import Mathlib.GroupTheory.GroupAction.Primitive

/-!
# Witness complements and primitive permutation actions

Permutation words transport maximum unreachable witnesses. Their disjoint
complements are therefore blocks for the generated permutation action.
Primitivity reduces any such complement to a singleton, which the preliminary
orbit test rules out.
-/

namespace CompleteReachability

universe u v
variable {Q : Type u} {Alphabet : Type v} [Fintype Q] [DecidableEq Q]

/-- Every permutation image of a witness complement equals it or is disjoint
from it. This uses witness transport and disjointness directly. -/
theorem witness_complement_block {A : Automaton Q Alphabet} {W : Finset Q}
    (hW : MaxUnreachable A W) (g : PermutationAction.ActionGroup A) :
    Wᶜ.image (fun q => g • q) = Wᶜ ∨ Disjoint (Wᶜ.image (fun q => g • q)) Wᶜ := by
  classical
  let V := Finset.univ.filter (fun q => g⁻¹ • q ∈ W)
  have hreach : ∀ S, Reachable A S → Reachable A (S.image (fun q => g⁻¹ • q)) := by
    intro S hS
    obtain ⟨w, hw⟩ := PermutationAction.group_element_word A g⁻¹
    have h := reachable_evalWord hS (w.map Subtype.val)
    rw [evalWord_image] at h
    change Reachable A (S.image (fun q => DraftV30.stateWord A q (w.map Subtype.val))) at h
    simpa only [← PermutationAction.wordPerm_apply, hw, Subgroup.smul_def,
      Equiv.Perm.smul_def] using h
  have hV : MaxUnreachable A V := hW.preimage_of_preserves_reachable hreach (by
    rw [Finset.image_univ_of_surjective
      (show Function.Surjective (fun q : Q => g⁻¹ • q) from
        fun q => ⟨g • q, inv_smul_smul g q⟩)]
    exact Finset.subset_univ W)
  have himage : Wᶜ.image (fun q => g • q) = Vᶜ := by
    ext q
    simp only [Finset.mem_image, Finset.mem_compl, V, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, hp, rfl⟩
      simpa only [inv_smul_smul] using hp
    · intro hq
      exact ⟨g⁻¹ • q, hq, smul_inv_smul g q⟩
  rw [himage]
  by_cases heq : V = W
  · exact Or.inl (congrArg (fun C : Finset Q => Cᶜ) heq)
  · right
    apply Finset.disjoint_left.mpr
    intro q hqV hqW
    have hq : q ∈ V ∪ W := (hV.union_eq_univ hW heq).symm ▸ Finset.mem_univ q
    exact (Finset.mem_union.mp hq).elim (Finset.mem_compl.mp hqV) (Finset.mem_compl.mp hqW)

open scoped Pointwise

/-- The finite witness complement is a block in the standard group-action API. -/
theorem witness_complement_isBlock {A : Automaton Q Alphabet} {W : Finset Q}
    (hW : MaxUnreachable A W) :
    MulAction.IsBlock (PermutationAction.ActionGroup A) (↑Wᶜ : Set Q) := by
  apply MulAction.isBlock_iff_smul_eq_or_disjoint.mpr
  intro g
  simpa only [← Set.image_smul, ← Finset.coe_image, Finset.coe_inj,
    Finset.disjoint_coe] using witness_complement_block hW g

/-- Under a primitive permutation-letter action, the preliminary orbit test
already implies complete reachability. -/
theorem completelyReachable_of_primitive_orbitTest {A : Automaton Q Alphabet}
    [MulAction.IsPreprimitive (PermutationAction.ActionGroup A) Q]
    (hpass : DraftV30.OrbitTest A (PermutationAction.orbit A)) :
    CompletelyReachable A := by
  classical
  by_contra hnot
  obtain ⟨W, hW⟩ := exists_maxUnreachable A hnot
  rcases (witness_complement_isBlock hW).subsingleton_or_eq_univ with hsmall | hfull
  · obtain ⟨q, hq⟩ := compl_nonempty_of_ne_univ hW.ne_univ
    have hsingleton : Wᶜ = {q} := by
      ext y
      simp only [Finset.mem_singleton]
      exact ⟨fun hy => hsmall hy hq, fun h => h ▸ hq⟩
    have hWq : W = Finset.univ.erase q := by
      simpa only [compl_compl, Finset.compl_singleton] using
        congrArg (fun C : Finset Q => Cᶜ) hsingleton
    exact hW.not_reachable (hWq.symm ▸ (PermutationAction.preliminary_test_iff A).mp hpass q)
  · obtain ⟨q, hq⟩ := hW.nonempty
    have hqc : q ∈ (↑Wᶜ : Set Q) := hfull.symm ▸ Set.mem_univ q
    exact (Finset.mem_compl.mp hqc) hq

/-- A primitive permutation-letter action and a letter excluding exactly one
state imply complete reachability. -/
theorem completelyReachable_of_primitive_defect_one {A : Automaton Q Alphabet}
    [MulAction.IsPreprimitive (PermutationAction.ActionGroup A) Q]
    {a : Alphabet} {e : Q} (ha : excluded A a = {e}) : CompletelyReachable A := by
  apply completelyReachable_of_primitive_orbitTest
  intro i
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (PermutationAction.ActionGroup A)
    e (PermutationAction.anchor A i)
  refine ⟨a, e, ha, ?_⟩
  rw [← PermutationAction.orbit_anchor A i, ← hg, PermutationAction.orbit_smul]

end CompleteReachability
