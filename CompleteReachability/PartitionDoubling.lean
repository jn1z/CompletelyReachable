import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Setoid.Basic

/-!
# Class intersections under mergers and symmetries

Distinct old classes contribute disjoint intersections to their merged
class. Group symmetries transport these intersections exactly. Together
these elementary facts give the doubling argument in QueryAccounting,
directly on the original state type and with no restricted action domain.
-/

namespace CompleteReachability.PartitionDoubling

universe u v

variable {Q : Type u} {Γ : Type v} [Group Γ] [MulAction Γ Q]

def Invariant (R : Setoid Q) : Prop :=
  ∀ (g : Γ) x y, R x y ↔ R (g • x) (g • y)

noncomputable section

/-- Intersection of an equivalence class with a fixed finite orbit. -/
def intersection (R : Setoid Q) (O : Finset Q) (x : Q) : Finset Q := by
  classical
  exact O.filter (fun q => R x q)

@[simp] theorem mem_intersection {R : Setoid Q} {O : Finset Q} {x q : Q} :
    q ∈ intersection R O x ↔ q ∈ O ∧ R x q := by
  classical
  simp [intersection]

theorem intersections_disjoint {R : Setoid Q} {O : Finset Q} {x y : Q}
    (hxy : ¬ R x y) : Disjoint (intersection R O x) (intersection R O y) := by
  classical
  apply Finset.disjoint_left.mpr
  intro q hx hy
  exact hxy (R.trans (mem_intersection.mp hx).2 (R.symm (mem_intersection.mp hy).2))

/-- A genuine merger retains the disjoint contributions of both old classes,
even when their intersections with the chosen finite set have unequal sizes. -/
theorem merged_intersections_card_le
    {old new : Setoid Q} {O : Finset Q} {x y : Q}
    (hle : old ≤ new) (hmerge : new x y) (hdistinct : ¬ old x y) :
    (intersection old O x).card + (intersection old O y).card ≤
      (intersection new O x).card := by
  classical
  have hsub : intersection old O x ∪ intersection old O y ⊆ intersection new O x := by
    intro q hq
    rcases Finset.mem_union.mp hq with hx | hy
    · exact mem_intersection.mpr ⟨(mem_intersection.mp hx).1, hle (mem_intersection.mp hx).2⟩
    · exact mem_intersection.mpr ⟨(mem_intersection.mp hy).1,
        new.trans hmerge (hle (mem_intersection.mp hy).2)⟩
  simpa only [Finset.card_union_of_disjoint (intersections_disjoint hdistinct)] using
    Finset.card_le_card hsub

/-- Group symmetries identify the intersections of equivalent image classes. -/
theorem intersection_image [DecidableEq Q]
    {R : Setoid Q} {O : Finset Q} {a x : Q} (g : Γ)
    (hR : Invariant (Γ := Γ) R)
    (hO : ∀ (g : Γ) q, q ∈ O ↔ g • q ∈ O) (hclass : R (g • a) x) :
    (intersection R O a).image (fun q => g • q) = intersection R O x := by
  classical
  apply Finset.ext
  intro q
  constructor
  · intro hq
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hq
    rcases mem_intersection.mp hz with ⟨hzO, haz⟩
    exact mem_intersection.mpr ⟨(hO g z).mp hzO,
      R.trans (R.symm hclass) ((hR g a z).mp haz)⟩
  · intro hq
    rcases mem_intersection.mp hq with ⟨hqO, hxq⟩
    refine Finset.mem_image.mpr ⟨g⁻¹ • q, ?_, by simp⟩
    apply mem_intersection.mpr
    refine ⟨(hO g⁻¹ q).mp hqO, ?_⟩
    apply (hR g a (g⁻¹ • q)).mpr
    simpa using R.trans hclass hxq


end

end CompleteReachability.PartitionDoubling
