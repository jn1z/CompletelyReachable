import CompleteReachability.ComponentOutgoing
import CompleteReachability.PermutationFold

namespace CompleteReachability.ComponentMaintenance

universe u v w
variable {Q : Type u} {Label : Type v} {Γ : Type w}
variable [Group Γ] [MulAction Γ Q]

/-- The group elements preserving a relation form a subgroup. -/
def relationStabilizer (R : Q → Q → Prop) : Subgroup Γ where
  carrier := {g | ∀ x y, R x y ↔ R (g • x) (g • y)}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh x y
    simpa only [mul_smul] using (hh x y).trans (hg (h • x) (h • y))
  inv_mem' := by
    intro g hg x y
    simpa only [smul_inv_smul] using (hg (g⁻¹ • x) (g⁻¹ • y)).symm

theorem invariant_of_generators (gen : Label → Γ)
    (hgen : Subgroup.closure (Set.range gen) = ⊤) {R : Q → Q → Prop}
    (hR : ∀ b x y, R x y ↔ R (gen b • x) (gen b • y)) :
    ∀ (g : Γ) x y, R x y ↔ R (g • x) (g • y) := by
  have hle : Subgroup.closure (Set.range gen) ≤ relationStabilizer (Γ := Γ) R := by
    apply (Subgroup.closure_le _).mpr
    rintro g ⟨b, rfl⟩
    exact hR b
  rw [hgen] at hle
  intro g
  exact hle (Subgroup.mem_top g)

theorem stable_group {P : Label → Equiv.Perm Q} (gen : Label → Γ)
    (hgen : Subgroup.closure (Set.range gen) = ⊤)
    (hP : ∀ b x, gen b • x = P b x) {R : Setoid Q}
    (hR : PermutationFold.Stable P R) :
    ∀ (g : Γ) x y, R x y ↔ R (g • x) (g • y) := by
  apply invariant_of_generators gen hgen
  intro b x y
  simpa only [hP] using hR b x y

/-- On a finite marked set, closure under permutation generators also gives
closure under their inverses, hence under the whole generated group. -/
theorem finite_set_group_invariant {P : Label → Equiv.Perm Q} (gen : Label → Γ)
    (hgen : Subgroup.closure (Set.range gen) = ⊤)
    (hP : ∀ b x, gen b • x = P b x) (V : Finset Q)
    (hclosed : ∀ b x, x ∈ V → P b x ∈ V) :
    ∀ (g : Γ) x, x ∈ V ↔ g • x ∈ V := by
  have hletter : ∀ b x, x ∈ V ↔ P b x ∈ V := by
    intro b x
    refine ⟨hclosed b x, ?_⟩
    intro hx
    obtain ⟨y, hy, hyx⟩ := Finset.surjOn_of_injOn_of_card_le (P b)
      (hclosed b) (P b).injective.injOn le_rfl hx
    exact (P b).injective hyx ▸ hy
  have hrel := invariant_of_generators gen hgen (R := fun x _ : Q => x ∈ V)
    (fun b x _ => by simpa only [hP] using hletter b x)
  exact fun g x => hrel g x x

end CompleteReachability.ComponentMaintenance
