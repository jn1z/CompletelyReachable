import CompleteReachability.OrbitStructure
import CompleteReachability.PartitionDoubling

/-!
# The original group action on component regions

The automorphisms in `OrbitStructure` suffice for component structure, but the
doubling argument needs elements of the actual group: the coarser partition is
assumed invariant under that group. This module supplies those transporters
directly on the original state type for orbit-intersection accounting.
-/

namespace CompleteReachability
namespace DraftV30

universe u v w
variable {Q : Type u} {I : Type v} {Γ : Type w}
variable [Group Γ] [MulAction Γ Q]

/-- Mutual directed reachability as an equivalence relation. -/
def componentSetoid (G : Graph Q) : Setoid Q where
  r x y := Path G x y ∧ Path G y x
  iseqv := ⟨fun _ => ⟨.refl, .refl⟩,
    fun h => ⟨h.2, h.1⟩,
    fun h₁ h₂ => ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩⟩

theorem path_smul_iff {G : Graph Q}
    (hG : ∀ (g : Γ) x y, G x y ↔ G (g • x) (g • y))
    (g : Γ) (x y : Q) : Path G x y ↔ Path G (g • x) (g • y) := by
  exact (path_map_equiv_iff (MulAction.toPerm g)
    (fun a b => (hG g a b).symm) x y).symm

theorem componentSetoid_invariant {G : Graph Q}
    (hG : ∀ (g : Γ) x y, G x y ↔ G (g • x) (g • y)) :
    PartitionDoubling.Invariant (Γ := Γ) (componentSetoid G) := by
  intro g x y
  change (Path G x y ∧ Path G y x) ↔ (Path G (g • x) (g • y) ∧ Path G (g • y) (g • x))
  exact and_congr (path_smul_iff hG g x y) (path_smul_iff hG g y x)

theorem fiberSymmetric_of_action {G : Graph Q} {orbit : Q → I}
    (htrans : ∀ x y, orbit x = orbit y → ∃ g : Γ, g • x = y)
    (horbit : ∀ (g : Γ) x, orbit (g • x) = orbit x)
    (hG : ∀ (g : Γ) x y, G x y ↔ G (g • x) (g • y)) :
    FiberSymmetric G orbit := by
  intro x y hxy
  obtain ⟨g, hg⟩ := htrans x y hxy
  exact ⟨MulAction.toPerm g, hg, horbit g, fun s t => (hG g s t).symm⟩

variable [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I]

omit [DecidableEq Q] in
/-- The original group, rather than merely some graph automorphisms, acts
transitively on the SCC classes in an orbit-SCC region. -/
theorem orbitRegion_action_transitive {G : Graph Q} {orbit : Q → I}
    (htrans : ∀ x y, orbit x = orbit y → ∃ g : Γ, g • x = y)
    (horbit : ∀ (g : Γ) x, orbit (g • x) = orbit x)
    (hG : ∀ (g : Γ) x y, G x y ↔ G (g • x) (g • y))
    {i : I} {a x : Q} (ha : a ∈ OrbitRegion G orbit i)
    (hx : x ∈ OrbitRegion G orbit i) :
    ∃ g : Γ, componentSetoid G (g • a) x := by
  obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp
    ((orbitRegion_component_image (fiberSymmetric_of_action htrans horbit hG) ha).symm ▸
      mem_orbitRegion.mp hx)
  obtain ⟨g, hgy⟩ := htrans y x hyx
  refine ⟨g, ?_⟩
  simpa only [hgy] using (componentSetoid_invariant hG g a y).mp (mem_component.mp hy)

omit [Fintype I] [DecidableEq I] in
theorem component_action_image {G : Graph Q}
    (hG : ∀ (g : Γ) x y, G x y ↔ G (g • x) (g • y))
    (g : Γ) (a : Q) :
    (component G a).image (fun q => g • q) = component G (g • a) := by
  exact component_image_equiv (MulAction.toPerm g) (fun x y => (hG g x y).symm) a

/-- The actual group witnesses the permutation-image statement of Lemma 5.4. -/
theorem orbitRegion_component_action_image {G : Graph Q} {orbit : Q → I}
    (htrans : ∀ x y, orbit x = orbit y → ∃ g : Γ, g • x = y)
    (horbit : ∀ (g : Γ) x, orbit (g • x) = orbit x)
    (hG : ∀ (g : Γ) x y, G x y ↔ G (g • x) (g • y))
    {i : I} {a x : Q} (ha : a ∈ OrbitRegion G orbit i)
    (hx : x ∈ OrbitRegion G orbit i) :
    ∃ g : Γ, component G x = (component G a).image (fun q => g • q) := by
  obtain ⟨g, hg⟩ := orbitRegion_action_transitive htrans horbit hG ha hx
  refine ⟨g, ?_⟩
  rw [component_action_image hG]
  exact (component_eq_of_mutual hg.1 hg.2).symm

end DraftV30
end CompleteReachability
