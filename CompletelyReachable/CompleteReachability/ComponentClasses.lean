import CompleteReachability.ComponentGenerators
import CompleteReachability.ClosureImplementation

/-!
# The class computation in `AddEdge`

The inputs to closure are old classes, internal stored edges found by the K
merger scan, and the selected internal pair. This file proves that their least
invariant equivalence is exactly the new reference graph's SCC relation. The
proof uses the stored path for each earlier selected implication; it does not
assume that the sparse graph contains all group images as edges.
-/

namespace CompleteReachability.ComponentMaintenance

open DraftV30

universe u v w z
variable {Q : Type u} {I : Type v} {Γ : Type w} {Label : Type z}
variable [Group Γ] [MulAction Γ Q]

def imageGraph (E : Graph Q) : Graph Q :=
  fun x y => ∃ g : Γ, ∃ s t, E s t ∧ x = g • s ∧ y = g • t

theorem imageGraph_selected {E : Graph Q} {x y : Q} (h : E x y) :
    imageGraph (Γ := Γ) E x y := ⟨1, x, y, h, by simp, by simp⟩

theorem imageGraph_invariant (E : Graph Q) :
    ∀ (g : Γ) x y, imageGraph (Γ := Γ) E x y ↔
      imageGraph (Γ := Γ) E (g • x) (g • y) := by
  have forward : ∀ (g : Γ) x y, imageGraph (Γ := Γ) E x y →
      imageGraph (Γ := Γ) E (g • x) (g • y) := by
    rintro g x y ⟨f, s, t, h, rfl, rfl⟩
    exact ⟨g * f, s, t, h, (mul_smul _ _ _).symm, (mul_smul _ _ _).symm⟩
  intro g x y
  constructor
  · exact forward g x y
  · intro h
    simpa using forward g⁻¹ (g • x) (g • y) h

theorem imageGraph_insert (E : Graph Q) (s t : Q) :
    imageGraph (Γ := Γ) (insertEdge E s t) =
      addImages (Γ := Γ) (imageGraph (Γ := Γ) E) s t := by
  funext x y
  apply propext
  constructor
  · rintro ⟨g, u, v, h | ⟨rfl, rfl⟩, hx, hy⟩
    · exact Or.inl ⟨g, u, v, h, hx, hy⟩
    · exact Or.inr ⟨g, hx, hy⟩
  · rintro (⟨g, u, v, h, hx, hy⟩ | ⟨g, hx, hy⟩)
    · exact ⟨g, u, v, Or.inl h, hx, hy⟩
    · exact ⟨g, s, t, Or.inr ⟨rfl, rfl⟩, hx, hy⟩

theorem path_of_edge_paths {G H : Graph Q}
    (h : ∀ x y, G x y → Path H x y) {x y : Q} (hp : Path G x y) : Path H x y :=
  Relation.ReflTransGen.lift' id h _ _ hp

def Internal (K : Graph I) (orbit : Q → I) (x y : Q) : Prop :=
  componentSetoid K (orbit x) (orbit y)

theorem internal_of_path_return {G : Graph Q} {K : Graph I} {orbit : Q → I}
    (hproj : ∀ x y, G x y → Path K (orbit x) (orbit y))
    {x y : Q} (hp : Path G x y) (hback : Path K (orbit y) (orbit x)) :
    Internal K orbit x y :=
  ⟨Relation.ReflTransGen.lift' orbit hproj _ _ hp, hback⟩

/-- Every edge of a path whose endpoints lie in one K component is internal;
therefore the queued edge equalities identify the path's endpoints. -/
theorem related_of_internal_path {G : Graph Q} {K : Graph I} {orbit : Q → I}
    (R : Setoid Q)
    (hproj : ∀ x y, G x y → Path K (orbit x) (orbit y))
    (hedge : ∀ x y, G x y → Internal K orbit x y → R x y)
    {x y : Q} (hp : Path G x y) (hback : Path K (orbit y) (orbit x)) : R x y := by
  induction hp with
  | refl => exact R.refl x
  | @tail y z hxy hyz ih =>
      have hxyK : Path K (orbit x) (orbit y) :=
        (internal_of_path_return hproj hxy ((hproj y z hyz).trans hback)).1
      exact R.trans (ih ((hproj y z hyz).trans hback))
        (hedge y z hyz ⟨hproj y z hyz, hback.trans hxyK⟩)

variable [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I]

omit [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I] in
/-- In a symmetric reference graph, an internal directed path is reversible. -/
theorem internal_path_component [Finite Q] {H : Graph Q} {K : Graph I} {orbit : Q → I}
    (hsym : FiberSymmetric H orbit)
    (hK : ∀ i j, Path K i j ↔ Path (OrbitGraph H orbit) i j)
    {x y : Q} (hp : Path H x y) (hint : Internal K orbit x y) :
    componentSetoid H x y :=
  ⟨hp, path_return_of_orbit_path hsym hp ((hK _ _).mp hint.2)⟩

def closureSeeds (R : Setoid Q) (G : Graph Q) (K : Graph I) (orbit : Q → I)
    (s t : Q) : Graph Q :=
  fun x y => R x y ∨ (G x y ∧ Internal K orbit x y) ∨ (x = s ∧ y = t)

omit [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I] in
/-- The exact class relation computed by the internal branch of Algorithm 1. -/
theorem internal_closure_exact [Finite Q] {P : Label → Equiv.Perm Q} (gen : Label → Γ)
    (hgen : Subgroup.closure (Set.range gen) = ⊤)
    (hP : ∀ b x, gen b • x = P b x)
    {G E : Graph Q} {K : Graph I} {orbit : Q → I} {R : Setoid Q} {s t : Q}
    (htrans : ∀ x y, orbit x = orbit y → ∃ g : Γ, g • x = y)
    (horbit : ∀ (g : Γ) x, orbit (g • x) = orbit x)
    (hK : ∀ i j, Path K i j ↔
      Path (OrbitGraph (addImages (Γ := Γ) (imageGraph (Γ := Γ) E) s t) orbit) i j)
    (hR : R = componentSetoid (imageGraph (Γ := Γ) E))
    (hG : ∀ x y, G x y → Path (imageGraph (Γ := Γ) E) x y)
    (hselected : ∀ x y, E x y → Path G x y)
    (hint : Internal K orbit s t) :
    PermutationFold.closure P (closureSeeds R G K orbit s t) =
      componentSetoid (addImages (Γ := Γ) (imageGraph (Γ := Γ) E) s t) := by
  let H := addImages (Γ := Γ) (imageGraph (Γ := Γ) E) s t
  let C := PermutationFold.closure P (closureSeeds R G K orbit s t)
  have hH := addImages_invariant (imageGraph_invariant (Γ := Γ) E) (s := s) (t := t)
  have hsym : FiberSymmetric H orbit := fiberSymmetric_of_action htrans horbit hH
  have hG' : ∀ x y, G x y → Path H x y := fun x y h =>
    path_of_graphExtends (addImages_extends _ s t) (hG x y h)
  have hproj : ∀ x y, G x y → Path K (orbit x) (orbit y) :=
    fun x y h => (hK _ _).mpr (orbit_path (hG' x y h))
  have hstableH : PermutationFold.Stable P (componentSetoid H) := by
    intro b x y
    simpa only [hP] using componentSetoid_invariant hH (gen b) x y
  apply le_antisymm
  · apply PermutationFold.closure_le hstableH
    intro x y hxy
    rcases hxy with hxy | ⟨hxy, hin⟩ | ⟨rfl, rfl⟩
    · rw [hR] at hxy
      exact ⟨path_of_graphExtends (addImages_extends _ s t) hxy.1,
        path_of_graphExtends (addImages_extends _ s t) hxy.2⟩
    · exact internal_path_component hsym hK (hG' x y hxy) hin
    · exact internal_path_component hsym hK (path_of_edge (addImages_selected _ x y)) hint
  · have hCstable := stable_group gen hgen hP
      (PermutationFold.closure_stable P (closureSeeds R G K orbit s t))
    have hGC : ∀ x y, G x y → Internal K orbit x y → C x y :=
      fun x y hxy hin => PermutationFold.Generated.seed (Or.inr (Or.inl ⟨hxy, hin⟩))
    have hnew : C s t := PermutationFold.Generated.seed (Or.inr (Or.inr ⟨rfl, rfl⟩))
    have hHC : ∀ x y, H x y → Internal K orbit x y → C x y := by
      intro x y hxy hin
      rcases hxy with ⟨g, a, b, hab, rfl, rfl⟩ | ⟨g, rfl, rfl⟩
      · have hin' : Internal K orbit a b := by simpa only [Internal, horbit] using hin
        exact (hCstable g a b).mp
          (related_of_internal_path C hproj hGC (hselected a b hab) hin'.2)
      · exact (hCstable g s t).mp hnew
    intro x y hxy
    exact related_of_internal_path C
      (fun a b h => (hK _ _).mpr (orbit_path (path_of_edge h))) hHC hxy.1
      ((hK _ _).mpr (orbit_path hxy.2))

omit [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I] in
/-- When no orbit components merge, previously internal sparse edges already
belong to the old classes. Hence omitting the full G scan gives the same closure. -/
theorem scan_redundant {P : Label → Equiv.Perm Q} {R : Setoid Q}
    {G : Graph Q} {K : Graph I} {orbit : Q → I} {s t : Q}
    (hscan : ∀ x y, G x y → Internal K orbit x y → R x y) :
    PermutationFold.closure P (closureSeeds R G K orbit s t) =
      PermutationFold.closure P (fun x y => R x y ∨ (x = s ∧ y = t)) := by
  congr 1
  funext x y
  have h := hscan x y
  simp only [closureSeeds]
  apply propext
  tauto

omit [Fintype Q] [DecidableEq Q] in
/-- Bidirectional emitted stars make every newly identified class strongly
connected in the sparse graph. -/
theorem emitted_components {G : Graph Q} {pairs : List (Q × Q)}
    (hsym : ∀ x y, (x, y) ∈ pairs → (y, x) ∈ pairs) :
    ClosureImplementation.pendingSetoid (componentSetoid G) pairs ≤
      componentSetoid (fun x y => G x y ∨ (x, y) ∈ pairs) := by
  apply ClosureImplementation.pendingSetoid_le
  · exact fun _ _ hxy => ⟨path_of_graphExtends (fun _ _ h => Or.inl h) hxy.1,
      path_of_graphExtends (fun _ _ h => Or.inl h) hxy.2⟩
  · exact fun pair hp => ⟨path_of_edge (Or.inr hp), path_of_edge (Or.inr (hsym _ _ hp))⟩

end CompleteReachability.ComponentMaintenance
