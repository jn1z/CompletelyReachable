import CompleteReachability.ComponentImplementation
import CompleteReachability.ActionStructure

/-!
# Reference-graph and orbit-graph updates

An update adds precisely the group images of the selected implication to H,
and applies Algorithm 1's insertion/omission rule to K. The path invariant
between these graphs and the preservation of nonsink state components are
proved from these operations.
-/

namespace CompleteReachability.ComponentMaintenance

open DraftV30

universe u v w
variable {Q : Type u} {I : Type v} {Γ : Type w}
variable [Group Γ] [MulAction Γ Q]

def addImages (H : Graph Q) (s t : Q) : Graph Q :=
  fun x y => H x y ∨ ∃ g : Γ, x = g • s ∧ y = g • t

theorem addImages_extends (H : Graph Q) (s t : Q) :
    GraphExtends H (addImages (Γ := Γ) H s t) := fun _ _ h => Or.inl h

theorem addImages_selected (H : Graph Q) (s t : Q) :
    addImages (Γ := Γ) H s t s t := Or.inr ⟨1, by simp, by simp⟩

theorem addImages_invariant {H : Graph Q} {s t : Q}
    (hH : ∀ (g : Γ) x y, H x y ↔ H (g • x) (g • y)) :
    ∀ (g : Γ) x y, addImages (Γ := Γ) H s t x y ↔
      addImages (Γ := Γ) H s t (g • x) (g • y) := by
  have forward : ∀ (g : Γ) x y, addImages (Γ := Γ) H s t x y →
      addImages (Γ := Γ) H s t (g • x) (g • y) := by
    intro g x y h
    rcases h with h | ⟨f, rfl, rfl⟩
    · exact Or.inl ((hH g x y).mp h)
    · exact Or.inr ⟨g * f, (mul_smul g f s).symm, (mul_smul g f t).symm⟩
  intro g x y
  constructor
  · exact forward g x y
  · intro h
    have h' := forward g⁻¹ (g • x) (g • y) h
    simpa using h'

theorem orbitGraph_addImages {H : Graph Q} {orbit : Q → I}
    (horbit : ∀ (g : Γ) x, orbit (g • x) = orbit x) (s t : Q) :
    OrbitGraph (addImages (Γ := Γ) H s t) orbit =
      insertEdge (OrbitGraph H orbit) (orbit s) (orbit t) := by
  funext i j
  apply propext
  constructor
  · rintro ⟨x, y, hx, hy, hedge⟩
    rcases hedge with hedge | ⟨g, rfl, rfl⟩
    · exact Or.inl ⟨x, y, hx, hy, hedge⟩
    · exact Or.inr ⟨hx.symm.trans (horbit g s), hy.symm.trans (horbit g t)⟩
  · rintro (h | ⟨rfl, rfl⟩)
    · obtain ⟨x, y, hx, hy, hxy⟩ := h
      exact ⟨x, y, hx, hy, Or.inl hxy⟩
    · exact ⟨s, t, rfl, rfl, addImages_selected H s t⟩

variable [Fintype I] [DecidableEq I]

/-- Recomputing K after Algorithm 1's conditional edge insertion preserves
its exact projected reachability. -/
theorem quotient_paths_after_update {H : Graph Q} {K : Graph I} {orbit : Q → I}
    (horbit : ∀ (g : Γ) x, orbit (g • x) = orbit x)
    (hK : ∀ i j, Path K i j ↔ Path (OrbitGraph H orbit) i j) (s t : Q) :
    ∀ i j, Path (updateQuotient K (orbit s) (orbit t)) i j ↔
      Path (OrbitGraph (addImages (Γ := Γ) H s t) orbit) i j := by
  intro i j
  rw [updateQuotient_paths, orbitGraph_addImages horbit, path_insert_iff, path_insert_iff]
  rw [hK i j, hK i (orbit s), hK (orbit t) j]

variable [Fintype Q] [DecidableEq Q]

omit [DecidableEq Q] in
/-- A new reference edge lying on a cycle belongs to a new sink component. -/
theorem cyclic_new_image_source_sink {H : Graph Q} {K : Graph I} {orbit : Q → I}
    (htrans : ∀ x y, orbit x = orbit y → ∃ g : Γ, g • x = y)
    (horbit : ∀ (g : Γ) x, orbit (g • x) = orbit x)
    (hH : ∀ (g : Γ) x y, H x y ↔ H (g • x) (g • y))
    (hK : ∀ i j, Path K i j ↔ Path (OrbitGraph H orbit) i j)
    (hlinear : LinearReach K) {s t : Q}
    (hs : Sink K (component K (orbit s))) (g : Γ)
    (hreturn : Path (addImages (Γ := Γ) H s t) (g • t) (g • s)) :
    Sink (addImages (Γ := Γ) H s t)
      (component (addImages (Γ := Γ) H s t) (g • s)) := by
  let K' := updateQuotient K (orbit s) (orbit t)
  let H' := addImages (Γ := Γ) H s t
  have hpaths := quotient_paths_after_update horbit hK s t
  have hret : Path K' (orbit t) (orbit s) := by
    apply (hpaths (orbit t) (orbit s)).mpr
    have h := orbit_path (orbit := orbit) hreturn
    simpa only [horbit] using h
  have hretold : Path K (orbit t) (orbit s) := by
    rcases path_insert_iff.mp ((updateQuotient_paths K (orbit s) (orbit t) _ _).mp hret)
      with h | ⟨h, _⟩
    · exact h
    · exact h
  have hSinkInsert := inserted_source_sink hlinear hs hretold
  have hSinkK : Sink K' (component K' (orbit s)) := by
    have heq := component_eq_of_same_paths
      (updateQuotient_paths K (orbit s) (orbit t)) (orbit s)
    change Sink (updateQuotient K (orbit s) (orbit t)) _
    rw [heq]
    exact (sink_iff_of_same_paths (updateQuotient_paths K (orbit s) (orbit t))).mpr hSinkInsert
  have hsym : FiberSymmetric H' orbit :=
    fiberSymmetric_of_action htrans horbit (addImages_invariant hH)
  have hmem : g • s ∈ OrbitRegion H' orbit (orbit s) := by
    apply mem_orbitRegion.mpr
    rw [horbit]
    exact mem_component_self _ _
  exact (orbitRegion_sink_iff_of_same_paths hsym hpaths hmem).mpr hSinkK

omit [DecidableEq Q] in
/-- The nonsink-class preservation assertion in Lemma 7.2 follows from the
actual H and K updates and the proven K condensation invariant. -/
theorem reference_nonsink_unchanged {H : Graph Q} {K : Graph I} {orbit : Q → I}
    (htrans : ∀ x y, orbit x = orbit y → ∃ g : Γ, g • x = y)
    (horbit : ∀ (g : Γ) x, orbit (g • x) = orbit x)
    (hH : ∀ (g : Γ) x y, H x y ↔ H (g • x) (g • y))
    (hK : ∀ i j, Path K i j ↔ Path (OrbitGraph H orbit) i j)
    (hlinear : LinearReach K) {s t : Q}
    (hs : Sink K (component K (orbit s))) {q : Q}
    (hq : ¬ Sink (addImages (Γ := Γ) H s t)
      (component (addImages (Γ := Γ) H s t) q)) :
    component (addImages (Γ := Γ) H s t) q = component H q := by
  apply nonsink_components_unchanged (addImages_extends H s t) _ hq
  intro x y hxy hn hreturn
  rcases hxy with h | ⟨g, rfl, rfl⟩
  · exact False.elim (hn h)
  · exact cyclic_new_image_source_sink htrans horbit hH hK hlinear hs g hreturn

end CompleteReachability.ComponentMaintenance
