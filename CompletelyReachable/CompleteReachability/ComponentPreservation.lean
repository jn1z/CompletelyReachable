import CompleteReachability.ComponentClasses

namespace CompleteReachability.ComponentMaintenance

open DraftV30

universe u v w
variable {Q : Type u} {I : Type v} {Γ : Type w}

theorem componentSetoid_le_of_edge_paths {G H : Graph Q}
    (h : ∀ x y, G x y → Path H x y) : componentSetoid G ≤ componentSetoid H :=
  fun _ _ hp => ⟨path_of_edge_paths h hp.1, path_of_edge_paths h hp.2⟩

/-- If an inserted edge never belongs to a cycle, it cannot change any SCC. -/
theorem components_unchanged_of_no_new_cycle {G H : Graph Q}
    (hle : GraphExtends G H)
    (hcycle : ∀ x y, H x y → Path H y x → G x y) :
    componentSetoid H = componentSetoid G := by
  have oldPath : ∀ {x y}, Path H x y → Path H y x → Path G x y :=
    fun hp hback => path_of_return_edges
      (fun a b hxa hab hbx => hcycle a b hab (hbx.trans hxa)) hp hback
  apply le_antisymm
  · exact fun _ _ hp => ⟨oldPath hp.1 hp.2, oldPath hp.2 hp.1⟩
  · exact componentSetoid_le_of_edge_paths (fun _ _ h => path_of_edge (hle _ _ h))

variable [Group Γ] [MulAction Γ Q]

theorem external_reference_components {H : Graph Q} {K : Graph I} {orbit : Q → I}
    (horbit : ∀ (g : Γ) x, orbit (g • x) = orbit x) {s t : Q}
    (hK : ∀ i j, Path K i j ↔ Path (OrbitGraph (addImages (Γ := Γ) H s t) orbit) i j)
    (houtside : ¬ Internal K orbit s t) :
    componentSetoid (addImages (Γ := Γ) H s t) = componentSetoid H := by
  apply components_unchanged_of_no_new_cycle (addImages_extends H s t)
  intro x y hxy hyx
  rcases hxy with hxy | ⟨g, rfl, rfl⟩
  · exact hxy
  · have hback : Path K (orbit t) (orbit s) := by
      apply (hK _ _).mpr
      simpa only [horbit] using orbit_path (orbit := orbit) hyx
    have hforward : Path K (orbit s) (orbit t) :=
      (hK _ _).mpr (orbit_path (path_of_edge (addImages_selected H s t)))
    exact False.elim (houtside ⟨hforward, hback⟩)

variable [Fintype Q]

theorem component_eq_of_setoid_eq {G H : Graph Q} (h : componentSetoid G = componentSetoid H)
    (q : Q) : component G q = component H q := by
  ext x
  simp only [mem_component]
  change componentSetoid G q x ↔ componentSetoid H q x
  rw [h]

theorem setoid_eq_of_components_eq {G H : Graph Q}
    (h : ∀ q, component G q = component H q) : componentSetoid G = componentSetoid H := by
  ext x y
  change (Path G x y ∧ Path G y x) ↔ (Path H x y ∧ Path H y x)
  rw [← mem_component, ← mem_component, h]

/-- Exact SCCs and witnesses for each nonsink establish the full sink family. -/
theorem same_sinks_of_witnesses {G H : Graph Q}
    (hcomp : componentSetoid G = componentSetoid H)
    (hpaths : ∀ x y, G x y → Path H x y)
    (hwitness : ∀ q, ¬ Sink H (component H q) →
      ∃ x y, x ∈ component H q ∧ G x y ∧ y ∉ component H q) :
    ∀ C, Sink G C ↔ Sink H C := by
  intro C
  constructor
  · intro hC
    obtain ⟨q, hq⟩ := hC.1
    have hcompC : component H q = C :=
      (component_eq_of_setoid_eq hcomp q).symm.trans (hC.component_eq hq)
    classical
    by_contra hn
    have hnq : ¬ Sink H (component H q) := by simpa only [hcompC] using hn
    obtain ⟨x, y, hx, hxy, hy⟩ := hwitness q hnq
    rw [hcompC] at hx hy
    exact hy (hC.2.1 x hx y hxy)
  · intro hC
    obtain ⟨q, hq⟩ := hC.1
    have hcompC := (component_eq_of_setoid_eq hcomp q).trans (hC.component_eq hq)
    rw [← hcompC, sink_component_iff_closed, hcompC]
    exact fun x hx y hxy => closed_path hC.2.1 hx (hpaths x y hxy)

theorem nonsink_has_edge {G : Graph Q} {q : Q}
    (h : ¬ Sink G (component G q)) :
    ∃ x y, x ∈ component G q ∧ G x y ∧ y ∉ component G q := by
  classical
  by_contra hn
  apply h
  apply (sink_component_iff_closed G q).mpr
  intro x hx y hxy
  by_contra hy
  exact hn ⟨x, y, hx, hxy, hy⟩

/-- If the changed component is known to be unchanged and every new edge is
internal to an updated SCC, an updated nonsink was already a nonsink. -/
theorem old_nonsink_of_internal_new_edges {G H : Graph Q}
    (hnew : ∀ x y, H x y → ¬ G x y → componentSetoid H x y)
    {q : Q} (hcomp : component H q = component G q)
    (hn : ¬ Sink H (component H q)) : ¬ Sink G (component G q) := by
  intro hold
  apply hn
  apply (sink_component_iff_closed H q).mpr
  intro x hx y hxy
  classical
  by_cases hxyold : G x y
  · rw [hcomp] at hx ⊢
    exact hold.2.1 x hx y hxyold
  · have hrel := hnew x y hxy hxyold
    obtain ⟨hqx, hxq⟩ := mem_component.mp hx
    exact mem_component.mpr ⟨hqx.trans hrel.1, hrel.2.trans hxq⟩

variable [DecidableEq Q]

theorem sink_component_smul {H : Graph Q}
    (hH : ∀ (g : Γ) x y, H x y ↔ H (g • x) (g • y))
    {s : Q} (hs : Sink H (component H s)) (g : Γ) :
    Sink H (component H (g • s)) := by
  have himage := sink_image_equiv (MulAction.toPerm g)
    (fun x y => (hH g x y).symm) hs
  change Sink H ((component H s).image (fun q => g • q)) at himage
  rw [component_action_image hH] at himage
  exact himage

end CompleteReachability.ComponentMaintenance
