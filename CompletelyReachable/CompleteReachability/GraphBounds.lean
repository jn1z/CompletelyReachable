import CompleteReachability.Graph
import CompleteReachability.FiniteQuotient
import Lean.Elab.Tactic.Omega

/-!
# The decreasing component potential

This file proves the component potential bound on graph updates.
It concerns finite graphs directly, independently of the
automaton and of a particular representation of strongly connected components.
-/

noncomputable section

namespace CompleteReachability

universe u
variable {Q : Type u} [Fintype Q] [DecidableEq Q]

def GraphExtends (G H : Graph Q) : Prop := ∀ x y, G x y → H x y

omit [Fintype Q] [DecidableEq Q] in
theorem path_of_graphExtends {G H : Graph Q} (hGH : GraphExtends G H)
    {x y : Q} (hp : Path G x y) : Path H x y :=
  Relation.ReflTransGen.mono hGH _ _ hp

omit [DecidableEq Q] in
theorem component_subset_of_graphExtends {G H : Graph Q}
    (hGH : GraphExtends G H) (x : Q) : component G x ⊆ component H x := by
  intro y hy
  exact mem_component.mpr
    ⟨path_of_graphExtends hGH (mem_component.mp hy).1,
      path_of_graphExtends hGH (mem_component.mp hy).2⟩

namespace ComponentMaintenance

omit [Fintype Q] [DecidableEq Q] in
/-- A path with a return path uses only edges on cycles through its source.
This transfers mutual reachability whenever those cycle edges are retained. -/
theorem path_of_return_edges {G H : Graph Q} {x y : Q}
    (hedge : ∀ a b, Path H x a → H a b → Path H b x → G a b)
    (hp : Path H x y) (hback : Path H y x) : Path G x y := by
  revert hback
  induction hp with
  | refl => exact fun _ => .refl
  | @tail y z hxy hyz ih =>
      intro hzx
      exact (ih ((path_of_edge hyz).trans hzx)).tail (hedge y z hxy hyz hzx)


end ComponentMaintenance

def components (G : Graph Q) : Finset (Finset Q) := by
  classical
  exact Finset.univ.image (component G)

@[simp] theorem mem_components {G : Graph Q} {C : Finset Q} :
    C ∈ components G ↔ ∃ x, component G x = C := by
  classical
  simp [components]

theorem component_mem_components (G : Graph Q) (x : Q) :
    component G x ∈ components G := mem_components.mpr ⟨x, rfl⟩

omit [DecidableEq Q] in
theorem component_nonempty (G : Graph Q) (x : Q) : (component G x).Nonempty :=
  ⟨x, mem_component_self G x⟩

omit [DecidableEq Q] in
private theorem component_ker_mono {G H : Graph Q} (hGH : GraphExtends G H) :
    Setoid.ker (component G) ≤ Setoid.ker (component H) := by
  intro x y hxy
  exact component_eq_iff_mem.mpr
    (component_subset_of_graphExtends hGH x (component_eq_iff_mem.mp hxy))

/-- Adding edges cannot increase the number of strongly connected components. -/
theorem components_card_mono {G H : Graph Q} (hGH : GraphExtends G H) :
    (components H).card ≤ (components G).card := by
  simpa only [FiniteQuotient.card_ker, components] using
    FiniteQuotient.card_mono (component_ker_mono hGH)

/-- Merging even one pair of distinct old SCCs strictly decreases their count. -/
theorem components_card_lt_of_merge {G H : Graph Q} (hGH : GraphExtends G H)
    {x y : Q} (hold : y ∉ component G x) (hnew : y ∈ component H x) :
    (components H).card < (components G).card := by
  have hlt : Setoid.ker (component G) < Setoid.ker (component H) :=
    lt_of_le_not_ge (component_ker_mono hGH) (fun hreverse =>
      hold (component_eq_iff_mem.mp (hreverse (component_eq_iff_mem.mpr hnew))))
  simpa only [FiniteQuotient.card_ker, components] using FiniteQuotient.card_strict hlt

/-- Equality of the component counts means that no old component merged. -/
theorem component_eq_of_card_eq {G H : Graph Q} (hGH : GraphExtends G H)
    (hcard : (components H).card = (components G).card) (x : Q) :
    component G x = component H x := by
  apply Finset.Subset.antisymm (component_subset_of_graphExtends hGH x)
  intro y hy
  by_contra hold
  exact (components_card_lt_of_merge hGH hold hy).ne hcard

omit [DecidableEq Q] in
/-- Each new sink contains an old sink; disjoint new sinks contain distinct ones. -/
theorem sinks_card_mono {G H : Graph Q} (hGH : GraphExtends G H) :
    (sinks H).card ≤ (sinks G).card := by
  classical
  have chooseOld : ∀ C : ↥(sinks H), ∃ D : Finset Q, D ⊆ C.val ∧ Sink G D := by
    intro C
    have hc := mem_sinks.mp C.property
    exact exists_sink_subset hc.1 (fun x hx y hxy => hc.2.1 x hx y (hGH x y hxy))
  let f : ↥(sinks H) → ↥(sinks G) := fun C =>
    ⟨(chooseOld C).choose, mem_sinks.mpr (chooseOld C).choose_spec.2⟩
  apply Finset.card_le_card_of_injective (f := f)
  intro C D heq
  have hCD : (f C).val = (f D).val := congrArg Subtype.val heq
  obtain ⟨x, hx⟩ := (mem_sinks.mp (f C).property).1
  have hxC : x ∈ C.val := (chooseOld C).choose_spec.1 hx
  have hx' : x ∈ (f D).val := by rw [← hCD]; exact hx
  have hxD : x ∈ D.val := (chooseOld D).choose_spec.1 hx'
  apply Subtype.ext
  exact sink_eq_of_mem (mem_sinks.mp C.property) (mem_sinks.mp D.property) hxC hxD

omit [DecidableEq Q] in
theorem sinks_subset_of_components_eq {G H : Graph Q}
    (hGH : GraphExtends G H) (hcomp : ∀ x, component G x = component H x) :
    sinks H ⊆ sinks G := by
  intro C hC
  have hc := mem_sinks.mp hC
  obtain ⟨x, hx⟩ := hc.1
  have hcomponent : component G x = C := (hcomp x).trans (hc.component_eq hx)
  apply mem_sinks.mpr
  rw [← hcomponent, sink_component_iff_closed, hcomponent]
  exact fun x hx y hxy => hc.2.1 x hx y (hGH x y hxy)

def graphPotential (G : Graph Q) : ℕ := (components G).card + (sinks G).card

theorem graphPotential_mono {G H : Graph Q} (hGH : GraphExtends G H) :
    graphPotential H ≤ graphPotential G :=
  Nat.add_le_add (components_card_mono hGH) (sinks_card_mono hGH)

/-- A new path from an old sink to outside it spends one unit of the same
potential, whether the implication is stored as an edge or represented sparsely. -/
theorem graphPotential_strict_of_path {G H : Graph Q} (hGH : GraphExtends G H)
    {s t : Q} (hsink : Sink G (component G s))
    (hout : t ∉ component G s) (hnew : Path H s t) :
    graphPotential H < graphPotential G := by
  classical
  have hS := components_card_mono hGH
  have hT := sinks_card_mono hGH
  by_cases heq : (components H).card = (components G).card
  · have hsub := sinks_subset_of_components_eq hGH (component_eq_of_card_eq hGH heq)
    have hmem : component G s ∈ sinks G := mem_sinks.mpr hsink
    have hnot : component G s ∉ sinks H := by
      intro hh
      exact hout (closed_path (mem_sinks.mp hh).2.1 (mem_component_self G s) hnew)
    have hproper : sinks H ⊂ sinks G := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
      intro heq'
      exact hnot (heq'.symm ▸ hmem)
    have hlt := Finset.card_lt_card hproper
    unfold graphPotential
    omega
  · unfold graphPotential
    omega

/-- Lemma 3.3(ii), including arbitrary additional edges in the same update. -/
theorem graphPotential_strict {G H : Graph Q} (hGH : GraphExtends G H)
    {s t : Q} (hsink : Sink G (component G s))
    (hout : t ∉ component G s) (hnew : H s t) :
    graphPotential H < graphPotential G :=
  graphPotential_strict_of_path hGH hsink hout (path_of_edge hnew)

theorem graphPotential_le (G : Graph Q) : graphPotential G ≤ 2 * Fintype.card Q := by
  have hcomp : (components G).card ≤ Fintype.card Q := by
    classical
    simpa only [components, Finset.card_univ] using
      (Finset.card_image_le : (Finset.univ.image (component G)).card ≤ Finset.univ.card)
  have hsink := sinks_card_le G
  unfold graphPotential
  omega

variable [Nonempty Q]

theorem graphPotential_ge_two (G : Graph Q) : 2 ≤ graphPotential G := by
  classical
  let q : Q := Classical.choice ‹Nonempty Q›
  have hc : 0 < (components G).card :=
    Finset.card_pos.mpr ⟨component G q, component_mem_components G q⟩
  obtain ⟨C, hC⟩ := exists_minimumSink G
  have hs : 0 < (sinks G).card := Finset.card_pos.mpr ⟨C, mem_sinks.mpr hC.1⟩
  unfold graphPotential
  omega

/-- Every valid update spends one unit of a potential initially at most `2n`. -/
theorem valid_updates_bound (G : ℕ → Graph Q) (k : ℕ)
    (hsteps : ∀ i < k, GraphExtends (G i) (G (i + 1)) ∧
      ∃ s t, Sink (G i) (component (G i) s) ∧
        t ∉ component (G i) s ∧ G (i + 1) s t) :
    k + 2 ≤ 2 * Fintype.card Q := by
  have hsum : ∀ j ≤ k, j + graphPotential (G j) ≤ graphPotential (G 0) := by
    intro j hj
    induction j with
    | zero => omega
    | succ j ih =>
        have ih' := ih (by omega)
        obtain ⟨hGH, s, t, hsink, hout, hnew⟩ := hsteps j (by omega)
        have hlt := graphPotential_strict hGH hsink hout hnew
        change (j + 1) + graphPotential (G (j + 1)) ≤ graphPotential (G 0)
        omega
  have hstart := graphPotential_le (G 0)
  have hend := graphPotential_ge_two (G k)
  have hcount := hsum k le_rfl
  omega

end CompleteReachability
