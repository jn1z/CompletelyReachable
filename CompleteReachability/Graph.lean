import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Minimal
import Mathlib.Logic.Relation

/-!
# Finite directed graphs and their sink components

The definitions in this file are independent of automata. A sink is a
nonempty closed finite set minimal under inclusion. The proofs identify
these sets with closed strongly connected components and establish the
minimum-cardinality facts used by the recognition certificate.
-/

namespace CompleteReachability

open scoped BigOperators

universe u

variable {Q : Type u}

abbrev Graph (Q : Type u) := Q → Q → Prop

/-- A finite directed path, including the path of length zero. -/
abbrev Path (G : Graph Q) := Relation.ReflTransGen G

theorem path_of_edge {G : Graph Q} {x y : Q} (hxy : G x y) : Path G x y :=
  Relation.ReflTransGen.single hxy

/-- A set is closed when every edge starting in it ends in it. -/
def Closed (G : Graph Q) (S : Finset Q) : Prop :=
  ∀ x ∈ S, ∀ y, G x y → y ∈ S

/-- A nonempty closed set with no smaller nonempty closed subset. -/
def Sink (G : Graph Q) (C : Finset Q) : Prop :=
  C.Nonempty ∧ Closed G C ∧
    ∀ D : Finset Q, D ⊆ C → D.Nonempty → Closed G D → D = C

/-- A sink of smallest cardinality among all sinks. -/
def MinimumSink (G : Graph Q) (C : Finset Q) : Prop :=
  Sink G C ∧ ∀ D : Finset Q, Sink G D → C.card ≤ D.card

/-- Every ordered pair of vertices of the set is connected by a path. -/
def StronglyConnected (G : Graph Q) (C : Finset Q) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, Path G x y

theorem closed_path {G : Graph Q} {S : Finset Q} {x y : Q}
    (hclosed : Closed G S) (hx : x ∈ S) (hpath : Path G x y) : y ∈ S := by
  induction hpath with
  | refl => exact hx
  | tail _ hedge ih => exact hclosed _ ih _ hedge

theorem closed_inter [DecidableEq Q] {G : Graph Q} {S T : Finset Q}
    (hS : Closed G S) (hT : Closed G T) : Closed G (S ∩ T) := by
  intro x hx y hxy
  rcases Finset.mem_inter.mp hx with ⟨hxS, hxT⟩
  exact Finset.mem_inter.mpr ⟨hS x hxS y hxy, hT x hxT y hxy⟩

/-- Finite subsets are well-founded under strict inclusion. -/
theorem exists_sink_subset {G : Graph Q} {S : Finset Q}
    (hne : S.Nonempty) (hclosed : Closed G S) :
    ∃ C : Finset Q, C ⊆ S ∧ Sink G C := by
  obtain ⟨C, hCS, hC⟩ := exists_minimal_le_of_wellFoundedLT
    (fun C : Finset Q => C.Nonempty ∧ Closed G C) S ⟨hne, hclosed⟩
  exact ⟨C, hCS, hC.prop.1, hC.prop.2,
    fun D hDC hDne hDclosed => hC.eq_of_le ⟨hDne, hDclosed⟩ hDC⟩

/-- From any vertex of a sink one can reach every other vertex of it. -/
theorem sink_stronglyConnected {G : Graph Q} {C : Finset Q}
    (hC : Sink G C) : StronglyConnected G C := by
  classical
  intro x hx y hy
  let R : Finset Q := C.filter (fun z => Path G x z)
  have hReq : R = C := by
    apply hC.2.2 R (Finset.filter_subset _ _)
    · exact ⟨x, Finset.mem_filter.mpr ⟨hx, .refl⟩⟩
    · intro z hz t hzt
      rcases Finset.mem_filter.mp hz with ⟨hzC, hxz⟩
      exact Finset.mem_filter.mpr ⟨hC.2.1 z hzC t hzt, hxz.tail hzt⟩
  exact (Finset.mem_filter.mp (hReq.symm ▸ hy)).2

theorem sink_iff_nonempty_closed_stronglyConnected {G : Graph Q} {C : Finset Q} :
    Sink G C ↔ C.Nonempty ∧ Closed G C ∧ StronglyConnected G C := by
  constructor
  · intro hC
    exact ⟨hC.1, hC.2.1, sink_stronglyConnected hC⟩
  · rintro ⟨hCne, hCclosed, hCstrong⟩
    refine ⟨hCne, hCclosed, ?_⟩
    intro D hDC hDne hDclosed
    obtain ⟨x, hx⟩ := hDne
    exact Finset.Subset.antisymm hDC
      (fun y hy => closed_path hDclosed hx (hCstrong x (hDC hx) y hy))

theorem sink_path_iff_mem {G : Graph Q} {C : Finset Q} {x y : Q}
    (hC : Sink G C) (hx : x ∈ C) : Path G x y ↔ y ∈ C := by
  constructor
  · exact closed_path hC.2.1 hx
  · exact sink_stronglyConnected hC x hx y

/-- Two sinks with a common vertex coincide. -/
theorem sink_eq_of_mem {G : Graph Q} {C D : Finset Q} {x : Q}
    (hC : Sink G C) (hD : Sink G D) (hxC : x ∈ C) (hxD : x ∈ D) : C = D := by
  apply Finset.ext
  intro y
  exact (sink_path_iff_mem hC hxC).symm.trans (sink_path_iff_mem hD hxD)

theorem distinct_sinks_disjoint {G : Graph Q} {C D : Finset Q}
    (hC : Sink G C) (hD : Sink G D) (hneq : C ≠ D) : Disjoint C D := by
  apply Finset.disjoint_left.mpr
  intro x hxC hxD
  exact hneq (sink_eq_of_mem hC hD hxC hxD)

/-- Minimum sinks are exactly the smallest nonempty outgoing-closed sets.
Their strong connectivity need not be proved as a separate obligation. -/
theorem minimumSink_iff_minimum_closed {G : Graph Q} {V : Finset Q} :
    MinimumSink G V ↔ V.Nonempty ∧ Closed G V ∧
      ∀ U : Finset Q, U.Nonempty → Closed G U → V.card ≤ U.card := by
  constructor
  · intro hV
    refine ⟨hV.1.1, hV.1.2.1, ?_⟩
    intro U hne hc
    obtain ⟨C, hCU, hC⟩ := exists_sink_subset hne hc
    exact (hV.2 C hC).trans (Finset.card_le_card hCU)
  · rintro ⟨hne, hc, hmin⟩
    exact ⟨⟨hne, hc, fun U hUV hU hclosed =>
      Finset.eq_of_subset_of_card_le hUV (hmin U hU hclosed)⟩,
      fun U hU => hmin U hU.1 hU.2.1⟩

theorem minimumSink_card_le_closed {G : Graph Q} {V U : Finset Q}
    (hV : MinimumSink G V) (hUne : U.Nonempty) (hU : Closed G U) :
    V.card ≤ U.card :=
  (minimumSink_iff_minimum_closed.mp hV).2.2 U hUne hU

/-- A nonempty closed set no larger than a minimum sink is itself a minimum sink. -/
theorem minimumSink_of_nonempty_closed_card_le {G : Graph Q} {U V : Finset Q}
    (hV : MinimumSink G V) (hUne : U.Nonempty) (hU : Closed G U)
    (hcard : U.card ≤ V.card) :
    MinimumSink G U :=
  minimumSink_iff_minimum_closed.mpr ⟨hUne, hU,
    fun _ hne hc => hcard.trans (minimumSink_card_le_closed hV hne hc)⟩

/-- Equal cardinality forces a closed set to be a minimum sink itself. -/
theorem minimumSink_of_closed_card_eq {G : Graph Q} {V U : Finset Q}
    (hV : MinimumSink G V) (hU : Closed G U) (hcard : U.card = V.card) :
    MinimumSink G U :=
  minimumSink_of_nonempty_closed_card_le hV
    (Finset.card_pos.mp (hcard ▸ Finset.card_pos.mpr hV.1.1)) hU hcard.le

variable [Fintype Q]

theorem closed_univ (G : Graph Q) : Closed G (Finset.univ : Finset Q) := by
  intro x hx y hxy
  exact Finset.mem_univ y

/-- The strongly connected component containing `x`. -/
noncomputable def component (G : Graph Q) (x : Q) : Finset Q := by
  classical
  exact Finset.univ.filter (fun y => Path G x y ∧ Path G y x)

@[simp] theorem mem_component {G : Graph Q} {x y : Q} :
    y ∈ component G x ↔ Path G x y ∧ Path G y x := by
  classical
  simp [component]

@[simp] theorem mem_component_self (G : Graph Q) (x : Q) : x ∈ component G x := by
  exact mem_component.mpr ⟨.refl, .refl⟩

theorem component_subset_of_mem {G : Graph Q} {S : Finset Q} {x : Q}
    (hS : Closed G S) (hx : x ∈ S) : component G x ⊆ S := by
  intro y hy
  exact closed_path hS hx (mem_component.mp hy).1

theorem component_eq_of_mutual {G : Graph Q} {x y : Q}
    (hxy : Path G x y) (hyx : Path G y x) : component G x = component G y := by
  apply Finset.ext
  intro z
  simp only [mem_component]
  constructor
  · rintro ⟨hxz, hzx⟩
    exact ⟨hyx.trans hxz, hzx.trans hxy⟩
  · rintro ⟨hyz, hzy⟩
    exact ⟨hxy.trans hyz, hzy.trans hyx⟩

/-- Two vertices name the same SCC exactly when one belongs to the other's. -/
theorem component_eq_iff_mem {G : Graph Q} {x y : Q} :
    component G x = component G y ↔ y ∈ component G x :=
  ⟨fun h => h.symm ▸ mem_component_self G y,
    fun h => component_eq_of_mutual (mem_component.mp h).1 (mem_component.mp h).2⟩

/-- An SCC is already nonempty and strongly connected; only closure remains
to establish that it is a sink. -/
theorem sink_component_iff_closed (G : Graph Q) (q : Q) :
    Sink G (component G q) ↔ Closed G (component G q) := by
  rw [sink_iff_nonempty_closed_stronglyConnected]
  exact ⟨fun h => h.2.1, fun h => ⟨⟨q, mem_component_self G q⟩, h,
    fun x hx y hy => (mem_component.mp hx).2.trans (mem_component.mp hy).1⟩⟩

theorem Sink.component_eq {G : Graph Q} {V : Finset Q} {x : Q}
    (hV : Sink G V) (hx : x ∈ V) : component G x = V := by
  apply Finset.Subset.antisymm (component_subset_of_mem hV.2.1 hx)
  intro y hy
  exact mem_component.mpr
    ⟨sink_stronglyConnected hV x hx y hy, sink_stronglyConnected hV y hy x hx⟩

/-- An explicit finite family of all sink components. -/
noncomputable def sinks (G : Graph Q) : Finset (Finset Q) := by
  classical
  exact (Finset.univ : Finset Q).powerset.filter (Sink G)

@[simp] theorem mem_sinks {G : Graph Q} {C : Finset Q} :
    C ∈ sinks G ↔ Sink G C := by
  classical
  simp [sinks]

theorem exists_minimumSink [Nonempty Q] (G : Graph Q) :
    ∃ V : Finset Q, MinimumSink G V := by
  classical
  obtain ⟨C, _, hC⟩ := exists_sink_subset
    (Finset.univ_nonempty : (Finset.univ : Finset Q).Nonempty) (closed_univ G)
  obtain ⟨V, hV, hmin⟩ := (sinks G).exists_min_image Finset.card
    ⟨C, mem_sinks.mpr hC⟩
  exact ⟨V, mem_sinks.mp hV, fun D hD => hmin D (mem_sinks.mpr hD)⟩

theorem sink_univ_iff [Nonempty Q] (G : Graph Q) :
    Sink G (Finset.univ : Finset Q) ↔ ∀ x y : Q, Path G x y := by
  constructor
  · intro hG x y
    exact sink_stronglyConnected hG x (Finset.mem_univ x) y (Finset.mem_univ y)
  · intro hG
    apply sink_iff_nonempty_closed_stronglyConnected.mpr
    refine ⟨Finset.univ_nonempty, closed_univ G, ?_⟩
    intro x hx y hy
    exact hG x y

theorem sinks_pairwiseDisjoint (G : Graph Q) :
    (sinks G : Set (Finset Q)).PairwiseDisjoint id := by
  intro C hC D hD hCD
  exact distinct_sinks_disjoint (mem_sinks.mp hC) (mem_sinks.mp hD) hCD

/-- A disjoint family of nonempty subsets has at most `|Q|` members. -/
theorem sinks_card_le (G : Graph Q) : (sinks G).card ≤ Fintype.card Q := by
  classical
  exact (Finset.card_le_card_biUnion (sinks_pairwiseDisjoint G)
    (fun C hC => (mem_sinks.mp hC).1)).trans (Finset.card_le_univ _)

/-- The minimum sinks form a subfamily of the already disjoint sink family. -/
noncomputable def minimumSinks (G : Graph Q) : Finset (Finset Q) := by
  classical
  exact (sinks G).filter (MinimumSink G)

@[simp] theorem mem_minimumSinks {G : Graph Q} {C : Finset Q} :
    C ∈ minimumSinks G ↔ MinimumSink G C := by
  classical
  simp only [minimumSinks, Finset.mem_filter, mem_sinks]
  exact and_iff_right_of_imp fun h => h.1

theorem minimumSinks_card_le (G : Graph Q) :
    (minimumSinks G).card ≤ Fintype.card Q := by
  classical
  exact (Finset.card_filter_le (sinks G) (MinimumSink G)).trans (sinks_card_le G)

theorem minimumSinks_pairwiseDisjoint (G : Graph Q) :
    (minimumSinks G : Set (Finset Q)).PairwiseDisjoint id := by
  classical
  exact (sinks_pairwiseDisjoint G).subset (Finset.filter_subset (MinimumSink G) (sinks G))

/-- Listing every minimum sink uses at most one entry for each state. -/
theorem minimumSinks_total_card_le (G : Graph Q) :
    (∑ C ∈ minimumSinks G, C.card) ≤ Fintype.card Q := by
  classical
  calc
    (∑ C ∈ minimumSinks G, C.card) = ((minimumSinks G).biUnion id).card :=
      (Finset.card_biUnion (minimumSinks_pairwiseDisjoint G)).symm
    _ ≤ Fintype.card Q := Finset.card_le_univ _

end CompleteReachability
