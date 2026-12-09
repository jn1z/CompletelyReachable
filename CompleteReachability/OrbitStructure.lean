import CompleteReachability.DraftV30
import Mathlib.GroupTheory.Perm.Finite

/-!
# Graph components under a permutation action

The core of Lemma 5.4 is stated for a fiber-transitive family of graph
automorphisms.  Taking the fibers to be permutation orbits supplies these
symmetries.  The theorem applies to the graph induced by any strongly connected
component of the orbit quotient. A lifted quotient return and finite order of
a state automorphism reverse every internal path. Weak-component equality,
component images, and sink status then follow from this one principle.
-/

namespace CompleteReachability
namespace DraftV30

universe u v
variable {Q : Type u} {I : Type v}

/-- Projection of the state graph onto a fixed orbit partition. -/
def OrbitGraph (G : Graph Q) (orbit : Q → I) : Graph I :=
  fun i j => ∃ x y, orbit x = i ∧ orbit y = j ∧ G x y

/-- The exact symmetry properties used from a permutation-group action. -/
def FiberSymmetric (G : Graph Q) (orbit : Q → I) : Prop :=
  ∀ x y, orbit x = orbit y → ∃ g : Q ≃ Q,
    g x = y ∧ (∀ z, orbit (g z) = orbit z) ∧
      (∀ s t, G (g s) (g t) ↔ G s t)

theorem orbit_path {G : Graph Q} {orbit : Q → I} {x y : Q}
    (h : Path G x y) : Path (OrbitGraph G orbit) (orbit x) (orbit y) :=
  Relation.ReflTransGen.lift orbit (fun x y hxy => ⟨x, y, rfl, rfl, hxy⟩) _ _ h

/-- The path-lifting assertion displayed in the proof of Lemma 5.4. -/
theorem lift_orbit_path {G : Graph Q} {orbit : Q → I}
    (hsym : FiberSymmetric G orbit) {i j : I}
    (h : Path (OrbitGraph G orbit) i j) :
    ∀ x, orbit x = i → ∃ y, orbit y = j ∧ Path G x y := by
  induction h with
  | refl => exact fun x hx => ⟨x, hx, .refl⟩
  | @tail j k hij hjk ih =>
      intro x hx
      obtain ⟨z, hz, hxz⟩ := ih x hx
      obtain ⟨s, t, hs, ht, hst⟩ := hjk
      obtain ⟨g, hgs, hgo, hgg⟩ := hsym s z (hs.trans hz.symm)
      refine ⟨g t, (hgo t).trans ht, hxz.tail ?_⟩
      have hedge := (hgg s t).mpr hst
      simpa only [hgs] using hedge

theorem path_map_equiv {G : Graph Q} (g : Q ≃ Q)
    (hg : ∀ x y, G x y → G (g x) (g y)) {x y : Q}
    (hp : Path G x y) : Path G (g x) (g y) :=
  Relation.ReflTransGen.lift g hg _ _ hp

/-- A path whose projected endpoints admit a return path is itself reversible.
Only the state type must be finite; the orbit-label type may be arbitrary. -/
theorem path_return_of_orbit_path [Finite Q] {G : Graph Q} {orbit : Q → I}
    (hsym : FiberSymmetric G orbit) {x y : Q} (hxy : Path G x y)
    (hback : Path (OrbitGraph G orbit) (orbit y) (orbit x)) : Path G y x := by
  obtain ⟨z, hz, hyz⟩ := lift_orbit_path hsym hback y rfl
  obtain ⟨g, hg, _, hG⟩ := hsym x z hz.symm
  have hmap := fun a b h => (hG a b).mpr h
  have hxg : Path G x (g x) := hg.symm ▸ hxy.trans hyz
  have hpow : ∀ n : ℕ, Path G x ((g ^ n) x) := by
    intro n
    induction n with
    | zero => exact .refl
    | succ n ih =>
        simpa only [pow_succ', Equiv.Perm.mul_apply] using
          hxg.trans (path_map_equiv g hmap ih)
  obtain ⟨n, hn, hgn⟩ := (isOfFinOrder_of_finite g).exists_pow_eq_one
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hreturn : Path G (g x) x := by
    simpa only [← Equiv.Perm.mul_apply, ← pow_succ', hgn, Equiv.Perm.one_apply] using
      path_map_equiv g hmap (hpow m)
  exact hyz.trans (hg ▸ hreturn)

theorem path_map_equiv_iff {G : Graph Q} (g : Q ≃ Q)
    (hg : ∀ x y, G (g x) (g y) ↔ G x y) (x y : Q) :
    Path G (g x) (g y) ↔ Path G x y := by
  constructor
  · intro hp
    have h := path_map_equiv g.symm (fun a b h =>
      (hg (g.symm a) (g.symm b)).mp (by simpa using h)) hp
    simpa using h
  · exact path_map_equiv g (fun a b h => (hg a b).mpr h)

theorem component_image_equiv [Fintype Q] [DecidableEq Q] {G : Graph Q} (g : Q ≃ Q)
    (hg : ∀ x y, G (g x) (g y) ↔ G x y) (x : Q) :
    (component G x).image g = component G (g x) := by
  apply Finset.coe_injective
  ext y
  simp only [Finset.coe_image, Set.mem_image_equiv, Finset.mem_coe, mem_component]
  simpa only [Equiv.apply_symm_apply] using
    and_congr (path_map_equiv_iff g hg x (g.symm y)).symm
      (path_map_equiv_iff g hg (g.symm y) x).symm

variable [Fintype Q] [DecidableEq Q]

omit [Fintype Q] in
theorem sink_image_equiv {G : Graph Q} (g : Q ≃ Q)
    (hg : ∀ s t, G (g s) (g t) ↔ G s t)
    {V : Finset Q} (hV : Sink G V) : Sink G (V.image g) := by
  apply sink_iff_nonempty_closed_stronglyConnected.mpr
  refine ⟨Finset.image_nonempty.mpr hV.1, ?_, ?_⟩
  · intro x hx y hxy
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    have hsy : G s (g.symm y) := (hg s (g.symm y)).mp (by simpa using hxy)
    exact Finset.mem_image.mpr ⟨g.symm y, hV.2.1 s hs (g.symm y) hsy,
      g.apply_symm_apply y⟩
  · intro x hx y hy
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
    exact path_map_equiv g (fun s t h => (hg s t).mpr h)
      (sink_stronglyConnected hV s hs t ht)

omit [DecidableEq Q] in
theorem edge_component_eq_of_orbit_connected [Nonempty Q]
    {G : Graph Q} {orbit : Q → I} (hsym : FiberSymmetric G orbit)
    (hconn : ∀ i j, Path (OrbitGraph G orbit) i j)
    {x y : Q} (hxy : G x y) : component G x = component G y := by
  exact component_eq_of_mutual (path_of_edge hxy)
    (path_return_of_orbit_path hsym (path_of_edge hxy) (hconn _ _))

/-- Reachability after edge directions are ignored. -/
abbrev WeakPath (G : Graph Q) := Path (fun x y => G x y ∨ G y x)

omit [Fintype Q] [DecidableEq Q] in
/-- When every edge has a return path, ignoring directions adds no reachability. -/
theorem weakPath_iff_mutual {G : Graph Q}
    (hreturn : ∀ x y, G x y → Path G y x) {x y : Q} :
    WeakPath G x y ↔ Path G x y ∧ Path G y x := by
  constructor
  · intro hp
    induction hp with
    | refl => exact ⟨.refl, .refl⟩
    | @tail y z hxy hyz ih =>
        rcases hyz with hyz | hzy
        · exact ⟨ih.1.tail hyz, (hreturn y z hyz).trans ih.2⟩
        · exact ⟨ih.1.trans (hreturn z y hzy), (path_of_edge hzy).trans ih.2⟩
  · exact fun hp => Relation.ReflTransGen.mono (fun _ _ h => Or.inl h) _ _ hp.1

omit [DecidableEq Q] in
theorem weakPath_iff_component_of_orbit_connected [Nonempty Q]
    {G : Graph Q} {orbit : Q → I} (hsym : FiberSymmetric G orbit)
    (hconn : ∀ i j, Path (OrbitGraph G orbit) i j) {x y : Q} :
    WeakPath G x y ↔ y ∈ component G x := by
  rw [mem_component]
  exact weakPath_iff_mutual (fun _ _ h =>
    path_return_of_orbit_path hsym (path_of_edge h) (hconn _ _))

/-- The induced graph is kept on `Q`; vertices outside `U` are isolated. -/
def InducedGraph (G : Graph Q) (U : Finset Q) : Graph Q :=
  fun x y => G x y ∧ x ∈ U ∧ y ∈ U

def PathConvex (G : Graph Q) (U : Finset Q) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, ∀ z, Path G x z → Path G z y → z ∈ U

omit [Fintype Q] [DecidableEq Q] in
theorem induced_path {G : Graph Q} {U : Finset Q} {x y : Q}
    (hp : Path (InducedGraph G U) x y) : Path G x y :=
  Relation.ReflTransGen.mono (fun _ _ h => h.1) _ _ hp

omit [Fintype Q] [DecidableEq Q] in
theorem path_induced {G : Graph Q} {U : Finset Q} (hc : PathConvex G U)
    {x y : Q} (hp : Path G x y) (hx : x ∈ U) (hy : y ∈ U) :
    Path (InducedGraph G U) x y := by
  induction hp with
  | refl => exact .refl
  | @tail y z hxy hyz ih =>
      have hy' : y ∈ U := hc x hx z hy y hxy (path_of_edge hyz)
      exact (ih hy').tail ⟨hyz, hy', hy⟩

omit [DecidableEq Q] in
theorem component_induced_eq {G : Graph Q} {U : Finset Q}
    (hc : PathConvex G U) {q : Q} (hq : q ∈ U) :
    component (InducedGraph G U) q = component G q := by
  apply Finset.ext
  intro t
  constructor
  · intro ht
    exact mem_component.mpr ⟨induced_path (mem_component.mp ht).1,
      induced_path (mem_component.mp ht).2⟩
  · intro ht
    obtain ⟨hqt, htq⟩ := mem_component.mp ht
    have htU := hc q hq q hq t hqt htq
    exact mem_component.mpr ⟨path_induced hc hqt hq htU, path_induced hc htq htU hq⟩

variable [Fintype I] [DecidableEq I]

/-- States whose orbit labels lie in one SCC of the orbit quotient. -/
noncomputable def OrbitRegion (G : Graph Q) (orbit : Q → I) (i : I) : Finset Q := by
  classical
  exact Finset.univ.filter (fun q => orbit q ∈ component (OrbitGraph G orbit) i)

omit [DecidableEq Q] in
@[simp] theorem mem_orbitRegion {G : Graph Q} {orbit : Q → I} {i : I} {q : Q} :
    q ∈ OrbitRegion G orbit i ↔ orbit q ∈ component (OrbitGraph G orbit) i := by
  classical
  simp only [OrbitRegion, Finset.mem_filter, Finset.mem_univ, true_and]

omit [DecidableEq Q] in
/-- Every state SCC projects onto its whole quotient SCC. In particular,
it meets every original orbit in that region, not just its starting orbit. -/
theorem orbitRegion_component_image {G : Graph Q} {orbit : Q → I}
    (hsym : FiberSymmetric G orbit) {i : I} {q : Q}
    (hq : q ∈ OrbitRegion G orbit i) :
    (component G q).image orbit = component (OrbitGraph G orbit) i := by
  obtain ⟨hiq, hqi⟩ := mem_component.mp (mem_orbitRegion.mp hq)
  ext j
  constructor
  · intro hj
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
    exact mem_component.mpr ⟨hiq.trans (orbit_path (mem_component.mp hy).1),
      (orbit_path (mem_component.mp hy).2).trans hqi⟩
  · intro hj
    obtain ⟨hij, hji⟩ := mem_component.mp hj
    obtain ⟨y, hy, hqy⟩ := lift_orbit_path hsym (hqi.trans hij) q rfl
    exact Finset.mem_image.mpr ⟨y, mem_component.mpr
      ⟨hqy, path_return_of_orbit_path hsym hqy (hy.symm ▸ hji.trans hiq)⟩, hy⟩

omit [DecidableEq Q] in
/-- An H-path cannot leave the union of the orbits in one quotient SCC and return. -/
theorem orbitRegion_pathConvex (G : Graph Q) (orbit : Q → I) (i : I) :
    PathConvex G (OrbitRegion G orbit i) := by
  intro x hx y hy z hxz hzy
  obtain ⟨hix, hxi⟩ := mem_component.mp (mem_orbitRegion.mp hx)
  obtain ⟨hiy, hyi⟩ := mem_component.mp (mem_orbitRegion.mp hy)
  exact mem_orbitRegion.mpr
    (mem_component.mpr ⟨hix.trans (orbit_path hxz), (orbit_path hzy).trans hyi⟩)

omit [DecidableEq Q] in
/-- The SCCs in one orbit region are exactly the weak components of its
induced graph, completing the component assertions of Lemma 5.4. -/
theorem orbitRegion_weakPath_iff {G : Graph Q} {orbit : Q → I}
    (hsym : FiberSymmetric G orbit) {i : I} {x y : Q}
    (hx : x ∈ OrbitRegion G orbit i) :
    WeakPath (InducedGraph G (OrbitRegion G orbit i)) x y ↔ y ∈ component G x := by
  have hc := orbitRegion_pathConvex G orbit i
  rw [← component_induced_eq hc hx, mem_component]
  apply weakPath_iff_mutual
  intro s t hst
  have his := (mem_component.mp (mem_orbitRegion.mp hst.2.1)).1
  have hti := (mem_component.mp (mem_orbitRegion.mp hst.2.2)).2
  exact path_induced hc (path_return_of_orbit_path hsym (path_of_edge hst.1)
    (hti.trans his)) hst.2.2 hst.2.1

/-- All components within an orbit region are permutation images of one sink
of the induced graph.  This is the main assertion of Lemma 5.4. -/
theorem orbitRegion_components {G : Graph Q} {orbit : Q → I}
    (hsym : FiberSymmetric G orbit) {i : I}
    (hne : (OrbitRegion G orbit i).Nonempty) :
    ∃ V : Finset Q, V.Nonempty ∧ V ⊆ OrbitRegion G orbit i ∧
      ∀ q ∈ OrbitRegion G orbit i,
        Sink (InducedGraph G (OrbitRegion G orbit i)) (component G q) ∧
          ∃ g : Q ≃ Q, component G q = V.image g := by
  obtain ⟨a, ha⟩ := hne
  have hc := orbitRegion_pathConvex G orbit i
  refine ⟨component G a, ⟨a, mem_component_self G a⟩, ?_, ?_⟩
  · intro y hy
    exact hc a ha a ha y (mem_component.mp hy).1 (mem_component.mp hy).2
  · intro q hq
    have hlocal : Sink (InducedGraph G (OrbitRegion G orbit i)) (component G q) := by
      rw [← component_induced_eq hc hq, sink_component_iff_closed,
        component_induced_eq hc hq]
      intro x hx y hxy
      exact (orbitRegion_weakPath_iff hsym hq).mp
        (((orbitRegion_weakPath_iff hsym hq).mpr hx).tail (Or.inl hxy))
    obtain ⟨y, hy, hyq⟩ := Finset.mem_image.mp
      ((orbitRegion_component_image hsym ha).symm ▸ mem_orbitRegion.mp hq)
    obtain ⟨g, hgy, _, hgg⟩ := hsym y q hyq
    refine ⟨hlocal, g, ?_⟩
    rw [component_eq_iff_mem.mpr hy, component_image_equiv g hgg, hgy]

theorem orbitRegion_components_equal_card {G : Graph Q} {orbit : Q → I}
    (hsym : FiberSymmetric G orbit) {i : I} {x y : Q}
    (hx : x ∈ OrbitRegion G orbit i) (hy : y ∈ OrbitRegion G orbit i) :
    (component G x).card = (component G y).card := by
  obtain ⟨V, _, _, hV⟩ := orbitRegion_components hsym ⟨x, hx⟩
  obtain ⟨g, hg⟩ := (hV x hx).2
  obtain ⟨h, hh⟩ := (hV y hy).2
  rw [hg, hh]
  exact (Finset.card_image_of_injOn (fun _ _ _ _ heq => g.injective heq)).trans
    (Finset.card_image_of_injOn (fun _ _ _ _ heq => h.injective heq)).symm

omit [DecidableEq Q] in
/-- The final sink-status assertion of Lemma 5.4. -/
theorem orbitRegion_sink_iff {G : Graph Q} {orbit : Q → I}
    (hsym : FiberSymmetric G orbit) {i : I} {q : Q}
    (hq : q ∈ OrbitRegion G orbit i) :
    Sink G (component G q) ↔
      Sink (OrbitGraph G orbit) (component (OrbitGraph G orbit) i) := by
  constructor
  · intro hqSink
    apply (sink_component_iff_closed _ i).mpr
    rw [← orbitRegion_component_image hsym hq]
    intro j hj k hjk
    obtain ⟨x, hx, hxj⟩ := Finset.mem_image.mp hj
    obtain ⟨y, hy, hxy⟩ := lift_orbit_path hsym (path_of_edge hjk) x hxj
    exact Finset.mem_image.mpr ⟨y, closed_path hqSink.2.1 hx hxy, hy⟩
  · intro hS
    apply (sink_component_iff_closed G q).mpr
    intro x hx y hxy
    have hqy := (mem_component.mp hx).1.tail hxy
    have hyi := (mem_component.mp
      (closed_path hS.2.1 (mem_orbitRegion.mp hq) (orbit_path hqy))).2
    have hiq := (mem_component.mp (mem_orbitRegion.mp hq)).1
    exact mem_component.mpr ⟨hqy, path_return_of_orbit_path hsym hqy (hyi.trans hiq)⟩

omit [Fintype Q] [DecidableEq Q] in
theorem closed_iff_of_same_paths {G H : Graph Q}
    (hp : ∀ x y, Path G x y ↔ Path H x y) {S : Finset Q} :
    Closed G S ↔ Closed H S := by
  constructor
  · intro hc x hx y hxy
    exact closed_path hc hx ((hp x y).mpr (path_of_edge hxy))
  · intro hc x hx y hxy
    exact closed_path hc hx ((hp x y).mp (path_of_edge hxy))

omit [Fintype Q] [DecidableEq Q] in
theorem sink_iff_of_same_paths {G H : Graph Q}
    (hp : ∀ x y, Path G x y ↔ Path H x y) {S : Finset Q} :
    Sink G S ↔ Sink H S := by
  simp only [Sink, closed_iff_of_same_paths hp]

omit [DecidableEq Q] in
theorem component_eq_of_same_paths {G H : Graph Q}
    (hp : ∀ x y, Path G x y ↔ Path H x y) (q : Q) :
    component G q = component H q := by
  apply Finset.ext
  intro t
  simp only [mem_component, hp]

omit [DecidableEq Q] in
/-- The stored orbit graph may have different edges, provided it has the
same reachability as the projected graph, exactly as in Lemma 5.4. -/
theorem orbitRegion_sink_iff_of_same_paths {G : Graph Q} {orbit : Q → I}
    (hsym : FiberSymmetric G orbit) {K : Graph I}
    (hK : ∀ i j, Path K i j ↔ Path (OrbitGraph G orbit) i j)
    {i : I} {q : Q} (hq : q ∈ OrbitRegion G orbit i) :
    Sink G (component G q) ↔ Sink K (component K i) := by
  rw [component_eq_of_same_paths hK i]
  exact (orbitRegion_sink_iff hsym hq).trans (sink_iff_of_same_paths hK).symm

end DraftV30
end CompleteReachability
