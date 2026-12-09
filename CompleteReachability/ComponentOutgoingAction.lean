import CompleteReachability.ComponentClasses

namespace CompleteReachability.ComponentMaintenance

open DraftV30

universe u v w z
variable {Q : Type u} {I : Type v} {Γ : Type w} {Label : Type z}
variable [Group Γ] [MulAction Γ Q] [DecidableEq Q]

namespace Outgoing

theorem Run.pairs_mono {out : Label → Q → Q} {act : Label → Q → Q}
    {labels : List Label} {initial final : State Q Q} {visits pops : ℕ}
    (run : Run out act labels initial final visits pops) :
    ∀ pair ∈ initial.pairs, pair ∈ final.pairs := by
  induction run with
  | done => exact fun _ h => h
  | skip _ _ ih => exact ih
  | visit _ _ ih =>
      intro p hp
      exact ih p (List.mem_cons_of_mem _ hp)

theorem Run.seed_pair {out : Label → Q → Q} {act : Label → Q → Q}
    {labels : List Label} {seed : Q × Q} {final : State Q Q} {visits pops : ℕ}
    (run : Run out act labels ⟨∅, [seed], []⟩ final visits pops) : seed ∈ final.pairs := by
  cases run with
  | skip already => exact False.elim (Finset.notMem_empty _ already)
  | visit fresh next => exact next.pairs_mono _ List.mem_cons_self

end Outgoing

def rootOut (root : Q → Q) (P : Label → Equiv.Perm Q) (b : Label) (u : Q) : Q :=
  root (P b u)

omit [DecidableEq Q] in
/-- The initial source and every successor are representatives. This fact
depends only on root idempotence, not on group-word provenance. -/
theorem coupled_root_fixed {P : Label → Equiv.Perm Q} {root : Q → Q}
    (hi : ∀ x, root (root x) = root x) (labels : List Label) (s t : Q)
    {pair : Q × Q}
    (hp : Path (Outgoing.CoupledEdge (rootOut root P) (fun b => P b) labels)
      (root s, t) pair) : root pair.1 = pair.1 := by
  cases hp with
  | refl => exact hi s
  | tail _ hedge =>
      obtain ⟨b, _, rfl⟩ := hedge
      exact hi _

omit [DecidableEq Q] in
theorem root_related {R : Setoid Q} {root : Q → Q}
    (hroot : ∀ x y, R x y ↔ root x = root y) (hi : ∀ x, root (root x) = root x)
    (x : Q) : R (root x) x := (hroot _ _).mpr (hi x)

omit [DecidableEq Q] in
/-- Each emitted pair follows one common generator word. Only the first
coordinate is replaced by its current representative. -/
theorem coupled_provenance {P : Label → Equiv.Perm Q} (gen : Label → Γ)
    (hP : ∀ b x, gen b • x = P b x) {R : Setoid Q} {root : Q → Q}
    (hroot : ∀ x y, R x y ↔ root x = root y) (hi : ∀ x, root (root x) = root x)
    (hst : PermutationFold.Stable P R) (labels : List Label) (s t : Q)
    {pair : Q × Q}
    (hp : Path (Outgoing.CoupledEdge (rootOut root P) (fun b => P b) labels)
      (root s, t) pair) :
    ∃ g : Γ, pair.1 = root (g • s) ∧ pair.2 = g • t := by
  induction hp with
  | refl => exact ⟨1, by simp, by simp⟩
  | @tail pair next hpath hedge ih =>
      obtain ⟨g, hu, hz⟩ := ih
      obtain ⟨b, _, rfl⟩ := hedge
      refine ⟨gen b * g, ?_, ?_⟩
      · change root (P b pair.1) = root ((gen b * g) • s)
        rw [mul_smul, hP]
        apply (hroot _ _).mp
        apply (hst b _ _).mp
        rw [hu]
        exact root_related hroot hi _
      · change P b pair.2 = (gen b * g) • t
        rw [hz, mul_smul, hP]

variable [Fintype Q]

/-- Quiescent marked traversal reaches every representative in the group orbit
of its source class, including inverse-generator images. -/
theorem outgoing_group_coverage {P : Label → Equiv.Perm Q} (gen : Label → Γ)
    (hgen : Subgroup.closure (Set.range gen) = ⊤)
    (hP : ∀ b x, gen b • x = P b x) {R : Setoid Q} {root : Q → Q}
    (hroot : ∀ x y, R x y ↔ root x = root y) (hi : ∀ x, root (root x) = root x)
    (hst : PermutationFold.Stable P R) (labels : List Label)
    (hall : ∀ b, b ∈ labels) (s t : Q) {final : Outgoing.State Q Q}
    (hinv : Outgoing.Invariant (rootOut root P) (fun b => P b) labels (root s, t) final)
    (hfinished : final.todo = []) :
    ∀ g : Γ, root (g • s) ∈ final.marked := by
  let V : Finset Q := Finset.univ.filter (fun x => root x ∈ final.marked)
  have hmem : ∀ x, x ∈ V ↔ root x ∈ final.marked := by simp [V]
  have hpending : ∀ x, Outgoing.Pending final x → x ∈ final.marked := by
    intro x hx
    rcases hx with hx | ⟨z, hz⟩
    · exact hx
    · simp only [hfinished, List.not_mem_nil] at hz
  have hclosed : ∀ b x, x ∈ V → P b x ∈ V := by
    intro b x hx
    have hmark := hpending _ (hinv.frontier (root x) ((hmem x).mp hx) b (hall b))
    have hroots : root (P b (root x)) = root (P b x) :=
      (hroot _ _).mp ((hst b _ _).mp (root_related hroot hi x))
    change root (P b (root x)) ∈ final.marked at hmark
    exact (hmem _).mpr (hroots ▸ hmark)
  have hs : s ∈ V := (hmem s).mpr
    (Outgoing.final_coverage hinv hfinished Relation.ReflTransGen.refl)
  intro g
  exact (hmem _).mp ((finite_set_group_invariant gen hgen hP V hclosed g s).mp hs)

omit [Fintype Q] [DecidableEq Q] in
/-- Every emitted outgoing edge represents a path in the new reference graph. -/
theorem outgoing_edge_path {H : Graph Q} {R : Setoid Q} {root : Q → Q}
    (hR : R = componentSetoid H)
    (hroot : ∀ x y, R x y ↔ root x = root y) (hi : ∀ x, root (root x) = root x)
    (s t : Q) {pair : Q × Q}
    (hp : ∃ g : Γ, pair.1 = root (g • s) ∧ pair.2 = g • t) :
    Path (addImages (Γ := Γ) H s t) pair.1 pair.2 := by
  obtain ⟨g, hu, hz⟩ := hp
  rw [hu, hz]
  have hrel := root_related hroot hi (g • s)
  rw [hR] at hrel
  exact (path_of_graphExtends (addImages_extends H s t) hrel.1).tail
    (Or.inr ⟨g, rfl, rfl⟩)

variable [Fintype I] [DecidableEq I]

omit [Fintype Q] [Fintype I] [DecidableEq I] [DecidableEq Q] in
/-- The carried target of every outgoing emission lies outside its source's
updated state component, since their orbit components remain distinct. -/
theorem outgoing_pair_external {H : Graph Q} {K : Graph I} {orbit : Q → I}
    {R : Setoid Q} {root : Q → Q} {s t : Q}
    (hR : R = componentSetoid H)
    (hroot : ∀ x y, R x y ↔ root x = root y) (hi : ∀ x, root (root x) = root x)
    (horbit : ∀ (g : Γ) x, orbit (g • x) = orbit x)
    (hK : ∀ i j, Path K i j ↔ Path (OrbitGraph (addImages (Γ := Γ) H s t) orbit) i j)
    (houtside : ¬ Internal K orbit s t)
    {pair : Q × Q} (hp : ∃ g : Γ, pair.1 = root (g • s) ∧ pair.2 = g • t) :
    ¬ componentSetoid (addImages (Γ := Γ) H s t) pair.1 pair.2 := by
  obtain ⟨g, hu, hz⟩ := hp
  intro hrel
  rw [hu, hz] at hrel
  have hrootrel := root_related hroot hi (g • s)
  rw [hR] at hrootrel
  have hforward : Path (addImages (Γ := Γ) H s t) (g • s) (g • t) :=
    (path_of_graphExtends (addImages_extends H s t) hrootrel.2).trans hrel.1
  have hback : Path (addImages (Γ := Γ) H s t) (g • t) (g • s) :=
    hrel.2.trans (path_of_graphExtends (addImages_extends H s t) hrootrel.1)
  apply houtside
  constructor
  · apply (hK _ _).mpr
    simpa only [horbit] using orbit_path (orbit := orbit) hforward
  · apply (hK _ _).mpr
    simpa only [horbit] using orbit_path (orbit := orbit) hback

end CompleteReachability.ComponentMaintenance
