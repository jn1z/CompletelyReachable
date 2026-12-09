import CompleteReachability.Representative
import CompleteReachability.ActionStructure
import CompleteReachability.Complexity

/-!
# Charging the actual parent queries to orbit intersections

The query cost is the number of recursive calls in `Representative.Find`.
Class cardinalities are split over the original permutation orbits. The
doubling used in the charge is derived from graph components and the group
action, rather than postulated as a bound on the query cost.
-/

namespace CompleteReachability.QueryAccounting

open scoped BigOperators
open DraftV30 PartitionDoubling

universe u v w
variable {Q : Type u} {I : Type v} {Γ : Type w}
variable [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I]

def fiber (orbit : Q → I) (i : I) : Finset Q :=
  Finset.univ.filter (fun q => orbit q = i)

omit [DecidableEq Q] [Fintype I] in
@[simp] theorem mem_fiber {orbit : Q → I} {i : I} {q : Q} :
    q ∈ fiber orbit i ↔ orbit q = i := by simp [fiber]

noncomputable def slice (R : Setoid Q) (orbit : Q → I) (x : Q) (i : I) : Finset Q :=
  intersection R (fiber orbit i) x

omit [DecidableEq Q] [Fintype I] in
@[simp] theorem mem_slice {R : Setoid Q} {orbit : Q → I} {x q : Q} {i : I} :
    q ∈ slice R orbit x i ↔ orbit q = i ∧ R x q := by
  simp [slice]

omit [DecidableEq Q] in
theorem card_eq_sum_slices (R : Setoid Q) (orbit : Q → I) (x : Q) :
    (intersection R Finset.univ x).card =
      ∑ i : I, (slice R orbit x i).card := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise
    (f := orbit) (s := Finset.univ.filter (fun q => R x q))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  change (Finset.univ.filter (fun q => R x q)).card = _
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  ext q
  simp [slice, intersection, fiber, and_comm]

omit [DecidableEq Q] in
theorem sum_fiber_cards (orbit : Q → I) :
    (∑ i : I, (fiber orbit i).card) = Fintype.card Q := by
  have h := Finset.card_eq_sum_card_fiberwise
    (f := orbit) (s := (Finset.univ : Finset Q))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  simpa only [fiber, Finset.card_univ] using h.symm

omit [DecidableEq Q] [Fintype I] in
theorem slice_mono {R S : Setoid Q} (h : R ≤ S) (orbit : Q → I) (x : Q) (i : I) :
    slice R orbit x i ⊆ slice S orbit x i := by
  intro q hq
  exact mem_slice.mpr ⟨(mem_slice.mp hq).1, h (mem_slice.mp hq).2⟩

omit [DecidableEq Q] [Fintype I] in
theorem slice_card_le (R : Setoid Q) (orbit : Q → I) (x : Q) (i : I) :
    (slice R orbit x i).card ≤ (fiber orbit i).card := by
  classical
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem find_cost_le_slices {p p' rho : Q → Q} {q r : Q} {cost : ℕ}
    (h : Representative.Find p q p' r cost)
    (hR : Representative.RootMap p rho)
    (orbit : Q → I) : cost ≤ ∑ i : I, (slice (Setoid.ker rho) orbit q i).card := by
  have hc := h.class_cost hR
  have heq : (Finset.univ.filter (fun v => rho v = rho q)) =
      intersection (Setoid.ker rho) Finset.univ q := by
    ext v
    simp [eq_comm]
  rw [heq, card_eq_sum_slices (Setoid.ker rho) orbit q] at hc
  exact hc

variable [Group Γ] [MulAction Γ Q]

omit [DecidableEq Q] [Fintype I] in
theorem fiber_invariant {orbit : Q → I}
    (horbit : ∀ (g : Γ) x, orbit (g • x) = orbit x) (i : I) :
    ∀ (g : Γ) q, q ∈ fiber orbit i ↔ g • q ∈ fiber orbit i := by
  intro g q
  simp only [mem_fiber, horbit]

omit [Fintype I] in
/-- Transitivity on one original orbit equates every nonempty class slice. -/
theorem nonempty_slice_card {R : Setoid Q} {orbit : Q → I}
    (hR : Invariant (Γ := Γ) R)
    (htrans : ∀ x y, orbit x = orbit y → ∃ g : Γ, g • x = y)
    (horbit : ∀ (g : Γ) x, orbit (g • x) = orbit x)
    {x a : Q} {i : I} (ha : orbit a = i) (hne : (slice R orbit x i).Nonempty) :
    (slice R orbit x i).card = (slice R orbit a i).card := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨g, hg⟩ := htrans y a ((mem_slice.mp hy).1.trans ha.symm)
  have hga : R (g • x) a := by
    simpa only [hg] using (hR g x y).mp (mem_slice.mp hy).2
  have himage := intersection_image g hR (fiber_invariant horbit i) hga
  unfold slice
  rw [← himage]
  exact (Finset.card_image_of_injective _ (MulAction.injective g)).symm

theorem region_slice_card {G : Graph Q} {orbit : Q → I}
    (htrans : ∀ x y, orbit x = orbit y → ∃ g : Γ, g • x = y)
    (horbit : ∀ (g : Γ) x, orbit (g • x) = orbit x)
    (hG : ∀ (g : Γ) x y, G x y ↔ G (g • x) (g • y))
    {i : I} {a x : Q} (ha : a ∈ OrbitRegion G orbit i)
    (hx : x ∈ OrbitRegion G orbit i) (j : I) :
    (slice (componentSetoid G) orbit a j).card =
      (slice (componentSetoid G) orbit x j).card := by
  obtain ⟨g, hg⟩ := orbitRegion_action_transitive htrans horbit hG ha hx
  have himage := intersection_image g (componentSetoid_invariant hG)
    (fiber_invariant horbit j) hg
  unfold slice
  rw [← himage]
  exact (Finset.card_image_of_injective _ (MulAction.injective g)).symm

omit [DecidableEq Q] in
/-- An internal update doubles each affected orbit slice in the global graph.
This is the cardinality used to pay for recursive parent calls. -/
theorem internal_merge_doubles {G H : Graph Q} {orbit : Q → I}
    (htrans : ∀ x y, orbit x = orbit y → ∃ g : Γ, g • x = y)
    (horbit : ∀ (g : Γ) x, orbit (g • x) = orbit x)
    (hG : ∀ (g : Γ) x y, G x y ↔ G (g • x) (g • y))
    (hH : ∀ (g : Γ) x y, H x y ↔ H (g • x) (g • y))
    (hle : GraphExtends G H) {i : I} {a b x : Q}
    (ha : a ∈ OrbitRegion G orbit i) (hb : b ∈ OrbitRegion G orbit i)
    (hx : x ∈ OrbitRegion G orbit i)
    (hmerge : componentSetoid H a b) (hdistinct : ¬ componentSetoid G a b)
    (j : I) : 2 * (slice (componentSetoid G) orbit x j).card ≤
      (slice (componentSetoid H) orbit x j).card := by
  classical
  have hcoarse : componentSetoid G ≤ componentSetoid H := fun _ _ h =>
    ⟨path_of_graphExtends hle h.1, path_of_graphExtends hle h.2⟩
  obtain ⟨g, hg⟩ := orbitRegion_action_transitive htrans horbit hG ha hx
  have hgb : g • b ∈ OrbitRegion G orbit i := by
    apply mem_orbitRegion.mpr
    simpa only [horbit] using mem_orbitRegion.mp hb
  have hnew := (componentSetoid H).trans ((componentSetoid H).symm (hcoarse hg))
    ((componentSetoid_invariant hH g a b).mp hmerge)
  have hold : ¬ componentSetoid G x (g • b) := fun h =>
    hdistinct ((componentSetoid_invariant hG g a b).mpr ((componentSetoid G).trans hg h))
  have hcard := merged_intersections_card_le (O := fiber orbit j) hcoarse hnew hold
  change (slice _ _ _ _).card + (slice _ _ _ _).card ≤ (slice _ _ _ _).card at hcard
  rw [← region_slice_card htrans horbit hG hx hgb j] at hcard
  omega

/-- A local slice charge is paid by the growth at a fixed original-orbit
anchor. This form telescopes across updates affecting different regions. -/
theorem internal_charge_le_growth {G H : Graph Q} {orbit : Q → I}
    (htrans : ∀ x y, orbit x = orbit y → ∃ g : Γ, g • x = y)
    (horbit : ∀ (g : Γ) x, orbit (g • x) = orbit x)
    (hG : ∀ (g : Γ) x y, G x y ↔ G (g • x) (g • y))
    (hH : ∀ (g : Γ) x y, H x y ↔ H (g • x) (g • y))
    (hle : GraphExtends G H) {i j : I} {a b x anchor : Q}
    (ha : a ∈ OrbitRegion G orbit i) (hb : b ∈ OrbitRegion G orbit i)
    (hx : x ∈ OrbitRegion G orbit i) (hanchor : orbit anchor = j)
    (hmerge : componentSetoid H a b) (hdistinct : ¬ componentSetoid G a b) :
    (slice (componentSetoid G) orbit x j).card +
        (slice (componentSetoid G) orbit anchor j).card ≤
      (slice (componentSetoid H) orbit anchor j).card := by
  classical
  have hcoarse : componentSetoid G ≤ componentSetoid H := fun _ _ h =>
    ⟨path_of_graphExtends hle h.1, path_of_graphExtends hle h.2⟩
  by_cases hne : (slice (componentSetoid G) orbit x j).Nonempty
  · have hd := internal_merge_doubles htrans horbit hG hH hle ha hb hx hmerge hdistinct j
    have heqOld := nonempty_slice_card (componentSetoid_invariant hG)
      htrans horbit hanchor hne
    have heqNew := nonempty_slice_card (componentSetoid_invariant hH)
      htrans horbit hanchor (hne.mono (slice_mono hcoarse orbit x j))
    omega
  · have hz : (slice (componentSetoid G) orbit x j).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
    rw [hz, zero_add]
    exact Finset.card_le_card (slice_mono hcoarse orbit anchor j)

noncomputable def orbitPotential (G : Graph Q) (orbit : Q → I) (anchor : I → Q) : ℕ :=
  ∑ i : I, (slice (componentSetoid G) orbit (anchor i) i).card

omit [DecidableEq Q] [Group Γ] [MulAction Γ Q] in
theorem orbitPotential_le (G : Graph Q) (orbit : Q → I) (anchor : I → Q) :
    orbitPotential G orbit anchor ≤ Fintype.card Q := by
  rw [orbitPotential, ← sum_fiber_cards orbit]
  exact Finset.sum_le_sum (fun i _ => slice_card_le _ _ _ _)

omit [DecidableEq Q] [Group Γ] [MulAction Γ Q] in
theorem orbitPotential_mono {G H : Graph Q} (hle : GraphExtends G H)
    (orbit : Q → I) (anchor : I → Q) :
    orbitPotential G orbit anchor ≤ orbitPotential H orbit anchor := by
  apply Finset.sum_le_sum
  intro i _
  apply Finset.card_le_card
  apply slice_mono
  intro u v huv
  exact ⟨path_of_graphExtends hle huv.1, path_of_graphExtends hle huv.2⟩

theorem internal_find_amortized {G H : Graph Q} {orbit : Q → I} {anchor : I → Q}
    (htrans : ∀ x y, orbit x = orbit y → ∃ g : Γ, g • x = y)
    (horbit : ∀ (g : Γ) x, orbit (g • x) = orbit x)
    (hG : ∀ (g : Γ) x y, G x y ↔ G (g • x) (g • y))
    (hH : ∀ (g : Γ) x y, H x y ↔ H (g • x) (g • y))
    (hle : GraphExtends G H) {i : I} {a b x : Q}
    (ha : a ∈ OrbitRegion G orbit i) (hb : b ∈ OrbitRegion G orbit i)
    (hx : x ∈ OrbitRegion G orbit i) (hanchor : ∀ j, orbit (anchor j) = j)
    (hmerge : componentSetoid H a b) (hdistinct : ¬ componentSetoid G a b)
    {p p' rho : Q → Q} {r : Q} {cost : ℕ}
    (hf : Representative.Find p x p' r cost)
    (hR : Representative.RootMap p rho)
    (hclasses : Setoid.ker rho = componentSetoid G) :
    cost + orbitPotential G orbit anchor ≤ orbitPotential H orbit anchor := by
  have hcost := find_cost_le_slices hf hR orbit
  rw [hclasses] at hcost
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset I))
    (fun j _ => internal_charge_le_growth htrans horbit hG hH hle
      ha hb hx (hanchor j) hmerge hdistinct)
  rw [Finset.sum_add_distrib] at hsum
  exact (Nat.add_le_add_right hcost _).trans hsum

/-- Both endpoint queries are paid by the same orbit growth. The second
query uses the parent array produced by the first, including compression. -/
theorem internal_pair_amortized {G H : Graph Q} {orbit : Q → I} {anchor : I → Q}
    (htrans : ∀ x y, orbit x = orbit y → ∃ g : Γ, g • x = y)
    (horbit : ∀ (g : Γ) x, orbit (g • x) = orbit x)
    (hG : ∀ (g : Γ) x y, G x y ↔ G (g • x) (g • y))
    (hH : ∀ (g : Γ) x y, H x y ↔ H (g • x) (g • y))
    (hle : GraphExtends G H) {i : I} {a b : Q}
    (ha : a ∈ OrbitRegion G orbit i) (hb : b ∈ OrbitRegion G orbit i)
    (hanchor : ∀ j, orbit (anchor j) = j)
    (hmerge : componentSetoid H a b) (hdistinct : ¬ componentSetoid G a b)
    {p mid final rho : Q → Q} {ra rb : Q} {ca cb : ℕ}
    (fa : Representative.Find p a mid ra ca) (fb : Representative.Find mid b final rb cb)
    (hR : Representative.RootMap p rho)
    (hclasses : Setoid.ker rho = componentSetoid G) :
    ca + cb + 2 * orbitPotential G orbit anchor ≤ 2 * orbitPotential H orbit anchor := by
  have hca := internal_find_amortized htrans horbit hG hH hle ha hb ha
    hanchor hmerge hdistinct fa hR hclasses
  have hcb := internal_find_amortized htrans horbit hG hH hle ha hb hb
    hanchor hmerge hdistinct fb (fa.rootMap hR) hclasses
  omega

omit [Fintype I] [DecidableEq I] [Group Γ] [MulAction Γ Q] in
theorem find_cost_le_n {p p' : Q → Q} {x r : Q} {cost : ℕ}
    (hf : Representative.Find p x p' r cost) :
    cost ≤ Fintype.card Q := by
  have h := hf.cost_le_closed_card (C := Finset.univ) (Finset.mem_univ x)
    (fun q _ => Finset.mem_univ (p q))
  simpa only [Finset.card_univ] using h

omit [Fintype I] [DecidableEq I] [Group Γ] [MulAction Γ Q] in
theorem external_pair_cost {p mid final : Q → Q} {a b ra rb : Q} {ca cb : ℕ}
    (fa : Representative.Find p a mid ra ca) (fb : Representative.Find mid b final rb cb) :
    ca + cb ≤ 2 * Fintype.card Q := by
  have ha := find_cost_le_n fa
  have hb := find_cost_le_n fb
  omega

omit [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I] [Group Γ] [MulAction Γ Q] in
/-- The potential proof permits arbitrary interleavings of internal and
external updates; no regrouping of the actual query execution is required. -/
theorem trace_amortized (cost potential external : ℕ → ℕ) (n k : ℕ)
    (hstep : ∀ j < k, cost j + 2 * potential j ≤
      2 * potential (j + 1) + 2 * n * external j) :
    (∑ j ∈ Finset.range k, cost j) + 2 * potential 0 ≤
      2 * potential k + 2 * n * ∑ j ∈ Finset.range k, external j := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hp := ih (fun j hj => hstep j (by omega))
      have hs := hstep k (by omega)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.mul_add]
      omega

omit [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I] [Group Γ] [MulAction Γ Q] in
theorem trace_cost_le (cost potential external : ℕ → ℕ) (n k r : ℕ)
    (hstep : ∀ j < k, cost j + 2 * potential j ≤
      2 * potential (j + 1) + 2 * n * external j)
    (hcap : potential k ≤ n) (hexternal : (∑ j ∈ Finset.range k, external j) ≤ r) :
    (∑ j ∈ Finset.range k, cost j) ≤ 2 * (r + 1) * n := by
  have hs := trace_amortized cost potential external n k hstep
  have hm := Nat.mul_le_mul_left (2 * n) hexternal
  nlinarith

end CompleteReachability.QueryAccounting
