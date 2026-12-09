import CompleteReachability.GraphBounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Arithmetic of the complexity argument

The graph update bound is proved from graph semantics in GraphBounds.
The results here check the sums and charging inequalities in Lemma 8.1.
They do not assert that the array implementation incurs these costs; that
requires a separate refinement and cost semantics for Algorithms 1–3.
-/

namespace CompleteReachability
namespace DraftV30

open scoped BigOperators

/-- Processing a nontrivial pending component charges at most twice its
number of retired representatives. -/
theorem closure_vertices_le_twice_retired {I : Type*} (batch : Finset I)
    (size : I → ℕ) (hsize : ∀ i ∈ batch, 2 ≤ size i) :
    (∑ i ∈ batch, size i) ≤ 2 * ∑ i ∈ batch, (size i - 1) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hs := hsize i hi
  omega

theorem closure_vertices_le {I : Type*} (batch : Finset I) (size : I → ℕ)
    {n : ℕ} (hsize : ∀ i ∈ batch, 2 ≤ size i)
    (hretired : (∑ i ∈ batch, (size i - 1)) ≤ n - 1) :
    (∑ i ∈ batch, size i) ≤ 2 * (n - 1) :=
  (closure_vertices_le_twice_retired batch size hsize).trans
    (Nat.mul_le_mul_left 2 hretired)

/-- The geometric charging argument for representative-query intersections.
The first term is retained to give an exact telescoping inequality. -/
theorem doubling_sum_le (d : ℕ → ℕ) (k : ℕ)
    (hdouble : ∀ i < k, 2 * d i ≤ d (i + 1)) :
    (∑ i ∈ Finset.range (k + 1), d i) + d 0 ≤ 2 * d k := by
  induction k with
  | zero => simp; omega
  | succ k ih =>
      have ih' := ih (fun i hi => hdouble i (by omega))
      have hlast := hdouble k (by omega)
      rw [Finset.sum_range_succ]
      omega

theorem doubling_sum_le_bound (d : ℕ → ℕ) (k N : ℕ)
    (hdouble : ∀ i < k, 2 * d i ≤ d (i + 1)) (hN : d k ≤ N) :
    (∑ i ∈ Finset.range (k + 1), d i) ≤ 2 * N := by
  have hsum := doubling_sum_le d k hdouble
  omega

/-- The last internal update doubles its intersection too, so the sum of
all pre-update intersection sizes fits in the original orbit itself. -/
theorem doubling_sum_le_capacity (d : ℕ → ℕ) (k N : ℕ)
    (hdouble : ∀ i < k, 2 * d i ≤ d (i + 1)) (hlast : 2 * d k ≤ N) :
    (∑ i ∈ Finset.range (k + 1), d i) ≤ N := by
  have hsum := doubling_sum_le d k hdouble
  omega

/-- Two directed pairs per retired root, and one per outgoing visit. -/
theorem stored_pairs_le {n retired outgoing pairs : ℕ}
    (hr : retired ≤ n - 1) (ho : outgoing ≤ n - 1)
    (hp : pairs = 2 * retired + outgoing) : pairs ≤ 3 * (n - 1) := by
  omega

/-- One initial record and at most two insertions per stored pair and singular
letter: the inverse-list scan and the direct image test. -/
theorem candidate_records_le {n singular pairs records : ℕ}
    (hpairs : pairs ≤ 3 * (n - 1))
    (hrecords : records ≤ singular + 2 * singular * pairs) :
    records ≤ singular + 6 * singular * (n - 1) := by
  have hm := Nat.mul_le_mul_left (2 * singular) hpairs
  nlinarith

/-- The cost expressions in the five paragraphs of Lemma 8.1 combine to a
linear expression using the preliminary orbit bound, without any logarithm. -/
theorem maintenance_cost_arithmetic {p r n sigma : ℕ}
    (hr : 1 ≤ r) (hrn : r ≤ n) (horbit : p + r ≤ sigma) :
    r * r + (p + 1) * n + r * n + (p + 1) * n + r * n + n
      ≤ 6 * sigma * n := by
  have hrr := Nat.mul_le_mul_left r hrn
  have hn := Nat.mul_le_mul_right n hr
  have hbudget := Nat.mul_le_mul_right n horbit
  nlinarith

/-- Permutation slots and singular-letter headers together have one linear
contribution for every input letter. This is the space lower-bound arithmetic. -/
theorem space_partition_identity {p sigma n : ℕ} (hp : p ≤ sigma) :
    p * n + (sigma - p) * n = sigma * n := by
  rw [← Nat.add_mul, Nat.add_sub_of_le hp]

end DraftV30
end CompleteReachability
