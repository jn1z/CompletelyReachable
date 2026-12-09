import CompleteReachability.GraphBounds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Sparse-pair accounting from graph changes

For an increasing sequence of finite directed graphs, component and sink
counts never increase and stay positive. Their decreases therefore telescope
to at most `n - 1` each. An outgoing step keeps the SCC partition fixed, so
its old sinks that disappear are counted exactly by the sink-count decrease.

The final `3 * (n - 1)` bound derives both budgets from graph semantics. The
equation specifying two pairs per retired component and one per outgoing
sink loss is an interface to the mutable routine, not a refinement proof of
that routine's arrays or recursion.
-/

namespace CompleteReachability
namespace SparseAccounting

open scoped BigOperators

/-- Exact telescoping for a finite nonincreasing natural-number trace. -/
theorem sum_decreases (count : ℕ → ℕ) (k : ℕ)
    (hmono : ∀ i < k, count (i + 1) ≤ count i) :
    (∑ i ∈ Finset.range k, (count i - count (i + 1))) + count k = count 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hprev := ih (fun i hi => hmono i (by omega))
      have hlast := hmono k (by omega)
      rw [Finset.sum_range_succ]
      omega

universe u
variable {Q : Type u} [Fintype Q] [DecidableEq Q] [Nonempty Q]

theorem components_card_pos (G : Graph Q) : 0 < (components G).card := by
  classical
  let q : Q := Classical.choice ‹Nonempty Q›
  exact Finset.card_pos.mpr ⟨component G q, component_mem_components G q⟩

omit [Nonempty Q] in
theorem components_card_le (G : Graph Q) : (components G).card ≤ Fintype.card Q := by
  classical
  simpa only [components, Finset.card_univ] using
    (Finset.card_image_le : (Finset.univ.image (component G)).card ≤ Finset.univ.card)

omit [DecidableEq Q] in
theorem sinks_card_pos (G : Graph Q) : 0 < (sinks G).card := by
  obtain ⟨C, hC⟩ := exists_minimumSink G
  exact Finset.card_pos.mpr ⟨C, mem_sinks.mpr hC.1⟩

/-- Components retired over the whole trace, as measured by actual SCC counts. -/
noncomputable def retiredClasses (G : ℕ → Graph Q) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, ((components (G i)).card - (components (G (i + 1))).card)

omit [Nonempty Q] in
theorem retiredClasses_add_final (G : ℕ → Graph Q) (k : ℕ)
    (hsteps : ∀ i < k, GraphExtends (G i) (G (i + 1))) :
    retiredClasses G k + (components (G k)).card = (components (G 0)).card :=
  sum_decreases (fun i => (components (G i)).card) k
    (fun i hi => components_card_mono (hsteps i hi))

theorem retiredClasses_le (G : ℕ → Graph Q) (k : ℕ)
    (hsteps : ∀ i < k, GraphExtends (G i) (G (i + 1))) :
    retiredClasses G k ≤ Fintype.card Q - 1 := by
  have hsum := retiredClasses_add_final G k hsteps
  have hstart := components_card_le (G 0)
  have hfinal := components_card_pos (G k)
  omega

omit [DecidableEq Q] in
theorem sink_decreases_le (G : ℕ → Graph Q) (k : ℕ)
    (hsteps : ∀ i < k, GraphExtends (G i) (G (i + 1))) :
    (∑ i ∈ Finset.range k, ((sinks (G i)).card - (sinks (G (i + 1))).card))
      ≤ Fintype.card Q - 1 := by
  have hsum := sum_decreases (fun i => (sinks (G i)).card) k
    (fun i hi => sinks_card_mono (hsteps i hi))
  have hstart := sinks_card_le (G 0)
  have hfinal := sinks_card_pos (G k)
  omega

omit [Nonempty Q] in
/-- With no SCC merges, precisely the removed sink sets account for the decrease. -/
theorem outgoing_loss_eq {G H : Graph Q} (hGH : GraphExtends G H)
    (hsame : ∀ x, component G x = component H x) :
    (sinks G \ sinks H).card = (sinks G).card - (sinks H).card := by
  classical
  exact Finset.card_sdiff_of_subset (sinks_subset_of_components_eq hGH hsame)

/-- Only steps marked as outgoing operations contribute sink losses here. -/
noncomputable def outgoingSinkLosses (G : ℕ → Graph Q) (outgoing : ℕ → Bool)
    (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k,
    if outgoing i then (sinks (G i) \ sinks (G (i + 1))).card else 0

/-- Contractions may also reduce sink counts; ignoring those reductions can
only reduce the budget available to outgoing operations. -/
theorem outgoingSinkLosses_le (G : ℕ → Graph Q) (outgoing : ℕ → Bool) (k : ℕ)
    (hsteps : ∀ i < k, GraphExtends (G i) (G (i + 1)))
    (hsame : ∀ i < k, outgoing i = true →
      ∀ x, component (G i) x = component (G (i + 1)) x) :
    outgoingSinkLosses G outgoing k ≤ Fintype.card Q - 1 := by
  apply le_trans _ (sink_decreases_le G k hsteps)
  unfold outgoingSinkLosses
  apply Finset.sum_le_sum
  intro i hi
  have hik := Finset.mem_range.mp hi
  by_cases hout : outgoing i = true
  · simp only [hout, ↓reduceIte]
    exact (outgoing_loss_eq (hsteps i hik) (hsame i hik hout)).le
  · simp [hout]

/-- The literal outgoing search may keep only one path-realizing edge for a
lost sink. An upper bound on its pairs therefore suffices. -/
theorem emitted_pairs_le_of_le (G : ℕ → Graph Q) (outgoing : ℕ → Bool) (k : ℕ)
    (hsteps : ∀ i < k, GraphExtends (G i) (G (i + 1)))
    (hsame : ∀ i < k, outgoing i = true →
      ∀ x, component (G i) x = component (G (i + 1)) x)
    {pairs : ℕ}
    (hpairs : pairs ≤ 2 * retiredClasses G k + outgoingSinkLosses G outgoing k) :
    pairs ≤ 3 * (Fintype.card Q - 1) := by
  have hretired := retiredClasses_le G k hsteps
  have houtgoing := outgoingSinkLosses_le G outgoing k hsteps hsame
  omega

/-- Two pairs per retired SCC representative and one per outgoing sink loss
give at most `3n - 3` pairs over any graph-monotone trace. -/
theorem emitted_pairs_le (G : ℕ → Graph Q) (outgoing : ℕ → Bool) (k : ℕ)
    (hsteps : ∀ i < k, GraphExtends (G i) (G (i + 1)))
    (hsame : ∀ i < k, outgoing i = true →
      ∀ x, component (G i) x = component (G (i + 1)) x)
    {pairs : ℕ}
    (hpairs : pairs = 2 * retiredClasses G k + outgoingSinkLosses G outgoing k) :
    pairs ≤ 3 * (Fintype.card Q - 1) :=
  emitted_pairs_le_of_le G outgoing k hsteps hsame hpairs.le

end SparseAccounting
end CompleteReachability
