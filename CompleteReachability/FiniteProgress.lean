import Mathlib.Data.Nat.Find

/-!
# Terminal runs from a finite bound

Any inhabited, bounded family of feasible run lengths has a last length.
An algorithm that can extend every nonterminal run therefore has a terminal
run. The clients supply their actual next-step constructors and finite bounds.
-/

namespace CompleteReachability

/-- A bounded family of natural indices has an inhabited index with no successor. -/
theorem exists_last_of_bounded {P : ℕ → Prop} {bound start : ℕ}
    (hstart : P start) (hbound : ∀ k, P k → k ≤ bound) :
    ∃ k, P k ∧ ¬ P (k + 1) := by
  classical
  have hlast := Nat.findGreatest_spec (hbound start hstart) hstart
  exact ⟨_, hlast, fun next =>
    (Nat.not_succ_le_self _) (Nat.le_findGreatest (hbound _ next) next)⟩

end CompleteReachability
