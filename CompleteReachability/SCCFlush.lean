import Lasso.SCC.LiveStack

/-!
# Exact cost of the live-stack flush

`counted` is `Lasso.liveFlush` with an iteration counter.  Each iteration
removes one live-stack entry, erases its live-index slot, and marks it dead.
Erasing the counter gives the original operation on all inputs.  The slice
emitted as a component has exactly the number of entries this loop removes.
-/

namespace CompleteReachability.SCCFlush

open Lasso

universe u
variable {Q : Type u} [BEq Q] [Hashable Q]

def counted (live : Array Q) (index : Std.HashMap Q Nat)
    (dead : Std.HashSet Q) (pos : Nat) :
    (Array Q × Std.HashMap Q Nat × Std.HashSet Q) × Nat :=
  if live.size > pos then
    match live.back? with
    | none => ((live, index, dead), 0)
    | some q =>
        let result := counted live.pop (index.erase q) (dead.insert q) pos
        (result.1, result.2 + 1)
  else ((live, index, dead), 0)
termination_by live.size
decreasing_by simp only [Array.size_pop]; omega

/-- Instrumentation leaves every output array and table unchanged. -/
theorem erasure (pos : Nat) :
    ∀ (live : Array Q) (index : Std.HashMap Q Nat) (dead : Std.HashSet Q),
      (counted live index dead pos).1 = liveFlush live index dead pos := by
  intro live index dead
  induction live, index, dead using counted.induct (pos := pos) with
  | case1 live index dead hgt hnone =>
      unfold counted liveFlush
      simp only [hgt, ite_true, hnone]
  | case2 live index dead hgt q hback ih =>
      unfold counted liveFlush
      simpa only [hgt, ite_true, hback] using ih
  | case3 live index dead hle =>
      unfold counted liveFlush
      simp only [hle, ite_false]

theorem balance (pos : Nat) :
    ∀ (live : Array Q) (index : Std.HashMap Q Nat) (dead : Std.HashSet Q),
      (counted live index dead pos).1.1.size + (counted live index dead pos).2 = live.size := by
  intro live index dead
  induction live, index, dead using counted.induct (pos := pos) with
  | case1 live index dead hgt hnone =>
      unfold counted
      simp only [hgt, ite_true, hnone, Nat.add_zero]
  | case2 live index dead hgt q hback ih =>
      unfold counted
      simp only [hgt, ite_true, hback]
      have hsize : live.pop.size = live.size - 1 := Array.size_pop
      omega
  | case3 live index dead hle =>
      unfold counted
      simp only [hle, ite_false, Nat.add_zero]

/-- The decrement used by traversal accounting is the literal loop count. -/
theorem iterations_eq_decrement (live : Array Q) (index : Std.HashMap Q Nat)
    (dead : Std.HashSet Q) (pos : Nat) :
    (counted live index dead pos).2 = live.size - (liveFlush live index dead pos).1.size := by
  have h := balance pos live index dead
  rw [erasure] at h
  omega

theorem iterations_eq_sub (live : Array Q) (index : Std.HashMap Q Nat)
    (dead : Std.HashSet Q) (pos : Nat) :
    (counted live index dead pos).2 = live.size - pos := by
  by_cases hpos : pos ≤ live.size
  · rw [iterations_eq_decrement, liveFlush_size pos live index dead hpos]
  · have hle : ¬ live.size > pos := by omega
    unfold counted
    simp only [hle, ite_false]
    omega

/-- Keeping the flushed range as a component list allocates one output node
per retired vertex, with no per-component vertex table. -/
theorem emitted_length (live : Array Q) (index : Std.HashMap Q Nat)
    (dead : Std.HashSet Q) (pos : Nat) :
    (live.extract pos live.size).toList.length = (counted live index dead pos).2 := by
  rw [iterations_eq_sub]
  simp

end CompleteReachability.SCCFlush
