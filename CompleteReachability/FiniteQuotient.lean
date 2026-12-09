import Mathlib.Data.Setoid.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting finite equivalence classes

Coarsening a finite partition cannot increase its number of classes. It keeps
that number precisely when no classes merge. These facts apply to any finite
quotient, even if the underlying type is infinite.
-/

namespace CompleteReachability.FiniteQuotient

universe u v
variable {Q : Type u} {R S : Setoid Q}

/-- Every class of a coarser relation contains an old class. -/
theorem map_surjective (h : R ≤ S) : Function.Surjective (Setoid.map_of_le h) :=
  Quotient.map_surjective h Function.surjective_id

/-- Coarsening cannot create classes. -/
theorem card_mono [Finite (Quotient R)] (h : R ≤ S) :
    Nat.card (Quotient S) ≤ Nat.card (Quotient R) :=
  Nat.card_le_card_of_surjective _ (map_surjective h)

/-- If coarsening loses no classes, the relation is unchanged. -/
theorem eq_of_card_le [Finite (Quotient R)] (h : R ≤ S)
    (hc : Nat.card (Quotient R) ≤ Nat.card (Quotient S)) : R = S := by
  have hinj := ((map_surjective h).bijective_of_nat_card_le hc).1
  apply le_antisymm h
  intro x y hxy
  exact Quotient.exact (hinj (Quotient.sound hxy))

/-- Every genuine merge consumes at least one class. -/
theorem card_strict [Finite (Quotient R)] (h : R < S) :
    Nat.card (Quotient S) < Nat.card (Quotient R) := by
  apply lt_of_le_of_ne (card_mono h.le)
  intro hc
  exact h.ne (eq_of_card_le h.le hc.ge)

variable {B : Type v} [Fintype Q] [DecidableEq B]

/-- The classes of a labeling map are counted by its distinct labels. -/
theorem card_ker (f : Q → B) :
    Nat.card (Quotient (Setoid.ker f)) = (Finset.univ.image f).card := by
  rw [Nat.card_congr (Setoid.quotientKerEquivRange f)]
  have heq : Set.range f = ↑(Finset.univ.image f) := by ext y; simp
  rw [heq]
  exact Nat.card_eq_finsetCard _

end CompleteReachability.FiniteQuotient
