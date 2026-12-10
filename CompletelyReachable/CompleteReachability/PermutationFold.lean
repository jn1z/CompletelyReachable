import CompleteReachability.FiniteQuotient
import Mathlib.Logic.Equiv.Defs
import Lean.Elab.Tactic.Omega

/-!
# Abstract permutation folding for the component routine

This file verifies the mathematical closure computed by folding: the least
equivalence relation containing the supplied pairs and invariant under the
permutation generators. Both forward and backward folds are sound. A finite
saturation process is proved to terminate with exactly this relation.

The saturation process is a mathematical specification that exposes all
consequences at each round. It is not the mutable-slot implementation of
Algorithm 3; its finite round bound is not that algorithm's linear cost bound.
-/

namespace CompleteReachability.PermutationFold

universe u v

variable {Q : Type u} {Alphabet : Type v}

/-- Invariance includes both the outgoing and incoming fold directions. -/
def Stable (P : Alphabet → Equiv.Perm Q) (R : Setoid Q) : Prop :=
  ∀ b x y, R x y ↔ R (P b x) (P b y)

/-- Two retained transitions from one class force equality of their targets. -/
theorem outgoing_fold {P : Alphabet → Equiv.Perm Q} {R : Setoid Q}
    {b : Alphabet} {x y z : Q} (hxy : R (P b x) y) (hxz : R (P b x) z) :
    R y z := R.trans (R.symm hxy) hxz

/-- Two retained transitions into one class force equality of their sources. -/
theorem incoming_fold {P : Alphabet → Equiv.Perm Q} {R : Setoid Q}
    (hR : Stable P R) {b : Alphabet} {x y z : Q}
    (hxz : R (P b x) z) (hyz : R (P b y) z) : R x y :=
  (hR b x y).mpr (R.trans hxz (R.symm hyz))

/-- Saturated classes carry an actual permutation, with reciprocal transitions. -/
def quotientPermutation {P : Alphabet → Equiv.Perm Q} {R : Setoid Q}
    (hR : Stable P R) (b : Alphabet) : Equiv.Perm (Quotient R) where
  toFun := Quotient.map (P b) (fun _ _ h => (hR b _ _).mp h)
  invFun := Quotient.map (P b).symm (fun x y h =>
    (hR b _ _).mpr (by simpa using h))
  left_inv q := by
    induction q using Quotient.inductionOn
    simp
  right_inv q := by
    induction q using Quotient.inductionOn
    simp

@[simp] theorem quotientPermutation_mk {P : Alphabet → Equiv.Perm Q} {R : Setoid Q}
    (hR : Stable P R) (b : Alphabet) (x : Q) :
    quotientPermutation hR b (Quotient.mk R x) = Quotient.mk R (P b x) := rfl

/-- The equivalence and fold rules, generated from the input pairs. -/
inductive Generated (P : Alphabet → Equiv.Perm Q) (E : Q → Q → Prop) : Q → Q → Prop
  | seed {x y} : E x y → Generated P E x y
  | refl (x) : Generated P E x x
  | symm {x y} : Generated P E x y → Generated P E y x
  | trans {x y z} : Generated P E x y → Generated P E y z → Generated P E x z
  | forward (b) {x y} : Generated P E x y → Generated P E (P b x) (P b y)
  | backward (b) {x y} : Generated P E x y →
      Generated P E ((P b).symm x) ((P b).symm y)

def closure (P : Alphabet → Equiv.Perm Q) (E : Q → Q → Prop) : Setoid Q where
  r := Generated P E
  iseqv := ⟨Generated.refl, Generated.symm, Generated.trans⟩

theorem closure_stable (P : Alphabet → Equiv.Perm Q) (E : Q → Q → Prop) :
    Stable P (closure P E) := by
  intro b x y
  constructor
  · exact Generated.forward b
  · intro h
    change Generated P E x y
    simpa using Generated.backward b h

/-- The generated relation is contained in every invariant equivalence
relation containing the original pairs. -/
theorem closure_le {P : Alphabet → Equiv.Perm Q} {E : Q → Q → Prop}
    {R : Setoid Q} (hR : Stable P R) (hE : ∀ x y, E x y → R x y) :
    closure P E ≤ R := by
  intro x y hxy
  induction hxy with
  | seed h => exact hE _ _ h
  | refl x => exact R.refl x
  | symm _ ih => exact R.symm ih
  | trans _ _ ih₁ ih₂ => exact R.trans ih₁ ih₂
  | forward b _ ih => exact (hR b _ _).mp ih
  | backward b _ ih =>
    apply (hR b _ _).mpr
    simpa using ih

theorem closure_isLeast (P : Alphabet → Equiv.Perm Q) (E : Q → Q → Prop) :
    Stable P (closure P E) ∧
    (∀ x y, E x y → closure P E x y) ∧
    ∀ R : Setoid Q, Stable P R → (∀ x y, E x y → R x y) → closure P E ≤ R := by
  exact ⟨closure_stable P E, fun _ _ h => Generated.seed h,
    fun _ hR hE => closure_le hR hE⟩

/-- Ordinary equivalence closure of the seeds does not change their
permutation closure. Thus equivalence-preserving queue operations need only
be justified once, before imposing permutation invariance. -/
theorem closure_eqvGen (P : Alphabet → Equiv.Perm Q) (E : Q → Q → Prop) :
    closure P (Relation.EqvGen.setoid E) = closure P E := by
  apply le_antisymm
  · exact closure_le (closure_stable P E)
      (Setoid.eqvGen_le (fun _ _ h => Generated.seed h))
  · exact closure_le (closure_stable _ _)
      (fun x y h => Generated.seed (Relation.EqvGen.rel x y h))

/-- One fold consequence from already identified source or target states. -/
def Consequence (P : Alphabet → Equiv.Perm Q) (R : Setoid Q) (x y : Q) : Prop :=
  ∃ b u v, R u v ∧
    ((x = P b u ∧ y = P b v) ∨
      (x = (P b).symm u ∧ y = (P b).symm v))

/-- Apply all currently available folds and then take equivalence closure. -/
def expand (P : Alphabet → Equiv.Perm Q) (R : Setoid Q) : Setoid Q :=
  Relation.EqvGen.setoid (fun x y => R x y ∨ Consequence P R x y)

theorem le_expand (P : Alphabet → Equiv.Perm Q) (R : Setoid Q) :
    R ≤ expand P R := by
  intro x y h
  exact Relation.EqvGen.rel _ _ (Or.inl h)

theorem expand_le {P : Alphabet → Equiv.Perm Q} {R S : Setoid Q}
    (hS : Stable P S) (hRS : R ≤ S) : expand P R ≤ S := by
  apply Setoid.eqvGen_le
  intro x y h
  rcases h with h | ⟨b, u, v, huv, h | h⟩
  · exact hRS h
  · rcases h with ⟨rfl, rfl⟩
    exact (hS b u v).mp (hRS huv)
  · rcases h with ⟨rfl, rfl⟩
    apply (hS b _ _).mpr
    simpa using hRS huv

/-- No further folds are available precisely at invariant relations. -/
theorem stable_iff_expand_eq (P : Alphabet → Equiv.Perm Q) (R : Setoid Q) :
    Stable P R ↔ expand P R = R := by
  constructor
  · intro h
    exact le_antisymm (expand_le h le_rfl) (le_expand P R)
  · intro heq b x y
    constructor
    · intro hxy
      rw [← heq]
      exact Relation.EqvGen.rel _ _ (Or.inr ⟨b, x, y, hxy, Or.inl ⟨rfl, rfl⟩⟩)
    · intro hxy
      have h : expand P R ((P b).symm (P b x)) ((P b).symm (P b y)) :=
        Relation.EqvGen.rel _ _ (Or.inr ⟨b, P b x, P b y, hxy, Or.inr ⟨rfl, rfl⟩⟩)
      have h' : expand P R x y := by simpa using h
      exact (show expand P R ≤ R from le_of_eq heq) h'

def iterate (P : Alphabet → Equiv.Perm Q) : ℕ → Setoid Q → Setoid Q
  | 0, R => R
  | k + 1, R => iterate P k (expand P R)

theorem le_iterate (P : Alphabet → Equiv.Perm Q) (R : Setoid Q) (k : ℕ) :
    R ≤ iterate P k R := by
  induction k generalizing R with
  | zero => exact le_rfl
  | succ k ih => exact le_trans (le_expand P R) (ih (expand P R))

theorem iterate_le {P : Alphabet → Equiv.Perm Q} {S : Setoid Q}
    (hS : Stable P S) (k : ℕ) :
    ∀ R : Setoid Q, R ≤ S → iterate P k R ≤ S := by
  induction k with
  | zero => exact fun _ h => h
  | succ k ih => exact fun R h => ih (expand P R) (expand_le hS h)

/-- A nonterminal saturation round merges at least two existing classes. -/
theorem expansion_decreases {P : Alphabet → Equiv.Perm Q} {R : Setoid Q}
    [Finite (Quotient R)] (h : ¬ Stable P R) :
    Nat.card (Quotient (expand P R)) < Nat.card (Quotient R) := by
  apply FiniteQuotient.card_strict
  apply lt_of_le_of_ne (le_expand P R)
  exact fun heq => h ((stable_iff_expand_eq P R).mpr heq.symm)

/-- Saturation consumes at most one round per lost class. Only the initial
quotient must be finite; the underlying state type may be infinite. -/
theorem exists_stable_iterate (P : Alphabet → Equiv.Perm Q) (R : Setoid Q)
    [Finite (Quotient R)] :
    ∃ k, k ≤ Nat.card (Quotient R) - 1 ∧ Stable P (iterate P k R) := by
  classical
  by_cases h : Stable P R
  · exact ⟨0, Nat.zero_le _, h⟩
  · have hd := expansion_decreases h
    have : Finite (Quotient (expand P R)) :=
      Finite.of_surjective _ (FiniteQuotient.map_surjective (le_expand P R))
    have hQ : Nonempty Q := by
      by_contra hempty
      exact h (fun _ x _ => (hempty ⟨x⟩).elim)
    have : Nonempty (Quotient (expand P R)) := hQ.map (Quotient.mk _)
    have hpos : 0 < Nat.card (Quotient (expand P R)) := Nat.card_pos
    obtain ⟨k, hk, hs⟩ := exists_stable_iterate P (expand P R)
    exact ⟨k + 1, by omega, hs⟩
termination_by Nat.card (Quotient R)

/-- Every stable saturation round computes exactly the least invariant closure. -/
theorem stable_iterate_eq_closure (P : Alphabet → Equiv.Perm Q) (E : Q → Q → Prop)
    (k : ℕ) (hs : Stable P (iterate P k (Relation.EqvGen.setoid E))) :
    iterate P k (Relation.EqvGen.setoid E) = closure P E := by
  apply le_antisymm
  · exact iterate_le (closure_stable P E) k _
      (Setoid.eqvGen_le (fun _ _ h => Generated.seed h))
  · exact closure_le hs (fun x y h =>
      le_iterate P (Relation.EqvGen.setoid E) k (Relation.EqvGen.rel x y h))

/-- Starting with the supplied pairs, at most `n - 1` saturation rounds
compute the least invariant equivalence relation. The empty type needs zero
rounds. This is a specification bound, independent of Algorithm 3's costs. -/
theorem finite_folding_correct_linear [Fintype Q]
    (P : Alphabet → Equiv.Perm Q) (E : Q → Q → Prop) :
    ∃ k, k ≤ Fintype.card Q - 1 ∧
      iterate P k (Relation.EqvGen.setoid E) = closure P E := by
  obtain ⟨k, hk, hs⟩ := exists_stable_iterate P (Relation.EqvGen.setoid E)
  have hcard : Nat.card (Quotient (Relation.EqvGen.setoid E)) ≤ Fintype.card Q := by
    simpa using Nat.card_le_card_of_surjective
      (Quotient.mk (Relation.EqvGen.setoid E)) Quot.mk_surjective
  exact ⟨k, le_trans hk (Nat.sub_le_sub_right hcard 1),
    stable_iterate_eq_closure P E k hs⟩

/-- The original quadratic saturation statement follows from the stronger
class-count bound. Its statement is retained for the verification interface. -/
theorem finite_folding_correct [Fintype Q]
    (P : Alphabet → Equiv.Perm Q) (E : Q → Q → Prop) :
    ∃ k, k ≤ Fintype.card Q ^ 2 ∧
      iterate P k (Relation.EqvGen.setoid E) = closure P E := by
  obtain ⟨k, hk, heq⟩ := finite_folding_correct_linear P E
  exact ⟨k, le_trans (le_trans hk (Nat.sub_le _ _)) (Nat.le_pow (by decide)), heq⟩

end CompleteReachability.PermutationFold
