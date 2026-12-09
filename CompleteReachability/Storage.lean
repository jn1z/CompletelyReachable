import CompleteReachability.PermutationAction
import CompleteReachability.LowerBound

/-!
# Mandatory array space and inputs attaining it

The initialized Out slots for permutation letters and inverse-list headers
for singular letters give an actual sigma*n family of distinct word cells.
The lower bound holds independently of subsequent list allocations. Passing
inputs exist for every n,sigma ≥ 2.
-/

namespace CompleteReachability.Storage

open DraftV30 PermutationAction

universe u v
variable {Q : Type u} {Alphabet : Type v}
variable [Fintype Q] [DecidableEq Q] [Fintype Alphabet]

abbrev Singular (A : Automaton Q Alphabet) := {a : Alphabet // ¬ excluded A a = ∅}

noncomputable instance labelFintype (A : Automaton Q Alphabet) : Fintype (Label A) :=
  Fintype.ofFinite _

noncomputable instance singularFintype (A : Automaton Q Alphabet) : Fintype (Singular A) :=
  Fintype.ofFinite _

/-- One outgoing permutation slot, or one singular inverse-list header. -/
abbrev MandatoryCell (A : Automaton Q Alphabet) := (Label A × Q) ⊕ (Singular A × Q)

theorem mandatory_cells (A : Automaton Q Alphabet) :
    Fintype.card (MandatoryCell A) = Fintype.card Alphabet * Fintype.card Q := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod]
  have hsing : Fintype.card (Singular A) = Fintype.card Alphabet - Fintype.card (Label A) :=
    Fintype.card_subtype_compl (fun a => excluded A a = ∅)
  have hp : Fintype.card (Label A) ≤ Fintype.card Alphabet :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  rw [hsing, ← Nat.add_mul, Nat.add_sub_of_le hp]

/-- Any word-addressed allocation giving different mandatory cells different
addresses already occupies at least one word per input table entry. -/
theorem mandatory_allocation_lower_bound (A : Automaton Q Alphabet)
    {Address : Type*} [Fintype Address] (address : MandatoryCell A → Address)
    (hinj : Function.Injective address) :
    Fintype.card Alphabet * Fintype.card Q ≤ Fintype.card Address := by
  rw [← mandatory_cells A]
  exact Fintype.card_le_of_injective address hinj

omit [Fintype Alphabet] in
theorem completelyReachable_passes {A : Automaton Q Alphabet}
    (hn : 2 ≤ Fintype.card Q) (hA : CompletelyReachable A) : OrbitTest A (orbit A) := by
  apply (preliminary_test_iff A).mpr
  intro q
  apply hA
  apply Finset.card_pos.mp
  rw [Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_univ]
  omega

/-- A full cycle and a one-cell defect, duplicating cycle letters as needed,
reach the initialized post-test arrays for every permitted input dimension. -/
theorem passing_inputs_exist (n sigma : ℕ) (hn : 2 ≤ n) (hsigma : 2 ≤ sigma) :
    letI : NeZero n := ⟨by omega⟩
    ∃ A : Automaton (ZMod n) (Fin sigma), OrbitTest A (orbit A) ∧
      Fintype.card (MandatoryCell A) = sigma * n := by
  let : NeZero n := ⟨by omega⟩
  let a : Fin sigma := ⟨0, by omega⟩
  let A := LowerBound.modifiedCycle a (0 : ZMod n)
  refine ⟨A, completelyReachable_passes ?_ (LowerBound.modified_completelyReachable hn hsigma a 0), ?_⟩
  · simpa only [ZMod.card] using hn
  · simpa only [Fintype.card_fin, ZMod.card] using mandatory_cells A

end CompleteReachability.Storage
