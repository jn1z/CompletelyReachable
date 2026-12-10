import CompleteReachability.DraftV30

/-!
# The preliminary orbit count

This is the counting argument following Lemma 5.1.  It applies to any finite
orbit-index map whose preliminary test has passed: a letter with one excluded
state can certify only one orbit.
-/

namespace CompleteReachability
namespace DraftV30

universe u v w
variable {Q : Type u} {Alphabet : Type v} {I : Type w}
variable [Fintype Q] [DecidableEq Q] [Fintype Alphabet] [Fintype I]

noncomputable def rankOneLetters (A : Automaton Q Alphabet) : Finset Alphabet := by
  classical
  exact Finset.univ.filter (fun a => (excluded A a).card = 1)

noncomputable def permutationLetters (A : Automaton Q Alphabet) : Finset Alphabet := by
  classical
  exact Finset.univ.filter (fun a => excluded A a = ∅)

/-- The passing condition, expressed using the unique excluded state. -/
def OrbitTest (A : Automaton Q Alphabet) (orbit : Q → I) : Prop :=
  ∀ i, ∃ a q, excluded A a = {q} ∧ orbit q = i

/-- Different orbits require different rank-(n-1) letters. -/
theorem orbit_count_le_rankOne {A : Automaton Q Alphabet} {orbit : Q → I}
    (hpass : OrbitTest A orbit) : Fintype.card I ≤ (rankOneLetters A).card := by
  classical
  let letter : I → Alphabet := fun i => (hpass i).choose
  let state : I → Q := fun i => (hpass i).choose_spec.choose
  have spec : ∀ i, excluded A (letter i) = {state i} ∧ orbit (state i) = i :=
    fun i => (hpass i).choose_spec.choose_spec
  let f : I → ↥(rankOneLetters A) := fun i =>
    ⟨letter i, by simp [rankOneLetters, (spec i).1]⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have hletter : letter i = letter j := congrArg Subtype.val hij
    have hsingle : ({state i} : Finset Q) = {state j} :=
      (spec i).1.symm.trans ((congrArg (excluded A) hletter).trans (spec j).1)
    have hstate : state i = state j := Finset.singleton_injective hsingle
    exact (spec i).2.symm.trans ((congrArg orbit hstate).trans (spec j).2)
  simpa using Fintype.card_le_of_injective f hinj

/-- Equation (6): `p + r ≤ sigma`, the ingredient that removes the apparent
orbit-count factor from the final time bound. -/
theorem permutation_count_add_orbit_count_le {A : Automaton Q Alphabet}
    {orbit : Q → I} (hpass : OrbitTest A orbit) :
    (permutationLetters A).card + Fintype.card I ≤ Fintype.card Alphabet := by
  classical
  have hdisj : Disjoint (permutationLetters A) (rankOneLetters A) := by
    apply Finset.disjoint_left.mpr
    intro a hp hr
    have hp' : excluded A a = ∅ := (Finset.mem_filter.mp hp).2
    have hr' : (excluded A a).card = 1 := (Finset.mem_filter.mp hr).2
    simp only [hp', Finset.card_empty] at hr'
    omega
  have hsum : (permutationLetters A).card + (rankOneLetters A).card ≤
      Fintype.card Alphabet := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  have horbits := orbit_count_le_rankOne hpass
  omega

end DraftV30
end CompleteReachability
