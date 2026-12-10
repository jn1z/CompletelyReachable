import CompleteReachability.DraftV30
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-!
# The transition-query lower bound

All letters of the negative instance are the same full cycle. Changing any
one transition from `q + 1` to `q` makes the automaton completely reachable,
provided a second letter remains unchanged. Consequently any set of queried
cells whose answers determine the decision on the negative instance contains
the entire transition table. The final list bound permits repeated queries.

`DeterminesCR` is the transcript-determination property required of a correct
deterministic decision procedure; this file does not model machine programs.
-/

namespace CompleteReachability
namespace LowerBound

def cycleAutomaton (n sigma : ℕ) : Automaton (ZMod n) (Fin sigma) where
  step _ x := x + 1

def modifiedCycle {n sigma : ℕ} (a : Fin sigma) (q : ZMod n) :
    Automaton (ZMod n) (Fin sigma) where
  step b x := if b = a ∧ x = q then q else x + 1

variable {n sigma : ℕ} [NeZero n]

theorem cycle_image_univ (a : Fin sigma) :
    image (cycleAutomaton n sigma) a Finset.univ = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro x
  exact (mem_image _ _ _ _).mpr
    ⟨x - 1, Finset.mem_univ _, sub_add_cancel x 1⟩

theorem cycle_evalWord_univ (w : List (Fin sigma)) :
    evalWord (cycleAutomaton n sigma) Finset.univ w = Finset.univ := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      rw [evalWord_cons, cycle_image_univ, ih]

theorem cycle_not_completelyReachable (hn : 2 ≤ n) :
    ¬ CompletelyReachable (cycleAutomaton n sigma) := by
  let : Fact (1 < n) := ⟨by omega⟩
  intro h
  obtain ⟨w, hw⟩ := h {0} (Finset.singleton_nonempty _)
  rw [cycle_evalWord_univ] at hw
  have hmem : (1 : ZMod n) ∈ ({0} : Finset (ZMod n)) :=
    hw ▸ Finset.mem_univ 1
  exact one_ne_zero (Finset.mem_singleton.mp hmem)

omit [NeZero n] in
theorem modified_step_other (a b : Fin sigma) (q x : ZMod n) (hba : b ≠ a) :
    (modifiedCycle a q).step b x = x + 1 := by
  simp [modifiedCycle, hba]

theorem modified_excluded_other (a b : Fin sigma) (q : ZMod n) (hba : b ≠ a) :
    excluded (modifiedCycle a q) b = ∅ := by
  apply (Finset.compl_eq_empty_iff _).mpr
  apply Finset.eq_univ_of_forall
  intro x
  apply (mem_image _ _ _ _).mpr
  exact ⟨x - 1, Finset.mem_univ _, by rw [modified_step_other a b q _ hba]; simp⟩

theorem modified_excluded (hn : 2 ≤ n) (a : Fin sigma) (q : ZMod n) :
    excluded (modifiedCycle a q) a = {q + 1} := by
  let : Fact (1 < n) := ⟨by omega⟩
  apply Finset.ext
  intro y
  rw [mem_excluded, Finset.mem_singleton]
  constructor
  · intro hy
    by_contra hne
    have hx : y - 1 ≠ q := by
      intro h
      apply hne
      calc
        y = (y - 1) + 1 := (sub_add_cancel y 1).symm
        _ = q + 1 := congrArg (fun x => x + 1) h
    apply hy
    exact (mem_image _ _ _ _).mpr
      ⟨y - 1, Finset.mem_univ _, by simp [modifiedCycle, hx]⟩
  · rintro rfl hmem
    obtain ⟨x, _, hx⟩ := (mem_image _ _ _ _).mp hmem
    by_cases hxq : x = q
    · subst x
      simp [modifiedCycle] at hx
    · simp [modifiedCycle, hxq] at hx

theorem modified_duplicate (hn : 2 ≤ n) (a : Fin sigma) (q : ZMod n) :
    q ∈ duplicate (modifiedCycle a q) a := by
  let : Fact (1 < n) := ⟨by omega⟩
  have hneq : q - 1 ≠ q := by simp
  apply (mem_duplicate _ _ _).mpr
  exact ⟨q, q - 1, hneq.symm, by simp [modifiedCycle],
    by simp [modifiedCycle, hneq]⟩

theorem modified_initial_safe (hn : 2 ≤ n) (a : Fin sigma) (q : ZMod n) :
    EdgeSound (modifiedCycle a q) (q + 1) q := by
  intro W hW hq
  have havoid : Disjoint (excluded (modifiedCycle a q) a) W := by
    rw [modified_excluded hn]
    exact Finset.disjoint_singleton_left.mpr hq
  exact Finset.disjoint_left.mp (hW.disjoint_duplicate havoid)
    (modified_duplicate hn a q)

theorem modified_safe_shift (a b : Fin sigma) (q s t : ZMod n) (hba : b ≠ a)
    (h : EdgeSound (modifiedCycle a q) s t) :
    EdgeSound (modifiedCycle a q) (s + 1) (t + 1) := by
  have h' := DraftV30.safe_permutation_image (modified_excluded_other a b q hba) h
  simpa only [modified_step_other a b q _ hba] using h'

/-- A property propagated around the full cycle holds at every residue.
Both safe-edge propagation and reverse-cycle connectivity use this same walk. -/
theorem cyclic_induction {P : ZMod n → Prop} (q : ZMod n) (hbase : P q)
    (hstep : ∀ x, P x → P (x + 1)) (t : ZMod n) : P t := by
  have iter : ∀ k : ℕ, P (q + (k : ZMod n)) := by
    intro k
    induction k with
    | zero => simpa using hbase
    | succ k ih =>
        simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hstep (q + k) ih
  have h := iter (t - q).val
  simpa only [ZMod.natCast_zmod_val, add_comm q, sub_add_cancel] using h

theorem modified_safe_reverse (hn : 2 ≤ n) (a b : Fin sigma) (q t : ZMod n)
    (hba : b ≠ a) : EdgeSound (modifiedCycle a q) (t + 1) t := by
  exact cyclic_induction (P := fun x => EdgeSound (modifiedCycle a q) (x + 1) x)
    q (modified_initial_safe hn a q) (fun x hx => modified_safe_shift a b q _ _ hba hx) t

theorem reverse_cycle_connected :
    ∀ s t : ZMod n, Path (fun x y : ZMod n => x = y + 1) s t := by
  intro s t
  apply cyclic_induction (P := fun x => Path (fun x y : ZMod n => x = y + 1) x t)
    t .refl ?_ s
  intro x hx
  exact Relation.ReflTransGen.head rfl hx

theorem modified_completelyReachable (hn : 2 ≤ n) (hsigma : 2 ≤ sigma)
    (a : Fin sigma) (q : ZMod n) : CompletelyReachable (modifiedCycle a q) := by
  let : Nontrivial (Fin sigma) := Fin.nontrivial_iff_two_le.mpr hsigma
  obtain ⟨b, hba⟩ := exists_ne a
  apply completelyReachable_of_graphSound_stronglyConnected
    (G := fun x y : ZMod n => x = y + 1) _ reverse_cycle_connected
  intro x y hxy
  rw [hxy]
  exact modified_safe_reverse hn a b q y hba

section Transcript

universe u v
variable {Q : Type u} {Alphabet : Type v} [Fintype Q] [DecidableEq Q]

/-- Query answers determine the decision if every table agreeing on them has
the same complete-reachability decision. -/
def DeterminesCR (A : Automaton Q Alphabet) (queried : Finset (Alphabet × Q)) : Prop :=
  ∀ B : Automaton Q Alphabet,
    (∀ c ∈ queried, B.step c.1 c.2 = A.step c.1 c.2) →
    (CompletelyReachable B ↔ CompletelyReachable A)

end Transcript

omit [NeZero n] in
/-- Every unqueried cell has a positive completion agreeing with the negative
cycle instance on all queried cells. -/
theorem modified_agrees (a : Fin sigma) (q : ZMod n)
    (queried : Finset (Fin sigma × ZMod n)) (hmissing : (a, q) ∉ queried) :
    ∀ c ∈ queried, (modifiedCycle a q).step c.1 c.2 =
      (cycleAutomaton n sigma).step c.1 c.2 := by
  rintro ⟨b, x⟩ hc
  have hne : ¬ (b = a ∧ x = q) := by
    rintro ⟨rfl, rfl⟩
    exact hmissing hc
  simp [modifiedCycle, cycleAutomaton, hne]

theorem determining_queries_eq_univ (hn : 2 ≤ n) (hsigma : 2 ≤ sigma)
    (queried : Finset (Fin sigma × ZMod n))
    (hdet : DeterminesCR (cycleAutomaton n sigma) queried) : queried = Finset.univ := by
  classical
  apply Finset.eq_univ_of_forall
  rintro ⟨a, q⟩
  by_contra hmissing
  have hiff := hdet (modifiedCycle a q) (modified_agrees a q queried hmissing)
  exact cycle_not_completelyReachable hn
    (hiff.mp (modified_completelyReachable hn hsigma a q))

/-- The negative instance requires exactly the full table as distinct queries. -/
theorem determining_queries_card (hn : 2 ≤ n) (hsigma : 2 ≤ sigma)
    (queried : Finset (Fin sigma × ZMod n))
    (hdet : DeterminesCR (cycleAutomaton n sigma) queried) :
    queried.card = sigma * n := by
  rw [determining_queries_eq_univ hn hsigma queried hdet]
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ZMod.card]

/-- Repeated queries cannot reduce the number of transition lookups. -/
theorem determining_query_list_length (hn : 2 ≤ n) (hsigma : 2 ≤ sigma)
    (queries : List (Fin sigma × ZMod n))
    (hdet : DeterminesCR (cycleAutomaton n sigma) queries.toFinset) :
    sigma * n ≤ queries.length := by
  rw [← determining_queries_card hn hsigma queries.toFinset hdet]
  exact List.toFinset_card_le (l := queries)

end LowerBound
end CompleteReachability
