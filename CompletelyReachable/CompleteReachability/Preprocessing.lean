import CompleteReachability.SchedulerImplementationCost

/-!
# Linear construction of the inverse lists

Each input state causes one transition-table read and one push into its target
bucket. Iterating the fixed state enumeration backward produces exactly the
lists used by the scheduler, without one scan of the state set per target.
-/

namespace CompleteReachability.Preprocessing

open scoped BigOperators

universe u v
variable {Q : Type u} {Alphabet : Type v} [DecidableEq Q]

def push (f : Q → Q) (buckets : Q → List Q) (x : Q) : Q → List Q :=
  fun q => if f x = q then x :: buckets q else buckets q

def build (f : Q → Q) : List Q → (Q → List Q) → Q → List Q
  | [], buckets => buckets
  | x :: rest, buckets => build f rest (push f buckets x)

inductive Build (f : Q → Q) : (Q → List Q) → List Q → (Q → List Q) → ℕ → Prop
  | nil (buckets : Q → List Q) : Build f buckets [] buckets 0
  | cons {buckets final : Q → List Q} {x : Q} {rest : List Q} {cost : ℕ}
      (tail : Build f (push f buckets x) rest final cost) :
      Build f buckets (x :: rest) final (cost + 1)

theorem build_execution (f : Q → Q) (xs : List Q) (buckets : Q → List Q) :
    Build f buckets xs (build f xs buckets) xs.length := by
  induction xs generalizing buckets with
  | nil => exact .nil buckets
  | cons x rest ih => exact .cons (ih (push f buckets x))

theorem Build.cost {f : Q → Q} {before after : Q → List Q} {xs : List Q} {cost : ℕ}
    (h : Build f before xs after cost) : cost = xs.length := by
  induction h with
  | nil => rfl
  | cons _ ih => simp only [List.length_cons, ih]

theorem Build.result {f : Q → Q} {before after : Q → List Q} {xs : List Q} {cost : ℕ}
    (h : Build f before xs after cost) : after = build f xs before := by
  induction h with
  | nil => rfl
  | cons _ ih => exact ih

theorem build_bucket (f : Q → Q) (xs : List Q) (buckets : Q → List Q) (q : Q) :
    build f xs buckets q = xs.reverse.filter (fun x => f x = q) ++ buckets q := by
  induction xs generalizing buckets with
  | nil => rfl
  | cons x rest ih =>
      rw [build, ih, List.reverse_cons, List.filter_append]
      by_cases hx : f x = q <;> simp [push, hx, List.append_assoc]

def inverseBuckets (f : Q → Q) (order : List Q) : Q → List Q :=
  build f order.reverse (fun _ => [])

theorem inverseBuckets_bucket (f : Q → Q) (order : List Q) (q : Q) :
    inverseBuckets f order q = order.filter (fun x => f x = q) := by
  simp only [inverseBuckets, build_bucket, List.reverse_reverse, List.append_nil]

variable [Fintype Q]

noncomputable def tables (f : Q → Q) : Q → List Q := inverseBuckets f Finset.univ.toList

theorem tables_eq_inverse (f : Q → Q) : tables f = SchedulerImplementation.inverse f := by
  funext q
  exact inverseBuckets_bucket f Finset.univ.toList q

theorem tables_execution (f : Q → Q) :
    Build f (fun _ => []) Finset.univ.toList.reverse (tables f) (Fintype.card Q) := by
  simpa only [List.length_reverse, Finset.length_toList, Finset.card_univ]
    using (show Build f (fun _ => []) Finset.univ.toList.reverse
      (tables f) Finset.univ.toList.reverse.length from
        build_execution f Finset.univ.toList.reverse (fun _ => []))

theorem total_stored_entries (f : Q → Q) :
    (∑ q, (tables f q).length) = Fintype.card Q := by
  rw [tables_eq_inverse]
  exact SchedulerImplementation.total_inverse_entries f

omit [DecidableEq Q] in
theorem preprocessing_inverse_cost [Fintype Alphabet] :
    (∑ _a : Alphabet, (Fintype.card Q + Fintype.card Q)) =
      2 * Fintype.card Alphabet * Fintype.card Q := by
  simp only [Finset.sum_const, Finset.card_univ]
  change Fintype.card Alphabet * (Fintype.card Q + Fintype.card Q) = _
  rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm 2]
  omega

theorem mem_excluded_iff_empty (A : Automaton Q Alphabet) (a : Alphabet) (q : Q) :
    q ∈ excluded A a ↔ tables (A.step a) q = [] := by
  rw [tables_eq_inverse]
  rw [List.eq_nil_iff_forall_not_mem]
  simp only [SchedulerImplementation.mem_inverse, mem_excluded, mem_image,
    Finset.mem_univ, true_and, not_exists]

theorem tables_nodup (f : Q → Q) (q : Q) : (tables f q).Nodup := by
  rw [tables_eq_inverse]
  exact (Finset.nodup_toList _).filter _

noncomputable def excludedList (f : Q → Q) : List Q :=
  Finset.univ.toList.filter (fun q => tables f q = [])

noncomputable def duplicateList (f : Q → Q) : List Q :=
  Finset.univ.toList.filter (fun q => 2 ≤ (tables f q).length)

theorem mem_excludedList (A : Automaton Q Alphabet) (a : Alphabet) (q : Q) :
    q ∈ excludedList (A.step a) ↔ q ∈ excluded A a := by
  simp only [excludedList, List.mem_filter, Finset.mem_toList, Finset.mem_univ,
    true_and, decide_eq_true_eq, ← mem_excluded_iff_empty]

theorem mem_duplicateList (A : Automaton Q Alphabet) (a : Alphabet) (q : Q) :
    q ∈ duplicateList (A.step a) ↔ q ∈ duplicate A a := by
  simp only [duplicateList, List.mem_filter, Finset.mem_toList, Finset.mem_univ,
    true_and, decide_eq_true_eq, mem_duplicate]
  rw [← List.toFinset_card_of_nodup (tables_nodup (A.step a) q)]
  change 1 < ((tables (A.step a) q).toFinset).card ↔ _
  rw [Finset.one_lt_card]
  simp only [List.mem_toFinset, tables_eq_inverse, SchedulerImplementation.mem_inverse]
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    exact ⟨x, y, hxy, hx, hy⟩
  · rintro ⟨x, y, hxy, hx, hy⟩
    exact ⟨x, hx, y, hy, hxy⟩

def firstOr (default : Q) (xs : List Q) : Q := xs.head?.getD default

omit [DecidableEq Q] [Fintype Q] in
theorem firstOr_mem {default : Q} {xs : List Q} (hne : xs ≠ []) : firstOr default xs ∈ xs := by
  cases xs with
  | nil => exact False.elim (hne rfl)
  | cons x xs => simp [firstOr]

noncomputable def pick (A : Automaton Q Alphabet) (default : Q) (a : Alphabet) : Q :=
  firstOr default (excludedList (A.step a))

noncomputable def dup (A : Automaton Q Alphabet) (default : Q) (a : Alphabet) : Q :=
  firstOr default (duplicateList (A.step a))

theorem pick_valid (A : Automaton Q Alphabet) (default : Q) : ValidChoice A (pick A default) := by
  intro a ha
  have hne : excludedList (A.step a) ≠ [] := by
    obtain ⟨q, hq⟩ := ha
    have hm := (mem_excludedList A a q).mpr hq
    intro he
    simp only [he, List.not_mem_nil] at hm
  exact (mem_excludedList A a _).mp (firstOr_mem hne)

theorem dup_valid (A : Automaton Q Alphabet) (default : Q) :
    DraftV30.ValidDuplicateChoice A (dup A default) := by
  intro a ha
  have hne : duplicateList (A.step a) ≠ [] := by
    obtain ⟨q, hq⟩ := DraftV30.duplicate_nonempty_of_excluded_nonempty ha
    have hm := (mem_duplicateList A a q).mpr hq
    intro he
    simp only [he, List.not_mem_nil] at hm
  exact (mem_duplicateList A a _).mp (firstOr_mem hne)

end CompleteReachability.Preprocessing
