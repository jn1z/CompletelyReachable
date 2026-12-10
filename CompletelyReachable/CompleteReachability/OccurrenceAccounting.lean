import CompleteReachability.ClosureImplementationInitialize
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Nontrivial equality inputs, counting stored occurrences

An edge occurrence can supply a nontrivial scan equality only until the first
closure that identifies its endpoints. The potential below counts unresolved
stored occurrences and proves that statement even when an edge is stored
repeatedly and scans are interleaved with arbitrary new batches.
-/

namespace CompleteReachability.OccurrenceAccounting

open scoped BigOperators
open ClosureImplementation

universe u
variable {Q : Type u} [DecidableEq Q]

def unresolvedCount (root : Q → Q) (edges : List (Q × Q)) : ℕ :=
  (edges.filter (fun e => root e.1 ≠ root e.2)).length

@[simp] theorem unresolvedCount_nil (root : Q → Q) : unresolvedCount root [] = 0 := rfl

@[simp] theorem unresolvedCount_append (root : Q → Q) (left right : List (Q × Q)) :
    unresolvedCount root (left ++ right) = unresolvedCount root left + unresolvedCount root right := by
  simp [unresolvedCount, List.filter_append]

theorem unresolvedCount_le (root : Q → Q) (edges : List (Q × Q)) :
    unresolvedCount root edges ≤ edges.length := List.length_filter_le _ _

theorem enqueuePairs_length (pending pairs : List (Q × Q)) :
    (enqueuePairs pending pairs).length = pending.length + unresolvedCount id pairs := by
  rw [enqueuePairs_eq_reverse_filter]
  simp [unresolvedCount, Nat.add_comm]

theorem unresolvedCount_map (root : Q → Q) (edges : List (Q × Q)) :
    unresolvedCount id (edges.map (fun e => (root e.1, root e.2))) = unresolvedCount root edges := by
  simp only [unresolvedCount, List.filter_map, List.length_map, Function.comp_def, id_eq]

theorem scan_input_le (root : Q → Q) (edges : List (Q × Q))
    (test : Q × Q → Bool) (s t : Q) :
    (enqueuePairs [] ((edges.filter test).map (fun e => (root e.1, root e.2)) ++
      [(root s, root t)])).length ≤ unresolvedCount root (edges.filter test) + 1 := by
  rw [enqueuePairs_length, List.length_nil, zero_add, unresolvedCount_append,
    unresolvedCount_map]
  have h := unresolvedCount_le id [(root s, root t)]
  simp only [List.length_singleton] at h
  omega

theorem consume_scanned {root next : Q → Q} (edges : List (Q × Q))
    (test : Q × Q → Bool)
    (hcoarse : ∀ x y, root x = root y → next x = next y)
    (hscan : ∀ e ∈ edges, test e = true → next e.1 = next e.2) :
    unresolvedCount next edges + unresolvedCount root (edges.filter test) ≤
      unresolvedCount root edges := by
  simp only [unresolvedCount, ← List.countP_eq_length_filter]
  have hsplit := edges.countP_eq_countP_filter_add (fun e => decide (root e.1 ≠ root e.2)) test
  have hrest : edges.countP (fun e => decide (next e.1 ≠ next e.2)) ≤
      (edges.filter (fun e => !test e)).countP (fun e => decide (root e.1 ≠ root e.2)) := by
    rw [List.countP_filter]
    apply List.countP_mono_left
    intro e he hn
    simp only [decide_eq_true_eq] at hn
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    exact ⟨fun hr => hn (hcoarse _ _ hr), by simpa using (fun ht => hn (hscan e he ht))⟩
  omega

/-- Installing a new edge list adds at most one unit of unresolved credit
per occurrence; all internal scanned occurrences lose their credit. -/
theorem update_input_paid {root next : Q → Q} (edges added : List (Q × Q))
    (test : Q × Q → Bool) (s t : Q)
    (hcoarse : ∀ x y, root x = root y → next x = next y)
    (hscan : ∀ e ∈ edges, test e = true → next e.1 = next e.2) :
    unresolvedCount next (added ++ edges) +
      (enqueuePairs [] ((edges.filter test).map (fun e => (root e.1, root e.2)) ++
        [(root s, root t)])).length ≤
      unresolvedCount root edges + added.length + 1 := by
  have hscan' := consume_scanned edges test hcoarse hscan
  have hinput := scan_input_le root edges test s t
  have hadded := unresolvedCount_le next added
  rw [unresolvedCount_append]
  omega

omit [DecidableEq Q] in
theorem inputs_telescope (potential inputs added : ℕ → ℕ) (k : ℕ)
    (hsteps : ∀ j < k, potential (j + 1) + inputs j ≤ potential j + added j + 1) :
    potential k + (∑ j ∈ Finset.range k, inputs j) ≤
      potential 0 + (∑ j ∈ Finset.range k, added j) + k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have ht := ih (fun j hj => hsteps j (by omega))
      have hs := hsteps k (by omega)
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      omega

omit [DecidableEq Q] in
theorem total_inputs_le (potential inputs added : ℕ → ℕ) (k : ℕ)
    (hzero : potential 0 = 0)
    (hsteps : ∀ j < k, potential (j + 1) + inputs j ≤ potential j + added j + 1) :
    (∑ j ∈ Finset.range k, inputs j) ≤ (∑ j ∈ Finset.range k, added j) + k := by
  have h := inputs_telescope potential inputs added k hsteps
  omega

end CompleteReachability.OccurrenceAccounting
