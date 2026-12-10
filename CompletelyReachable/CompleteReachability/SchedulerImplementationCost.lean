import CompleteReachability.SchedulerImplementationSelection
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Occurrence-sensitive costs of Algorithm 2

Adjacency lists and returned batches are lists, not edge sets: all counts below
include repeated occurrences. The work charge counts every dispatched Visit,
scan and image test, every inverse-list entry, and every generated image entry.
Outgoing-edge enumeration is represented by its actual visit tasks. Head pops
are charged separately by their exact recursive loop count.
-/

namespace CompleteReachability
namespace SchedulerImplementation

noncomputable section

universe u v
variable {Q : Type u} [Fintype Q] [DecidableEq Q]

def addedNeighbors (pairs : List (Q × Q)) (x : Q) : List Q :=
  (pairs.filter (fun p => p.1 = x)).map Prod.snd

def installPairs (G : Adjacency Q) (pairs : List (Q × Q)) : Adjacency Q :=
  fun x => addedNeighbors pairs x ++ G x

def Batch (G H : Adjacency Q) (pairs : List (Q × Q)) : Prop :=
  ∀ x, (H x).Perm (installPairs G pairs x)

omit [Fintype Q] in
theorem canonical_batch (G : Adjacency Q) (pairs : List (Q × Q)) :
    Batch G (installPairs G pairs) pairs := fun _ => .refl _

omit [Fintype Q] in
@[simp] theorem mem_addedNeighbors (pairs : List (Q × Q)) (x y : Q) :
    y ∈ addedNeighbors pairs x ↔ (x,y) ∈ pairs := by
  simp only [addedNeighbors, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨u,v⟩, ⟨h, hu⟩, hv⟩
    simp only at hu hv
    subst u v
    exact h
  · exact fun h => ⟨(x,y), ⟨h,rfl⟩,rfl⟩

omit [Fintype Q] in
theorem Batch.mem {G H : Adjacency Q} {pairs : List (Q × Q)} (h : Batch G H pairs)
    (x y : Q) : y ∈ H x ↔ y ∈ G x ∨ (x,y) ∈ pairs := by
  rw [(h x).mem_iff]
  simp [installPairs, or_comm]

omit [Fintype Q] in
theorem graph_addedNeighbors (edges : List (Q × Q)) :
    graph (addedNeighbors edges) = fun x y => (x,y) ∈ edges := by
  funext x y
  exact propext (mem_addedNeighbors edges x y)

omit [Fintype Q] in
theorem Batch.of_edges_append (old pairs : List (Q × Q)) :
    Batch (addedNeighbors old) (addedNeighbors (pairs ++ old)) pairs := by
  intro x
  simp [addedNeighbors, installPairs]

def addedDegree (pairs : List (Q × Q)) (x : Q) : ℕ :=
  (addedNeighbors pairs x).length

def edgeOccurrences (G : Adjacency Q) : ℕ := ∑ x, (G x).length

omit [Fintype Q] in
theorem addedDegree_cons (p : Q × Q) (pairs : List (Q × Q)) (x : Q) :
    addedDegree (p :: pairs) x = addedDegree pairs x + if p.1 = x then 1 else 0 := by
  by_cases hx : p.1 = x <;> simp [addedDegree, addedNeighbors, hx]

theorem sum_addedDegree (pairs : List (Q × Q)) :
    ∑ x, addedDegree pairs x = pairs.length := by
  induction pairs with
  | nil => simp [addedDegree, addedNeighbors]
  | cons p pairs ih =>
      simp only [addedDegree_cons, Finset.sum_add_distrib]
      simp [ih]

omit [Fintype Q] in
theorem Batch.degree {G H : Adjacency Q} {pairs : List (Q × Q)}
    (h : Batch G H pairs) (x : Q) :
    (H x).length = (G x).length + addedDegree pairs x := by
  simpa [installPairs, addedDegree, Nat.add_comm] using (h x).length_eq

theorem Batch.edgeOccurrences_eq {G H : Adjacency Q} {pairs : List (Q × Q)}
    (h : Batch G H pairs) : edgeOccurrences H = edgeOccurrences G + pairs.length := by
  simp only [edgeOccurrences, h.degree, Finset.sum_add_distrib, sum_addedDegree]

theorem generated_length (f : Q → Q) (G : Adjacency Q) (q : Q) :
    (generated f G q).length =
      ∑ x ∈ Finset.univ.filter (fun x => f x = q), (G x).length := by
  have h := (List.Perm.flatMap_right (fun x => (G x).map f) (inverse_perm f q)).length_eq
  calc
    _ = ((Finset.univ.filter (fun x => f x = q)).toList.flatMap
      (fun x => (G x).map f)).length := h
    _ = _ := by simp

theorem inverse_length (f : Q → Q) (q : Q) :
    (inverse f q).length = (Finset.univ.filter (fun x => f x = q)).card := by
  simpa only [Finset.length_toList] using (inverse_perm f q).length_eq

theorem total_inverse_entries (f : Q → Q) :
    ∑ q, (inverse f q).length = Fintype.card Q := by
  simp only [inverse_length, Finset.card_eq_sum_ones]
  rw [Finset.sum_fiberwise]
  simp

theorem total_generated_entries (f : Q → Q) (G : Adjacency Q) :
    ∑ q, (generated f G q).length = edgeOccurrences G := by
  simp only [generated_length, edgeOccurrences]
  exact Finset.sum_fiberwise Finset.univ f (fun x => (G x).length)

def addedImages (f : Q → Q) (pairs : List (Q × Q)) (q : Q) : ℕ :=
  ∑ x ∈ Finset.univ.filter (fun x => f x = q), addedDegree pairs x

theorem sum_addedImages (f : Q → Q) (pairs : List (Q × Q)) :
    ∑ q, addedImages f pairs q = pairs.length := by
  rw [show (∑ q, addedImages f pairs q) = ∑ x, addedDegree pairs x from
    Finset.sum_fiberwise Finset.univ f (addedDegree pairs)]
  exact sum_addedDegree pairs

theorem Batch.generated {G H : Adjacency Q} {pairs : List (Q × Q)}
    (h : Batch G H pairs) (f : Q → Q) (q : Q) :
    (generated f H q).length = (generated f G q).length + addedImages f pairs q := by
  simp only [generated_length, h.degree, Finset.sum_add_distrib, addedImages]

def vertexCredit (f : Q → Q) (G : Adjacency Q) (q : Q) : ℕ :=
  1 + (inverse f q).length + (G q).length + 2 * (generated f G q).length

def unreachedCredit (f : Q → Q) (G : Adjacency Q) (r : Row Q) : ℕ :=
  ∑ q ∈ Finset.univ \ r.reached, vertexCredit f G q

def rowCredit (f : Q → Q) (G : Adjacency Q) (r : Row Q) : ℕ :=
  unreachedCredit f G r + r.ready.length

def costWeight : Task Q → ℕ
  | .visit _ => 1
  | .scan _ _ => 4
  | .emit _ _ => 2

def stackCredit (todo : List (Task Q)) : ℕ := (todo.map costWeight).sum

omit [Fintype Q] [DecidableEq Q] in
@[simp] theorem stackCredit_nil : stackCredit ([] : List (Task Q)) = 0 := rfl

omit [Fintype Q] [DecidableEq Q] in
@[simp] theorem stackCredit_cons (t : Task Q) (todo : List (Task Q)) :
    stackCredit (t :: todo) = costWeight t + stackCredit todo := rfl

omit [Fintype Q] [DecidableEq Q] in
@[simp] theorem stackCredit_append (left right : List (Task Q)) :
    stackCredit (left ++ right) = stackCredit left + stackCredit right := by
  simp [stackCredit]

omit [Fintype Q] [DecidableEq Q] in
@[simp] theorem stackCredit_visits (xs : List Q) :
    stackCredit (xs.map Task.visit) = xs.length := by
  simp [stackCredit, List.map_map, costWeight, Function.comp_def]

omit [Fintype Q] [DecidableEq Q] in
theorem stackCredit_refresh (e : Q) (pairs : List (Q × Q)) :
    stackCredit (refreshTasks e pairs) = 1 + 4 * pairs.length := by
  simp [stackCredit, refreshTasks, List.map_map, costWeight, Function.comp_def,
    Nat.mul_comm]

def instructionCost (f : Q → Q) (G : Adjacency Q) (r : Row Q) : List (Task Q) → ℕ
  | [] => 0
  | .visit q :: _ =>
      if q ∈ r.reached then 1 else 1 + (inverse f q).length + (generated f G q).length
  | _ :: _ => 1

theorem unreachedCredit_mark {f : Q → Q} {E : Finset Q} {G : Adjacency Q}
    {r : Row Q} {q : Q} (hq : q ∉ r.reached) :
    unreachedCredit f G (mark f E G q r) + vertexCredit f G q =
      unreachedCredit f G r := by
  change (∑ x ∈ ((Finset.univ : Finset Q) \ insert q r.reached), vertexCredit f G x) +
    vertexCredit f G q = _
  rw [Finset.sdiff_insert]
  exact Finset.sum_erase_add _ _ (by simp [hq])

/-- The cost is derived for each actual instruction, including the inverse and
image loops of a fresh Visit. Ready entries retain one credit for their pop. -/
theorem Step.work_paid {f : Q → Q} {E : Finset Q} {G : Adjacency Q}
    {r s : Row Q} {todo rest : List (Task Q)} (h : Step f E G r todo s rest) :
    rowCredit f G s + stackCredit rest + instructionCost f G r todo ≤
      rowCredit f G r + stackCredit todo := by
  cases h with
  | seen hq => simp [instructionCost, hq, costWeight]
  | visit hq =>
      have hm := unreachedCredit_mark (f := f) (E := E) (G := G) hq
      simp only [vertexCredit, mark] at hm
      simp only [rowCredit, mark, List.length_append, List.length_reverse,
        stackCredit_append, stackCredit_visits, stackCredit_cons, costWeight,
        instructionCost, ite_eq_right hq]
      omega
  | scanReached => simp [instructionCost, costWeight]; omega
  | scanUnreached => simp [instructionCost, costWeight]
  | emitReached => simp [rowCredit, unreachedCredit, push, instructionCost, costWeight]; omega
  | emitUnreached => simp [instructionCost, costWeight]

inductive WorkExecution (f : Q → Q) (E : Finset Q) (G : Adjacency Q) :
    Row Q → List (Task Q) → Row Q → List (Task Q) → ℕ → Prop
  | refl (r : Row Q) (todo : List (Task Q)) : WorkExecution f E G r todo r todo 0
  | tail {r s t : Row Q} {todo rest final : List (Task Q)} {cost : ℕ}
      (previous : WorkExecution f E G r todo s rest cost)
      (step : Step f E G s rest t final) :
      WorkExecution f E G r todo t final (cost + instructionCost f G s rest)

theorem WorkExecution.forget {f : Q → Q} {E : Finset Q} {G : Adjacency Q}
    {r s : Row Q} {todo rest : List (Task Q)} {cost : ℕ}
    (h : WorkExecution f E G r todo s rest cost) : Execution f E G r todo s rest := by
  induction h with
  | refl => exact .refl _ _
  | tail _ hs ih => exact .tail ih hs

theorem Execution.with_work {f : Q → Q} {E : Finset Q} {G : Adjacency Q}
    {r s : Row Q} {todo rest : List (Task Q)} (h : Execution f E G r todo s rest) :
    ∃ cost, WorkExecution f E G r todo s rest cost := by
  induction h with
  | refl => exact ⟨0, .refl _ _⟩
  | tail _ hs ih =>
      obtain ⟨cost,hc⟩ := ih
      exact ⟨_, .tail hc hs⟩

theorem WorkExecution.work_paid {f : Q → Q} {E : Finset Q} {G : Adjacency Q}
    {r s : Row Q} {todo rest : List (Task Q)} {cost : ℕ}
    (h : WorkExecution f E G r todo s rest cost) :
    rowCredit f G s + stackCredit rest + cost ≤ rowCredit f G r + stackCredit todo := by
  induction h with
  | refl => omega
  | tail _ hs ih =>
      have hp := hs.work_paid
      omega

theorem Batch.rowCredit_le {G H : Adjacency Q} {pairs : List (Q × Q)}
    (h : Batch G H pairs) (f : Q → Q) (r : Row Q) :
    rowCredit f H r ≤ rowCredit f G r + 3 * pairs.length := by
  have hvert : ∀ q, vertexCredit f H q = vertexCredit f G q +
      (addedDegree pairs q + 2 * addedImages f pairs q) := by
    intro q
    simp only [vertexCredit, h.degree, h.generated]
    omega
  have hsum : (∑ q ∈ Finset.univ \ r.reached,
      (addedDegree pairs q + 2 * addedImages f pairs q)) ≤ 3 * pairs.length := by
    calc
      _ ≤ ∑ q, (addedDegree pairs q + 2 * addedImages f pairs q) :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = _ := by simp [Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_addedDegree, sum_addedImages]; omega
  simp only [Finset.sum_add_distrib] at hsum
  simp only [rowCredit, unreachedCredit, hvert, Finset.sum_add_distrib]
  omega

theorem rowCredit_prune (f : Q → Q) (G : Adjacency Q) (r : Row Q) :
    rowCredit f G (pruneRow r) + popCount r.reached r.ready = rowCredit f G r := by
  have h := pop_accounting r.reached r.ready
  simpa [rowCredit, unreachedCredit, pruneRow, Nat.add_assoc] using
    congrArg (unreachedCredit f G r + ·) h

theorem initial_rowCredit (f : Q → Q) (E : Finset Q) (d : Q) :
    rowCredit f (fun _ => []) (initialRow E d) = 2 * Fintype.card Q + 1 := by
  have hz : ∀ q, (generated f (fun _ => []) q).length = 0 := by
    intro q
    simp [generated_length]
  simp only [rowCredit, unreachedCredit, initialRow, Finset.sdiff_empty,
    vertexCredit, hz, List.length_nil,
    mul_zero, add_zero, List.length_singleton]
  simp [Finset.sum_add_distrib, total_inverse_entries, Nat.two_mul]

theorem WorkExecution.refresh_paid {f : Q → Q} {E : Finset Q}
    {G H : Adjacency Q} {pairs : List (Q × Q)} {e : Q} {r raw : Row Q} {cost : ℕ}
    (hb : Batch G H pairs)
    (h : WorkExecution f E H r (refreshTasks e pairs) raw [] cost) :
    rowCredit f H (pruneRow raw) + cost + popCount raw.reached raw.ready ≤
      rowCredit f G r + 1 + 7 * pairs.length := by
  have hp := h.work_paid
  have hb' := hb.rowCredit_le f r
  have hpop := rowCredit_prune f H raw
  rw [stackCredit_nil, stackCredit_refresh] at hp
  omega

end
end SchedulerImplementation
end CompleteReachability
