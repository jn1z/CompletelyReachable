import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.List.Basic
import Mathlib.Data.Fintype.Card

/-!
# Constructing the two SCC adjacency arrays

The input is a list of directed edge occurrences.  Each loop iteration reads
one occurrence and prepends one node to each of the outgoing and incoming
arrays.  Parallel occurrences are retained.  The array functions below are
the semantic representation of indexed mutable arrays, as in the rest of the
implementation development; their evaluation by Lean is not the RAM model.

`Build` records the literal occurrence loop.  Its iteration count and the
number of allocated adjacency nodes are proved from that loop, with no cost
bound as a constructor premise.
-/

namespace CompleteReachability.SCCAdjacency

universe u
variable {Q : Type u} [DecidableEq Q]

structure Rows (Q : Type u) where
  outgoing : Q → List Q
  incoming : Q → List Q

def empty : Rows Q := ⟨fun _ => [], fun _ => []⟩

def push (rows : Rows Q) (edge : Q × Q) : Rows Q :=
  ⟨Function.update rows.outgoing edge.1 (edge.2 :: rows.outgoing edge.1),
   Function.update rows.incoming edge.2 (edge.1 :: rows.incoming edge.2)⟩

/-- Tail traversal of the stored occurrence list. -/
def buildFrom : Rows Q → List (Q × Q) → Rows Q
  | rows, [] => rows
  | rows, edge :: rest => buildFrom (push rows edge) rest

def build (edges : List (Q × Q)) : Rows Q := buildFrom empty edges

inductive Build : Rows Q → List (Q × Q) → Rows Q → ℕ → Prop
  | done (rows) : Build rows [] rows 0
  | step {rows result edge rest count}
      (tail : Build (push rows edge) rest result count) :
      Build rows (edge :: rest) result (count + 1)

theorem buildFrom_run (rows : Rows Q) (edges : List (Q × Q)) :
    Build rows edges (buildFrom rows edges) edges.length := by
  induction edges generalizing rows with
  | nil => exact .done rows
  | cons edge rest ih => exact .step (ih (push rows edge))

theorem Build.result {rows result : Rows Q} {edges : List (Q × Q)} {count : ℕ}
    (h : Build rows edges result count) : result = buildFrom rows edges := by
  induction h with
  | done => rfl
  | step _ ih => exact ih

theorem Build.count {rows result : Rows Q} {edges : List (Q × Q)} {count : ℕ}
    (h : Build rows edges result count) : count = edges.length := by
  induction h with
  | done => rfl
  | step _ ih => simpa only [List.length_cons] using congrArg (· + 1) ih

theorem mem_push_outgoing (rows : Rows Q) (edge : Q × Q) (x y : Q) :
    y ∈ (push rows edge).outgoing x ↔ (x, y) = edge ∨ y ∈ rows.outgoing x := by
  rcases edge with ⟨a, b⟩
  by_cases hxa : x = a
  · subst x
    simp [push, Function.update]
  · simp [push, Function.update, hxa]

theorem mem_push_incoming (rows : Rows Q) (edge : Q × Q) (x y : Q) :
    x ∈ (push rows edge).incoming y ↔ (x, y) = edge ∨ x ∈ rows.incoming y := by
  rcases edge with ⟨a, b⟩
  by_cases hyb : y = b
  · subst y
    simp [push, Function.update]
  · simp [push, Function.update, hyb]

theorem mem_buildFrom_outgoing (rows : Rows Q) (edges : List (Q × Q)) (x y : Q) :
    y ∈ (buildFrom rows edges).outgoing x ↔
      (x, y) ∈ edges ∨ y ∈ rows.outgoing x := by
  induction edges generalizing rows with
  | nil => simp [buildFrom]
  | cons edge rest ih =>
      rw [buildFrom, ih, mem_push_outgoing]
      simp only [List.mem_cons]
      tauto

theorem mem_buildFrom_incoming (rows : Rows Q) (edges : List (Q × Q)) (x y : Q) :
    x ∈ (buildFrom rows edges).incoming y ↔
      (x, y) ∈ edges ∨ x ∈ rows.incoming y := by
  induction edges generalizing rows with
  | nil => simp [buildFrom]
  | cons edge rest ih =>
      rw [buildFrom, ih, mem_push_incoming]
      simp only [List.mem_cons]
      tauto

@[simp] theorem mem_outgoing (edges : List (Q × Q)) (x y : Q) :
    y ∈ (build edges).outgoing x ↔ (x, y) ∈ edges := by
  simp [build, mem_buildFrom_outgoing, empty]

@[simp] theorem mem_incoming (edges : List (Q × Q)) (x y : Q) :
    x ∈ (build edges).incoming y ↔ (x, y) ∈ edges := by
  simp [build, mem_buildFrom_incoming, empty]

/-- Incoming adjacency is exactly the transpose of outgoing adjacency. -/
theorem transpose (edges : List (Q × Q)) (x y : Q) :
    y ∈ (build edges).incoming x ↔ x ∈ (build edges).outgoing y := by
  simp

/-- The RAM representation keeps one addressed list header per vertex and
direction.  The lists contain the occurrence nodes created by `push`. -/
structure IndexedRows (n : ℕ) where
  outgoing : Vector (List (Fin n)) n
  incoming : Vector (List (Fin n)) n

def Represents {n : ℕ} (indexed : IndexedRows n) (rows : Rows (Fin n)) : Prop :=
  ∀ q : Fin n, indexed.outgoing[q.val] = rows.outgoing q ∧
    indexed.incoming[q.val] = rows.incoming q

def indexedEmpty {n : ℕ} : IndexedRows n :=
  ⟨Vector.replicate n [], Vector.replicate n []⟩

def indexedPush {n : ℕ} (indexed : IndexedRows n) (edge : Fin n × Fin n) :
    IndexedRows n :=
  ⟨indexed.outgoing.set edge.1.val (edge.2 :: indexed.outgoing[edge.1.val]),
   indexed.incoming.set edge.2.val (edge.1 :: indexed.incoming[edge.2.val])⟩

theorem indexedEmpty_represents {n : ℕ} :
    Represents (indexedEmpty : IndexedRows n) empty := by
  intro q
  simp [indexedEmpty, empty]

theorem indexedPush_represents {n : ℕ} {indexed : IndexedRows n} {rows : Rows (Fin n)}
    (h : Represents indexed rows) (edge : Fin n × Fin n) :
    Represents (indexedPush indexed edge) (push rows edge) := by
  intro q
  constructor
  · by_cases hq : q = edge.1
    · subst q
      simp [indexedPush, push, (h edge.1).1]
    · have hv : edge.1.val ≠ q.val := fun he => hq (Fin.ext he.symm)
      simp [indexedPush, push, Function.update, hq, hv, (h q).1]
  · by_cases hq : q = edge.2
    · subst q
      simp [indexedPush, push, (h edge.2).2]
    · have hv : edge.2.val ≠ q.val := fun he => hq (Fin.ext he.symm)
      simp [indexedPush, push, Function.update, hq, hv, (h q).2]

def prepareFrom {n : ℕ} : IndexedRows n → List (Fin n × Fin n) → IndexedRows n
  | indexed, [] => indexed
  | indexed, edge :: rest => prepareFrom (indexedPush indexed edge) rest

theorem prepareFrom_represents {n : ℕ} (edges : List (Fin n × Fin n))
    {indexed : IndexedRows n} {rows : Rows (Fin n)} (h : Represents indexed rows) :
    Represents (prepareFrom indexed edges) (buildFrom rows edges) := by
  induction edges generalizing indexed rows with
  | nil => exact h
  | cons edge rest ih => exact ih (indexedPush_represents h edge)

def prepare {n : ℕ} (edges : List (Fin n × Fin n)) : IndexedRows n :=
  prepareFrom indexedEmpty edges

theorem prepare_represents {n : ℕ} (edges : List (Fin n × Fin n)) :
    Represents (prepare edges) (build edges) :=
  prepareFrom_represents edges indexedEmpty_represents

/-- The closure captures the prepared headers once.  A fresh discovery
copies only its own row into the DFS frame's successor array. -/
def successors {n : ℕ} (edges : List (Fin n × Fin n)) : Fin n → Array (Fin n) :=
  let indexed := prepare edges
  fun q => indexed.outgoing[q.val].toArray

theorem successors_eq {n : ℕ} (edges : List (Fin n × Fin n)) (q : Fin n) :
    successors edges q = ((build edges).outgoing q).toArray :=
  congrArg List.toArray (prepare_represents edges q).1

variable [Fintype Q]

def entries (adj : Q → List Q) : ℕ := ∑ q, (adj q).length

theorem entries_update_cons (adj : Q → List Q) (x y : Q) :
    entries (Function.update adj x (y :: adj x)) = entries adj + 1 := by
  unfold entries
  simp_rw [Function.apply_update (fun _ (xs : List Q) => xs.length)]
  rw [Finset.sum_update_of_mem (Finset.mem_univ x)]
  have h := Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ x)
    (fun q => (adj q).length)
  simp only [List.length_cons]
  omega

theorem buildFrom_entries (rows : Rows Q) (edges : List (Q × Q)) :
    entries (buildFrom rows edges).outgoing = entries rows.outgoing + edges.length ∧
    entries (buildFrom rows edges).incoming = entries rows.incoming + edges.length := by
  induction edges generalizing rows with
  | nil => simp [buildFrom]
  | cons edge rest ih =>
      obtain ⟨hout, hin⟩ := ih (push rows edge)
      simp only [push, entries_update_cons] at hout hin
      simpa only [buildFrom, push, List.length_cons, Nat.add_assoc, Nat.add_comm 1] using
        And.intro hout hin

/-- Exactly one node in each direction is allocated for every occurrence. -/
theorem build_entries (edges : List (Q × Q)) :
    entries (build edges).outgoing = edges.length ∧
    entries (build edges).incoming = edges.length := by
  simpa [build, empty, entries] using buildFrom_entries (empty : Rows Q) edges

/-- Two header-initialization passes, and eight RAM operations per occurrence
for reading its endpoints and creating/linking the two adjacency nodes. -/
def constructionTime (vertices iterations : ℕ) : ℕ :=
  2 * vertices + 8 * iterations

/-- Two vertex-header arrays and two two-word list nodes per occurrence.
The input edge list itself is already present at the call boundary. -/
def constructionWords (vertices iterations : ℕ) : ℕ :=
  2 * vertices + 4 * iterations

theorem Build.resources {rows : Rows Q} {edges : List (Q × Q)} {count : ℕ}
    (h : Build empty edges rows count) :
    constructionTime (Fintype.card Q) count ≤ 8 * (Fintype.card Q + edges.length) ∧
    constructionWords (Fintype.card Q) count ≤ 4 * (Fintype.card Q + edges.length) := by
  rw [h.count]
  simp only [constructionTime, constructionWords]
  omega

end CompleteReachability.SCCAdjacency
