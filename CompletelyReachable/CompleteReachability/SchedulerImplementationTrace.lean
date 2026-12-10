import CompleteReachability.SchedulerImplementationCost

/-!
# Persistent-row execution, candidate storage and cumulative work

The traces in this file contain actual instruction executions and pruning;
none of their constructors assumes a reachability, candidate, or cost invariant.
Rows persist across graph changes. The proof charges a new edge occurrence once
for image generation and once for the batch image test, even if it is repeated.
-/

namespace CompleteReachability
namespace SchedulerImplementation

noncomputable section

universe u v
variable {Q : Type u} [Fintype Q] [DecidableEq Q]

def imageCredit (f : Q → Q) (G : Adjacency Q) (r : Row Q) : ℕ :=
  ∑ q ∈ Finset.univ \ r.reached, (generated f G q).length

def candidateCredit (f : Q → Q) (G : Adjacency Q) (r : Row Q) : ℕ :=
  imageCredit f G r + r.ready.length

def pendingWeight : Task Q → ℕ
  | .visit _ => 0
  | _ => 1

def pendingCredit (todo : List (Task Q)) : ℕ := (todo.map pendingWeight).sum

omit [Fintype Q] [DecidableEq Q] in
@[simp] theorem pendingCredit_nil : pendingCredit ([] : List (Task Q)) = 0 := rfl

omit [Fintype Q] [DecidableEq Q] in
@[simp] theorem pendingCredit_cons (t : Task Q) (todo : List (Task Q)) :
    pendingCredit (t :: todo) = pendingWeight t + pendingCredit todo := rfl

omit [Fintype Q] [DecidableEq Q] in
@[simp] theorem pendingCredit_append (left right : List (Task Q)) :
    pendingCredit (left ++ right) = pendingCredit left + pendingCredit right := by
  simp [pendingCredit]

omit [Fintype Q] [DecidableEq Q] in
@[simp] theorem pendingCredit_visits (xs : List Q) :
    pendingCredit (xs.map Task.visit) = 0 := by
  simp [pendingCredit, List.map_map, pendingWeight, Function.comp_def]

omit [Fintype Q] [DecidableEq Q] in
theorem pendingCredit_refresh (e : Q) (pairs : List (Q × Q)) :
    pendingCredit (refreshTasks e pairs) = pairs.length := by
  simp [pendingCredit, refreshTasks, List.map_map, pendingWeight, Function.comp_def]

theorem imageCredit_mark {f : Q → Q} {E : Finset Q} {G : Adjacency Q}
    {r : Row Q} {q : Q} (hq : q ∉ r.reached) :
    imageCredit f G (mark f E G q r) + (generated f G q).length = imageCredit f G r := by
  change (∑ x ∈ ((Finset.univ : Finset Q) \ insert q r.reached), (generated f G x).length) +
    (generated f G q).length = _
  rw [Finset.sdiff_insert]
  exact Finset.sum_erase_add _ _ (by simp [hq])

theorem Step.candidates_paid {f : Q → Q} {E : Finset Q} {G : Adjacency Q}
    {r s : Row Q} {todo rest : List (Task Q)} (h : Step f E G r todo s rest) :
    candidateCredit f G s + pendingCredit rest ≤
      candidateCredit f G r + pendingCredit todo := by
  cases h with
  | seen => simp [pendingWeight]
  | visit hq =>
      have hm := imageCredit_mark (f := f) (E := E) (G := G) hq
      simp only [mark] at hm
      simp only [candidateCredit, mark, List.length_append, List.length_reverse,
        pendingCredit_append, pendingCredit_visits, pendingCredit_cons, pendingWeight]
      omega
  | scanReached => simp [pendingWeight]
  | scanUnreached => simp [pendingWeight]
  | emitReached => simp [candidateCredit, imageCredit, push, pendingWeight]; omega
  | emitUnreached => simp [pendingWeight]

theorem Execution.candidates_paid {f : Q → Q} {E : Finset Q} {G : Adjacency Q}
    {r s : Row Q} {todo rest : List (Task Q)} (h : Execution f E G r todo s rest) :
    candidateCredit f G s + pendingCredit rest ≤
      candidateCredit f G r + pendingCredit todo := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact hs.candidates_paid.trans ih

theorem Batch.candidateCredit_le {G H : Adjacency Q} {pairs : List (Q × Q)}
    (h : Batch G H pairs) (f : Q → Q) (r : Row Q) :
    candidateCredit f H r ≤ candidateCredit f G r + pairs.length := by
  have hsum : (∑ q ∈ Finset.univ \ r.reached, addedImages f pairs q) ≤ pairs.length := by
    calc
      _ ≤ ∑ q, addedImages f pairs q :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = _ := sum_addedImages f pairs
  simp only [candidateCredit, imageCredit, h.generated, Finset.sum_add_distrib]
  omega

theorem candidateCredit_prune (f : Q → Q) (G : Adjacency Q) (r : Row Q) :
    candidateCredit f G (pruneRow r) + popCount r.reached r.ready = candidateCredit f G r := by
  have h := pop_accounting r.reached r.ready
  simpa [candidateCredit, imageCredit, pruneRow, Nat.add_assoc] using
    congrArg (imageCredit f G r + ·) h

theorem initial_candidateCredit (f : Q → Q) (E : Finset Q) (d : Q) :
    candidateCredit f (fun _ => []) (initialRow E d) = 1 := by
  simp [candidateCredit, imageCredit, initialRow, generated_length]

theorem Execution.refresh_candidates_paid {f : Q → Q} {E : Finset Q}
    {G H : Adjacency Q} {pairs : List (Q × Q)} {e : Q} {r raw : Row Q}
    (hb : Batch G H pairs)
    (h : Execution f E H r (refreshTasks e pairs) raw []) :
    candidateCredit f H (pruneRow raw) + popCount raw.reached raw.ready ≤
      candidateCredit f G r + 2 * pairs.length := by
  have hp := h.candidates_paid
  have hb' := hb.candidateCredit_le f r
  have hpop := candidateCredit_prune f H raw
  rw [pendingCredit_nil, pendingCredit_refresh] at hp
  omega

theorem Step.ready_length_mono {f : Q → Q} {E : Finset Q} {G : Adjacency Q}
    {r s : Row Q} {todo rest : List (Task Q)} (h : Step f E G r todo s rest) :
    r.ready.length ≤ s.ready.length := h.growth.2.length_le

/-- Inner execution preserves old discoveries and all old Ready occurrences. -/
theorem Execution.growth {f : Q → Q} {E : Finset Q} {G : Adjacency Q}
    {r s : Row Q} {todo rest : List (Task Q)} (h : Execution f E G r todo s rest) :
    r.reached ⊆ s.reached ∧ r.ready <:+ s.ready := by
  induction h with
  | refl => exact ⟨Finset.Subset.refl _, List.suffix_rfl⟩
  | tail _ hs ih => exact ⟨ih.1.trans hs.growth.1, ih.2.trans hs.growth.2⟩

theorem Execution.ready_length_mono {f : Q → Q} {E : Finset Q} {G : Adjacency Q}
    {r s : Row Q} {todo rest : List (Task Q)} (h : Execution f E G r todo s rest) :
    r.ready.length ≤ s.ready.length := h.growth.2.length_le

structure Ledger where
  work : ℕ
  pops : ℕ
  pushes : ℕ

def zeroLedger : Ledger := ⟨0,0,0⟩

def nextLedger (previous : Ledger) (before raw : Row Q) (work : ℕ) : Ledger :=
  ⟨previous.work + work + popCount raw.reached raw.ready,
    previous.pops + popCount raw.reached raw.ready,
    previous.pushes + (raw.ready.length - before.ready.length)⟩

/-- The trace records persistent rows, occurrence-preserving batches, actual
instruction costs, and the exact destructive head loop. -/
inductive RowRun (f : Q → Q) (E : Finset Q) (e d : Q) :
    Adjacency Q → Row Q → ℕ → ℕ → Ledger → Prop
  | initial : RowRun f E e d (fun _ => []) (initialRow E d) 0 0 zeroLedger
  | refresh {G H : Adjacency Q} {r raw : Row Q} {passes edges work : ℕ}
      {ledger : Ledger} {pairs : List (Q × Q)}
      (previous : RowRun f E e d G r passes edges ledger)
      (batch : Batch G H pairs)
      (run : WorkExecution f E H r (refreshTasks e pairs) raw [] work) :
      RowRun f E e d H (pruneRow raw) (passes+1) (edges+pairs.length)
        (nextLedger ledger r raw work)

theorem RowRun.work_accounting {f : Q → Q} {E : Finset Q} {e d : Q}
    {G : Adjacency Q} {r : Row Q} {passes edges : ℕ} {ledger : Ledger}
    (h : RowRun f E e d G r passes edges ledger) :
    rowCredit f G r + ledger.work ≤ 2 * Fintype.card Q + 1 + passes + 7 * edges := by
  induction h with
  | initial => simp [initial_rowCredit, zeroLedger]
  | refresh _ hb hr ih =>
      have hp := hr.refresh_paid hb
      simp only [nextLedger]
      omega

theorem RowRun.candidate_accounting {f : Q → Q} {E : Finset Q} {e d : Q}
    {G : Adjacency Q} {r : Row Q} {passes edges : ℕ} {ledger : Ledger}
    (h : RowRun f E e d G r passes edges ledger) :
    candidateCredit f G r + ledger.pops ≤ 1 + 2 * edges := by
  induction h with
  | initial => simp [initial_candidateCredit, zeroLedger]
  | refresh _ hb hr ih =>
      have hp := hr.forget.refresh_candidates_paid hb
      simp only [nextLedger]
      omega

/-- This identity identifies the ledger's push count with actual entries
created by fresh visits and successful pair-image tests. -/
theorem RowRun.push_pop_identity {f : Q → Q} {E : Finset Q} {e d : Q}
    {G : Adjacency Q} {r : Row Q} {passes edges : ℕ} {ledger : Ledger}
    (h : RowRun f E e d G r passes edges ledger) :
    r.ready.length + ledger.pops = 1 + ledger.pushes := by
  induction h with
  | initial => simp [initialRow, zeroLedger]
  | @refresh G H r raw passes edges work ledger pairs previous batch run ih =>
      have hm := run.forget.ready_length_mono
      have hp := pop_accounting raw.reached raw.ready
      simp only [nextLedger, pruneRow]
      omega

theorem RowRun.edge_count {f : Q → Q} {E : Finset Q} {e d : Q}
    {G : Adjacency Q} {r : Row Q} {passes edges : ℕ} {ledger : Ledger}
    (h : RowRun f E e d G r passes edges ledger) : edgeOccurrences G = edges := by
  induction h with
  | initial => simp [edgeOccurrences]
  | refresh _ hb _ ih => rw [hb.edgeOccurrences_eq, ih]

theorem RowRun.bounds {f : Q → Q} {E : Finset Q} {e d : Q}
    {G : Adjacency Q} {r : Row Q} {passes edges : ℕ} {ledger : Ledger}
    (h : RowRun f E e d G r passes edges ledger) :
    ledger.work ≤ 2 * Fintype.card Q + 1 + passes + 7 * edges ∧
    1 + ledger.pushes ≤ 1 + 2 * edges ∧ ledger.pops ≤ 1 + ledger.pushes ∧
    r.ready.length ≤ 1 + 2 * edges := by
  have hw := h.work_accounting
  have hc := h.candidate_accounting
  have hi := h.push_pop_identity
  simp only [candidateCredit] at hc
  omega

variable {Alphabet : Type v} [DecidableEq Alphabet]

/-- A whole scheduler history. Every pass runs each singular row on the same
graph snapshot before the next graph update can happen. -/
inductive SchedulerRun (A : Automaton Q Alphabet) (pick dup : Alphabet → Q)
    (letters : Finset Alphabet) :
    Adjacency Q → (Alphabet → Row Q) → ℕ → ℕ → (Alphabet → Ledger) → Prop
  | initial : SchedulerRun A pick dup letters (fun _ => [])
      (fun a => initialRow (excluded A a) (dup a)) 0 0 (fun _ => zeroLedger)
  | refresh {G H : Adjacency Q} {before raw : Alphabet → Row Q}
      {passes edges : ℕ} {ledger : Alphabet → Ledger} {pairs : List (Q × Q)}
      {work : Alphabet → ℕ}
      (previous : SchedulerRun A pick dup letters G before passes edges ledger)
      (batch : Batch G H pairs)
      (runs : ∀ a ∈ letters, WorkExecution (A.step a) (excluded A a) H (before a)
        (refreshTasks (pick a) pairs) (raw a) [] (work a)) :
      SchedulerRun A pick dup letters H (fun a => pruneRow (raw a)) (passes+1)
        (edges+pairs.length) (fun a => nextLedger (ledger a) (before a) (raw a) (work a))

omit [DecidableEq Alphabet] in
theorem SchedulerRun.row {A : Automaton Q Alphabet} {pick dup : Alphabet → Q}
    {letters : Finset Alphabet} {G : Adjacency Q} {rows : Alphabet → Row Q}
    {passes edges : ℕ} {ledger : Alphabet → Ledger}
    (h : SchedulerRun A pick dup letters G rows passes edges ledger) {a : Alphabet}
    (ha : a ∈ letters) :
    RowRun (A.step a) (excluded A a) (pick a) (dup a) G (rows a) passes edges (ledger a) := by
  induction h with
  | initial => exact .initial
  | refresh _ hb hr ih => exact .refresh ih hb (hr a ha)

omit [DecidableEq Alphabet] in
theorem SchedulerRun.bounds {A : Automaton Q Alphabet} {pick dup : Alphabet → Q}
    {letters : Finset Alphabet} {G : Adjacency Q} {rows : Alphabet → Row Q}
    {passes edges : ℕ} {ledger : Alphabet → Ledger}
    (h : SchedulerRun A pick dup letters G rows passes edges ledger) :
    (∑ a ∈ letters, (ledger a).work) ≤
      letters.card * (2 * Fintype.card Q + 1 + passes + 7 * edges) ∧
    (∑ a ∈ letters, (rows a).ready.length) ≤ letters.card * (1 + 2 * edges) ∧
    (∑ a ∈ letters, (1 + (ledger a).pushes)) ≤ letters.card * (1 + 2 * edges) ∧
    (∑ a ∈ letters, (ledger a).pops) ≤ ∑ a ∈ letters, (1 + (ledger a).pushes) := by
  have hb := fun (a : Alphabet) (ha : a ∈ letters) => (h.row ha).bounds
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      _ ≤ ∑ a ∈ letters, (2 * Fintype.card Q + 1 + passes + 7 * edges) :=
        Finset.sum_le_sum (fun a ha => (hb a ha).1)
      _ = _ := by simp
  · calc
      _ ≤ ∑ a ∈ letters, (1 + 2 * edges) :=
        Finset.sum_le_sum (fun a ha => (hb a ha).2.2.2)
      _ = _ := by simp
  · calc
      _ ≤ ∑ a ∈ letters, (1 + 2 * edges) :=
        Finset.sum_le_sum (fun a ha => (hb a ha).2.1)
      _ = _ := by simp
  · exact Finset.sum_le_sum (fun a ha => (hb a ha).2.2.1)

omit [DecidableEq Alphabet] in
/-- The precise inverse-list check used by the pseudocode is the excluded
state test used by the instruction semantics. -/
theorem excluded_iff_inverse_empty (A : Automaton Q Alphabet) (a : Alphabet) (q : Q) :
    q ∈ excluded A a ↔ inverse (A.step a) q = [] := by
  rw [mem_excluded, List.eq_nil_iff_forall_not_mem]
  simp only [mem_inverse, mem_image, Finset.mem_univ, true_and]
  aesop

omit [Fintype Q] [DecidableEq Q] in
theorem workWeight_length (todo : List (Task Q)) : todo.length ≤ workWeight todo := by
  induction todo with
  | nil => rfl
  | cons t todo ih => cases t <;> simp [taskWeight] <;> omega

omit [Fintype Q] [DecidableEq Q] in
theorem workWeight_refresh (e : Q) (pairs : List (Q × Q)) :
    workWeight (refreshTasks e pairs) = 1 + 3 * pairs.length := by
  simp [workWeight, refreshTasks, List.map_map, taskWeight, Function.comp_def,
    Nat.mul_comm]

theorem remaining_le (G : Adjacency Q) (r : Row Q) :
    remaining G r ≤ edgeOccurrences G + Fintype.card Q := by
  calc
    _ ≤ ∑ q, ((G q).length + 1) :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = _ := by simp [Finset.sum_add_distrib, edgeOccurrences]

theorem Execution.potential_mono {f : Q → Q} {E : Finset Q} {G : Adjacency Q}
    {r s : Row Q} {todo rest : List (Task Q)} (h : Execution f E G r todo s rest) :
    potential G s rest ≤ potential G r todo := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
      have hp := hs.potential_decreases
      omega

/-- This bounds every live intermediate task stack, not just finished passes. -/
theorem Execution.live_tasks_bound {f : Q → Q} {E : Finset Q}
    {G H : Adjacency Q} {pairs : List (Q × Q)} {e : Q} {r s : Row Q}
    {todo : List (Task Q)} (hb : Batch G H pairs)
    (h : Execution f E H r (refreshTasks e pairs) s todo) :
    todo.length ≤ Fintype.card Q + 1 + 4 * edgeOccurrences H := by
  have hp := h.potential_mono
  have hr := remaining_le H r
  have ht := workWeight_length todo
  have he := hb.edgeOccurrences_eq
  simp only [potential, workWeight_refresh] at hp
  omega

theorem RowRun.live_ready_bound {f : Q → Q} {E : Finset Q} {e d : Q}
    {G H : Adjacency Q} {r s : Row Q} {passes edges : ℕ} {ledger : Ledger}
    {pairs : List (Q × Q)} {todo : List (Task Q)}
    (h : RowRun f E e d G r passes edges ledger) (hb : Batch G H pairs)
    (hrun : Execution f E H r (refreshTasks e pairs) s todo) :
    s.ready.length ≤ 1 + 2 * (edges + pairs.length) := by
  have hold := h.candidate_accounting
  have hb' := hb.candidateCredit_le f r
  have hp := hrun.candidates_paid
  rw [pendingCredit_refresh] at hp
  simp only [candidateCredit] at hold hb' hp
  omega

end
end SchedulerImplementation
end CompleteReachability
