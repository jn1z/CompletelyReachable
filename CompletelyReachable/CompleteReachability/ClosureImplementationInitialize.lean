import CompleteReachability.ClosureImplementationComplete

namespace CompleteReachability.ClosureImplementation

universe u v
variable {Q : Type u} {Label : Type v} [DecidableEq Q] [DecidableEq Label]

def initial (P : Label → Equiv.Perm Q) : State Q Label :=
  ⟨id, ⟨fun key => some (P key.1 key.2),
    fun key => some ((P key.1).symm key.2), []⟩⟩

omit [DecidableEq Label] in
omit [DecidableEq Q] in
theorem initial_wellFormed (P : Label → Equiv.Perm Q) : WellFormed P (initial P) := by
  constructor
  · exact fun _ => rfl
  · intro b x y
    change some (P b x) = some y ↔ some ((P b).symm y) = some x
    simp only [Option.some.injEq]
    exact ⟨fun h => by rw [← h]; simp, fun h => by rw [← h]; simp⟩
  · exact fun _ _ => ⟨rfl, rfl⟩
  · change ImageEq (pendingSetoid (rootSetoid id) []) (Original P)
      (fun e => some (P e.label e.source) = some e.target)
    rw [pendingSetoid_nil]
    constructor
    · intro e he
      exact ⟨e, congrArg some he, rfl, rfl, rfl⟩
    · intro e he
      exact ⟨e, Option.some.inj he, rfl, rfl, rfl⟩
  · simp [initial, PendingRoots]

def enqueuePairs : List (Q × Q) → List (Q × Q) → List (Q × Q)
  | pending, [] => pending
  | pending, (x, y) :: rest => enqueuePairs (addPair pending x y) rest

def enqueue (s : State Q Label) (pairs : List (Q × Q)) : State Q Label :=
  {s with machine := {s.machine with pending := enqueuePairs s.machine.pending pairs}}

omit [DecidableEq Label] in
@[simp] theorem enqueue_root (s : State Q Label) (pairs : List (Q × Q)) :
    (enqueue s pairs).root = s.root := rfl

omit [DecidableEq Label] in
@[simp] theorem enqueue_classes (s : State Q Label) (pairs : List (Q × Q)) :
    classes (enqueue s pairs) = classes s := rfl

theorem enqueuePairs_eq_foldl (pending pairs : List (Q × Q)) :
    enqueuePairs pending pairs = pairs.foldl (fun es pair => addPair es pair.1 pair.2) pending := by
  induction pairs generalizing pending with
  | nil => rfl
  | cons pair rest ih => exact ih _

theorem addPair_mem {pending : List (Q × Q)} {pair : Q × Q} {x y : Q} :
    pair ∈ addPair pending x y ↔ pair ∈ pending ∨ (pair = (x, y) ∧ x ≠ y) := by
  by_cases heq : x = y
  · simp [addPair, heq]
  · simp [addPair, heq, or_comm]

/-- Literal head pushes retain every nonreflexive occurrence in reverse order. -/
theorem enqueuePairs_eq_reverse_filter (pending pairs : List (Q × Q)) :
    enqueuePairs pending pairs =
      (pairs.filter (fun pair => pair.1 ≠ pair.2)).reverse ++ pending := by
  induction pairs generalizing pending with
  | nil => rfl
  | cons pair rest ih =>
      rcases pair with ⟨x, y⟩
      by_cases hxy : x = y <;>
        simp [enqueuePairs, addPair, ih, hxy, List.append_assoc]

theorem enqueuePairs_mem (pending pairs : List (Q × Q)) (pair : Q × Q) :
    pair ∈ enqueuePairs pending pairs ↔
      pair ∈ pending ∨ (pair ∈ pairs ∧ pair.1 ≠ pair.2) := by
  rw [enqueuePairs_eq_reverse_filter]
  simp only [List.mem_append, List.mem_reverse, List.mem_filter, decide_eq_true_eq]
  exact or_comm

omit [DecidableEq Label] in
theorem enqueue_unresolved (s : State Q Label) (pairs : List (Q × Q)) :
    unresolved (enqueue s pairs) = pendingSetoid (classes s) (s.machine.pending ++ pairs) := by
  apply le_antisymm
  · refine pendingSetoid_le (le_pendingSetoid _ _) ?_
    intro pair hp
    have hh := (enqueuePairs_mem s.machine.pending pairs pair).mp hp
    exact pair_pendingSetoid _ (List.mem_append.mpr (hh.imp_right And.left))
  · refine pendingSetoid_le (le_pendingSetoid _ _) ?_
    rintro ⟨x, y⟩ hp
    rcases List.mem_append.mp hp with hp | hp
    · exact pair_pendingSetoid _ ((enqueuePairs_mem _ _ _).mpr (Or.inl hp))
    · by_cases hxy : x = y
      · subst y
        exact (unresolved (enqueue s pairs)).refl x
      · exact pair_pendingSetoid _ ((enqueuePairs_mem _ _ _).mpr (Or.inr ⟨hp, hxy⟩))

omit [DecidableEq Label] in
theorem enqueue_wellFormed {P : Label → Equiv.Perm Q} {s : State Q Label}
    (hs : WellFormed P s) (pairs : List (Q × Q))
    (hroots : ∀ pair ∈ pairs, s.root pair.1 = pair.1 ∧ s.root pair.2 = pair.2) :
    WellFormed P (enqueue s pairs) := by
  refine ⟨hs.idempotent, hs.reciprocal, hs.rooted, ?_, ?_⟩
  · have hmono : unresolved s ≤ unresolved (enqueue s pairs) := by
      rw [enqueue_unresolved]
      exact pendingSetoid_mono le_rfl (fun _ h => List.mem_append_left _ h)
    exact hs.images.mono hmono
  · intro pair hp
    rcases (enqueuePairs_mem _ _ _).mp hp with hp | ⟨hp, hne⟩
    · exact hs.pendingRoots pair hp
    · exact ⟨(hroots pair hp).1, (hroots pair hp).2, hne⟩

omit [DecidableEq Label] in
theorem enqueue_exact_closure (P : Label → Equiv.Perm Q) (s : State Q Label)
    (pairs : List (Q × Q)) :
    PermutationFold.closure P
      (fun x y => classes (enqueue s pairs) x y ∨ (x, y) ∈ (enqueue s pairs).machine.pending) =
    PermutationFold.closure P
      (fun x y => classes s x y ∨ (x, y) ∈ s.machine.pending ∨ (x, y) ∈ pairs) := by
  rw [← PermutationFold.closure_eqvGen P
    (fun x y => classes (enqueue s pairs) x y ∨
      (x, y) ∈ (enqueue s pairs).machine.pending)]
  change PermutationFold.closure P (unresolved (enqueue s pairs)) = _
  rw [enqueue_unresolved, pendingSetoid, PermutationFold.closure_eqvGen]
  simp only [List.mem_append]

end CompleteReachability.ClosureImplementation
