import CompleteReachability.ClosureImplementationBody

namespace CompleteReachability.ClosureImplementation

universe u v
variable {Q : Type u} {Label : Type v} [DecidableEq Q] [DecidableEq Label]

structure State (Q : Type u) (Label : Type v) where
  root : Q → Q
  machine : Machine Q Label

def classes (s : State Q Label) : Setoid Q := rootSetoid s.root

def unresolved (s : State Q Label) : Setoid Q := pendingSetoid (classes s) s.machine.pending

/-- These are the data-representation invariants, independent of the desired
permutation closure.  Theorems below derive their preservation from the code. -/
structure WellFormed (P : Label → Equiv.Perm Q) (s : State Q Label) : Prop where
  idempotent : ∀ x, s.root (s.root x) = s.root x
  reciprocal : Reciprocal s.machine
  rooted : Rooted s.root s.machine
  images : ImageEq (unresolved s) (Original P) (Stored s.machine)
  pendingRoots : PendingRoots s.root s.machine.pending

omit [DecidableEq Q] in
theorem component_classes {root : Q → Q} {pending : List (Q × Q)}
    (c : Components root pending) :
    rootSetoid c.next = pendingSetoid (rootSetoid root) pending := by
  ext x y
  exact (c.kernel x y).symm

omit [DecidableEq Q] [DecidableEq Label] in
theorem imageEq_compatible {P : Label → Equiv.Perm Q} {C S : Setoid Q}
    (hstable : PermutationFold.Stable P S) (hle : C ≤ S) {m : Machine Q Label}
    (hi : ImageEq C (Original P) (Stored m)) : Compatible P S m := by
  intro e he
  obtain ⟨f, hf, hb, hx, hy⟩ := hi.2 e he
  change P f.label f.source = f.target at hf
  have hsource := (hstable e.label _ _).mp (hle hx)
  rw [← hb] at hf
  rw [hf] at hsource
  exact S.trans hsource (S.symm (hle hy))

variable [Fintype Label]

noncomputable def labels : List Label := (Finset.univ : Finset Label).toList

noncomputable def batch (s : State Q Label) (c : Components s.root s.machine.pending) :
    State Q Label :=
  ⟨c.next, labelPasses c.next c.vertices labels
    {s.machine with pending := []}⟩

theorem batch_classes (s : State Q Label) (c : Components s.root s.machine.pending) :
    classes (batch s c) = unresolved s := component_classes c

theorem batch_wellFormed {P : Label → Equiv.Perm Q} {s : State Q Label}
    (hs : WellFormed P s) (c : Components s.root s.machine.pending) :
    WellFormed P (batch s c) := by
  refine ⟨c.idempotent, labelPasses_reciprocal (m := {s.machine with pending := []}) hs.reciprocal _ _ _, ?_, ?_, ?_⟩
  · intro e he
    exact labelPasses_visitedRooted (m := {s.machine with pending := []}) hs.reciprocal hs.rooted c hs.pendingRoots
      labels (by simp [labels]) e he rfl
  · change ImageEq (pendingSetoid (rootSetoid c.next)
      (labelPasses c.next c.vertices labels
        {s.machine with pending := []}).pending) _ _
    rw [component_classes]
    apply labelPasses_images (m := {s.machine with pending := []}) hs.reciprocal (unresolved s) c.next c.related
      c.vertices labels (Original P)
    change ImageEq (pendingSetoid (unresolved s) []) (Original P) (Stored s.machine)
    rw [pendingSetoid_nil]
    exact hs.images
  · exact labelPasses_pendingRoots (m := {s.machine with pending := []}) hs.reciprocal hs.rooted c hs.pendingRoots
      (by simp [PendingRoots]) labels

theorem batch_sound {P : Label → Equiv.Perm Q} {s : State Q Label}
    (hs : WellFormed P s) (c : Components s.root s.machine.pending)
    {S : Setoid Q} (hst : PermutationFold.Stable P S) (hle : unresolved s ≤ S) :
    unresolved (batch s c) ≤ S := by
  have hc := imageEq_compatible hst hle hs.images
  have hpass := labelPasses_sound hst hs.reciprocal hc
    (m := {s.machine with pending := []}) (by simp [PendingSound])
    c.next (fun x => hle (c.related x)) c.vertices labels
  exact pendingSetoid_le (fun _ _ h => hle ((batch_classes s c) ▸ h)) hpass.2

theorem batch_unresolved_mono (s : State Q Label)
    (c : Components s.root s.machine.pending) : unresolved s ≤ unresolved (batch s c) := by
  rw [← batch_classes s c]
  exact le_pendingSetoid _ _

omit [DecidableEq Q] in
theorem pendingSetoid_append (R : Setoid Q) (xs ys : List (Q × Q)) :
    pendingSetoid R (xs ++ ys) = pendingSetoid (pendingSetoid R xs) ys := by
  apply eq_of_forall_ge_iff
  intro S
  simp only [pendingSetoid_le_iff, List.forall_mem_append, and_assoc]

variable [Fintype Q]

/-- An execution of Close: a nonempty batch invokes ordinary Components,
installs its stars, and runs the exact per-label detach/reinsert loop.  The
only stop test is the emptiness of the pending list. -/
inductive CloseRun : State Q Label → State Q Label → List (Q × Q) → Prop
  | done (s : State Q Label) (empty : s.machine.pending = []) : CloseRun s s []
  | step {s t : State Q Label} (c : Components s.root s.machine.pending)
      (nonempty : s.machine.pending ≠ []) {edges : List (Q × Q)}
      (tail : CloseRun (batch s c) t edges) : CloseRun s t (emitted c ++ edges)

theorem CloseRun.terminal {s t : State Q Label} {edges : List (Q × Q)}
    (h : CloseRun s t edges) : t.machine.pending = [] := by
  induction h with
  | done _ he => exact he
  | step _ _ _ ih => exact ih

theorem CloseRun.wellFormed {P : Label → Equiv.Perm Q} {s t : State Q Label}
    {edges : List (Q × Q)} (h : CloseRun s t edges) (hs : WellFormed P s) :
    WellFormed P t := by
  induction h with
  | done => exact hs
  | step c _ _ ih => exact ih (batch_wellFormed hs c)

theorem CloseRun.sound {P : Label → Equiv.Perm Q} {s t : State Q Label}
    {edges : List (Q × Q)} (h : CloseRun s t edges) (hs : WellFormed P s)
    {S : Setoid Q} (hst : PermutationFold.Stable P S) (hle : unresolved s ≤ S) :
    unresolved t ≤ S := by
  induction h with
  | done => exact hle
  | step c _ _ ih => exact ih (batch_wellFormed hs c) (batch_sound hs c hst hle)

theorem CloseRun.unresolved_mono {s t : State Q Label} {edges : List (Q × Q)}
    (h : CloseRun s t edges) : unresolved s ≤ unresolved t := by
  induction h with
  | done => exact le_rfl
  | @step s t c hn edges tail ih => exact le_trans (batch_unresolved_mono s c) ih

theorem CloseRun.emitted_exact {s t : State Q Label} {edges : List (Q × Q)}
    (h : CloseRun s t edges) (hi : ∀ x, s.root (s.root x) = s.root x) :
    pendingSetoid (classes s) edges = classes t := by
  induction h with
  | done => exact pendingSetoid_nil _
  | @step s t c hn edges tail ih =>
      rw [pendingSetoid_append]
      change pendingSetoid (pendingSetoid (rootSetoid s.root) (emitted c)) edges = classes t
      rw [CompleteReachability.ClosureImplementation.emitted_exact c hi, ← component_classes c]
      exact ih c.idempotent

theorem CloseRun.emitted_symmetric {s t : State Q Label} {edges : List (Q × Q)}
    (h : CloseRun s t edges) {x y : Q} (hxy : (x, y) ∈ edges) : (y, x) ∈ edges := by
  induction h with
  | done => contradiction
  | step c _ tail ih =>
      rcases List.mem_append.mp hxy with hxy | hxy
      · exact List.mem_append_left _ (CompleteReachability.ClosureImplementation.emitted_symmetric c hxy)
      · exact List.mem_append_right _ (ih hxy)

theorem CloseRun.edge_length {s t : State Q Label} {edges : List (Q × Q)}
    (h : CloseRun s t edges) :
    edges.length + 2 * (roots t.root).card = 2 * (roots s.root).card := by
  induction h with
  | done => simp
  | @step s t c hn edges tail ih =>
      have hparts := roots_partition c
      simp only [List.length_append, emitted_length]
      change edges.length + 2 * (roots t.root).card =
        2 * (roots (batch s c).root).card at ih
      change edges.length + 2 * (roots t.root).card =
        2 * (roots c.next).card at ih
      omega

/-- Exact specification obtained from the implementation invariants. -/
theorem CloseRun.correct {P : Label → Equiv.Perm Q} {s t : State Q Label}
    {edges : List (Q × Q)} (h : CloseRun s t edges) (hs : WellFormed P s) :
    classes t = PermutationFold.closure P
      (fun x y => classes s x y ∨ (x, y) ∈ s.machine.pending) := by
  let E := fun x y => classes s x y ∨ (x, y) ∈ s.machine.pending
  let S := PermutationFold.closure P E
  have hS : unresolved s ≤ S := by
    apply Setoid.eqvGen_le
    intro x y he
    exact PermutationFold.Generated.seed he
  have ht := h.wellFormed hs
  have hsound : classes t ≤ S := by
    have hh := h.sound hs (PermutationFold.closure_stable P E) hS
    simpa only [unresolved, h.terminal, pendingSetoid_nil] using hh
  have himages : ImageEq (classes t) (Original P) (Stored t.machine) := by
    simpa only [unresolved, h.terminal, pendingSetoid_nil] using ht.images
  apply terminal_exact_closure ht.reciprocal (fun _ _ => Iff.rfl) ht.rooted himages.1 hsound
  intro x y he
  have hp : unresolved s x y := Relation.EqvGen.rel _ _ he
  have hmono := h.unresolved_mono hp
  change pendingSetoid (classes t) t.machine.pending x y at hmono
  rw [h.terminal, pendingSetoid_nil] at hmono
  exact hmono

theorem CloseRun.quotient_slots {P : Label → Equiv.Perm Q} {s t : State Q Label}
    {edges : List (Q × Q)} (h : CloseRun s t edges) (hs : WellFormed P s)
    (b : Label) (x : Q) : t.machine.out (b, t.root x) = some (t.root (P b x)) := by
  have ht := h.wellFormed hs
  have himages : ImageEq (classes t) (Original P) (Stored t.machine) := by
    simpa only [unresolved, h.terminal, pendingSetoid_nil] using ht.images
  exact CompleteReachability.ClosureImplementation.quotient_slots (fun _ _ => Iff.rfl) ht.rooted himages.1 b x


end CompleteReachability.ClosureImplementation
