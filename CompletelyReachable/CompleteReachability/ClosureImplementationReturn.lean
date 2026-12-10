import CompleteReachability.ClosureImplementationSearchedRun

/-!
# The actual returned edge order

Close does not read the Pairs output while computing its partition and slots.
Its caller does read that list in order. `ReturnedClose` therefore keeps the
actual list as an index and records a proved relation to the closure trace's
canonical star enumeration. It never replaces the caller's list: Algorithm 1
installs it verbatim, and Algorithm 2 refreshes from it verbatim.
-/

namespace CompleteReachability.ClosureImplementation

universe u v
variable {Q : Type u} {Label : Type v} [DecidableEq Q] [DecidableEq Label]
variable [Fintype Q] [Fintype Label]

inductive ReturnedClose (s t : State Q Label) (pairs : List (Q × Q)) : Prop
  | ofRun {canonical : List (Q × Q)} (run : CloseRun s t canonical)
      (membership : ∀ pair, pair ∈ pairs ↔ pair ∈ canonical)
      (length : pairs.length = canonical.length) : ReturnedClose s t pairs

theorem ReturnedClose.direct {s t : State Q Label} {pairs : List (Q × Q)}
    (h : CloseRun s t pairs) : ReturnedClose s t pairs :=
  .ofRun h (fun _ => Iff.rfl) rfl

theorem ReturnedClose.witness {s t : State Q Label} {pairs : List (Q × Q)}
    (h : ReturnedClose s t pairs) :
    ∃ canonical, CloseRun s t canonical ∧
      (∀ pair, pair ∈ pairs ↔ pair ∈ canonical) ∧ pairs.length = canonical.length := by
  cases h with
  | ofRun run hm hl => exact ⟨_, run, hm, hl⟩

theorem ReturnedClose.reverse {s t : State Q Label} {pairs : List (Q × Q)}
    (h : ReturnedClose s t pairs) : ReturnedClose s t pairs.reverse := by
  obtain ⟨canonical, run, hm, hl⟩ := h.witness
  exact .ofRun run (fun pair => List.mem_reverse.trans (hm pair)) (by simpa using hl)

theorem SearchedRun.returned {s t : State Q Label} {events : List (Q × Q)}
    (h : SearchedRun s t events) : ReturnedClose s t events := by
  obtain ⟨canonical, run, hm, hl⟩ := h.abstract
  exact .ofRun run hm hl

/-- The concrete head-list representation after successive Push operations. -/
def headPushes (events : List (Q × Q)) : List (Q × Q) :=
  events.foldl (fun accumulated pair => pair :: accumulated) []

omit [DecidableEq Q] [DecidableEq Label] [Fintype Q] [Fintype Label] in
theorem headPushes_eq_reverse (events : List (Q × Q)) : headPushes events = events.reverse := by
  simp [headPushes]

/-- Two head-list Push operations per discovery store the reversal of the
emission-event sequence, including reversal of the order across batches. -/
theorem SearchedRun.returned_head_list {s t : State Q Label} {events : List (Q × Q)}
    (h : SearchedRun s t events) : ReturnedClose s t events.reverse := h.returned.reverse

theorem SearchedRun.returned_pushes {s t : State Q Label} {events : List (Q × Q)}
    (h : SearchedRun s t events) : ReturnedClose s t (headPushes events) := by
  rw [headPushes_eq_reverse]
  exact h.returned_head_list

theorem ReturnedClose.terminal {s t : State Q Label} {pairs : List (Q × Q)}
    (h : ReturnedClose s t pairs) : t.machine.pending = [] := by
  obtain ⟨_, run, _, _⟩ := h.witness
  exact run.terminal

theorem ReturnedClose.wellFormed {P : Label → Equiv.Perm Q} {s t : State Q Label}
    {pairs : List (Q × Q)} (h : ReturnedClose s t pairs) (hs : WellFormed P s) : WellFormed P t := by
  obtain ⟨_, run, _, _⟩ := h.witness
  exact run.wellFormed hs

theorem ReturnedClose.correct {P : Label → Equiv.Perm Q} {s t : State Q Label}
    {pairs : List (Q × Q)} (h : ReturnedClose s t pairs) (hs : WellFormed P s) :
    classes t = PermutationFold.closure P
      (fun x y => classes s x y ∨ (x, y) ∈ s.machine.pending) := by
  obtain ⟨_, run, _, _⟩ := h.witness
  exact run.correct hs

theorem ReturnedClose.emitted_exact {s t : State Q Label} {pairs : List (Q × Q)}
    (h : ReturnedClose s t pairs) (hi : ∀ q, s.root (s.root q) = s.root q) :
    pendingSetoid (classes s) pairs = classes t := by
  obtain ⟨canonical, run, hm, _⟩ := h.witness
  rw [← run.emitted_exact hi]
  exact pendingSetoid_congr _ hm

theorem ReturnedClose.emitted_symmetric {s t : State Q Label} {pairs : List (Q × Q)}
    (h : ReturnedClose s t pairs) {x y : Q} (hxy : (x, y) ∈ pairs) : (y, x) ∈ pairs := by
  obtain ⟨_, run, hm, _⟩ := h.witness
  exact (hm (y, x)).mpr (run.emitted_symmetric ((hm (x, y)).mp hxy))

theorem ReturnedClose.edge_length {s t : State Q Label} {pairs : List (Q × Q)}
    (h : ReturnedClose s t pairs) :
    pairs.length + 2 * (roots t.root).card = 2 * (roots s.root).card := by
  obtain ⟨_, run, _, hl⟩ := h.witness
  rw [hl]
  exact run.edge_length

theorem ReturnedClose.quotient_slots {P : Label → Equiv.Perm Q} {s t : State Q Label}
    {pairs : List (Q × Q)} (h : ReturnedClose s t pairs) (hs : WellFormed P s)
    (b : Label) (x : Q) : t.machine.out (b, t.root x) = some (t.root (P b x)) := by
  obtain ⟨_, run, _, _⟩ := h.witness
  exact run.quotient_slots hs b x

end CompleteReachability.ClosureImplementation
