import CompleteReachability.SchedulerImplementationTrace
import CompleteReachability.PermutationAction
import CompleteReachability.ComponentClasses

/-!
# Common proofs for the concrete recognizer

The scheduler snapshots here consist of persistent rows and actual finite
instruction traces. Component maintenance supplies the sparse edge batches.
-/

namespace CompleteReachability
namespace RecognitionImplementation

open SchedulerImplementation

noncomputable section

universe u v
variable {Q : Type u} {Alphabet : Type v}
variable [Fintype Q] [DecidableEq Q] [Fintype Alphabet] [DecidableEq Alphabet]

def singulars (A : Automaton Q Alphabet) : Finset Alphabet := by
  classical
  exact Finset.univ.filter (fun a => (excluded A a).Nonempty)

omit [DecidableEq Alphabet] in
@[simp] theorem mem_singulars (A : Automaton Q Alphabet) (a : Alphabet) :
    a ∈ singulars A ↔ (excluded A a).Nonempty := by
  classical
  simp [singulars]

omit [DecidableEq Alphabet] in
@[simp] theorem mem_singularList (A : Automaton Q Alphabet) (a : Alphabet) :
    a ∈ (singulars A).toList ↔ (excluded A a).Nonempty := by simp

def Settled (A : Automaton Q Alphabet) (pick dup : Alphabet → Q)
    (G : Adjacency Q) (rows : Alphabet → Row Q) : Prop :=
  ∀ a ∈ singulars A,
    Good (A.step a) (excluded A a) G (pick a) (dup a) (rows a) [] ∧
    pruneRow (rows a) = rows a

def Pass (A : Automaton Q Alphabet) (pick : Alphabet → Q) (G : Adjacency Q)
    (pairs : List (Q × Q)) (before raw : Alphabet → Row Q) (work : Alphabet → ℕ) : Prop :=
  ∀ a ∈ singulars A, WorkExecution (A.step a) (excluded A a) G (before a)
    (refreshTasks (pick a) pairs) (raw a) [] (work a)

omit [DecidableEq Alphabet] in
theorem pass_exists (A : Automaton Q Alphabet) (pick : Alphabet → Q)
    (G : Adjacency Q) (pairs : List (Q × Q)) (before : Alphabet → Row Q) :
    ∃ raw work, Pass A pick G pairs before raw work := by
  have hall : ∀ a, ∃ r cost, WorkExecution (A.step a) (excluded A a) G (before a)
      (refreshTasks (pick a) pairs) r [] cost := by
    intro a
    obtain ⟨r, hr⟩ := exists_completion (A.step a) (excluded A a) G (before a)
      (refreshTasks (pick a) pairs)
    obtain ⟨cost, hc⟩ := hr.with_work
    exact ⟨r, cost, hc⟩
  choose raw work hr using hall
  exact ⟨raw, work, fun a _ => hr a⟩

omit [DecidableEq Alphabet] in
theorem initial_settled {A : Automaton Q Alphabet} {pick dup : Alphabet → Q}
    {raw : Alphabet → Row Q} {work : Alphabet → ℕ}
    (h : Pass A pick (fun _ => []) []
      (fun a => initialRow (excluded A a) (dup a)) raw work) :
    Settled A pick dup (fun _ => []) (fun a => pruneRow (raw a)) := by
  intro a ha
  have hr := (h a ha).forget
  have hg := (initial_good (A.step a) (excluded A a) (pick a) (dup a)).execution
    (by simpa [refreshTasks] using hr)
  exact ⟨hg.prune, pruneRow_idem _⟩

omit [DecidableEq Alphabet] in
theorem Settled.refresh {A : Automaton Q Alphabet} {pick dup : Alphabet → Q}
    {G H : Adjacency Q} {pairs : List (Q × Q)} {before raw : Alphabet → Row Q}
    {work : Alphabet → ℕ} (h : Settled A pick dup G before)
    (hb : Batch G H pairs) (hr : Pass A pick H pairs before raw work) :
    Settled A pick dup H (fun a => pruneRow (raw a)) := by
  intro a ha
  have hg := (refresh_good (h a ha).1 pairs hb.mem).execution (hr a ha).forget
  exact ⟨hg.prune, pruneRow_idem _⟩

def choice (A : Automaton Q Alphabet) (rows : Alphabet → Row Q)
    (flags : Alphabet → Bool) : Option (Alphabet × Q) :=
  snapshotChoice (singulars A).toList rows flags

omit [DecidableEq Alphabet] in
theorem Settled.choice_sound {A : Automaton Q Alphabet} {pick dup : Alphabet → Q}
    {G : Adjacency Q} {rows : Alphabet → Row Q} {flags : Alphabet → Bool}
    {a : Alphabet} {t : Q} (h : Settled A pick dup G rows)
    (hflags : ∀ a ∈ singulars A,
      flags a = true ↔ Sink (graph G) (component (graph G) (pick a)))
    (hc : choice A rows flags = some (a,t)) :
    ∃ s, DraftV30.Candidate A pick dup (graph G) s t a ∧
      DraftV30.Eligible A pick (graph G) s t a := by
  exact snapshotChoice_sound (mem_singularList A)
    (fun a ha => (h a (Finset.mem_toList.mp ha)).1)
    (fun a ha => hflags a (Finset.mem_toList.mp ha)) hc

omit [DecidableEq Alphabet] in
theorem Settled.choice_none_iff {A : Automaton Q Alphabet} {pick dup : Alphabet → Q}
    {G : Adjacency Q} {rows : Alphabet → Row Q} {flags : Alphabet → Bool}
    (h : Settled A pick dup G rows)
    (hflags : ∀ a ∈ singulars A,
      flags a = true ↔ Sink (graph G) (component (graph G) (pick a))) :
    choice A rows flags = none ↔ DraftV30.Terminal A pick dup (graph G) := by
  exact snapshotChoice_none_iff (mem_singularList A)
    (fun a ha => (h a (Finset.mem_toList.mp ha)).1)
    (fun a ha => hflags a (Finset.mem_toList.mp ha))

omit [Fintype Alphabet] [DecidableEq Alphabet] in
theorem imageGraph_sound {A : Automaton Q Alphabet} {E : Graph Q}
    (hE : GraphSound A E) :
    GraphSound A (ComponentMaintenance.imageGraph (Γ := PermutationAction.ActionGroup A) E) := by
  rintro x y ⟨g,s,t,hst,rfl,rfl⟩
  exact PermutationAction.safe_action_image g (hE hst)

omit [Fintype Alphabet] [DecidableEq Alphabet] in
theorem imageGraph_letter_invariant (A : Automaton Q Alphabet) (E : Graph Q)
    (a : Alphabet) (ha : excluded A a = ∅) (x y : Q)
    (hxy : ComponentMaintenance.imageGraph (Γ := PermutationAction.ActionGroup A) E x y) :
    ComponentMaintenance.imageGraph (Γ := PermutationAction.ActionGroup A) E
      (A.step a x) (A.step a y) := by
  exact (ComponentMaintenance.imageGraph_invariant E
    (PermutationAction.generator A ⟨a,ha⟩) x y).mp hxy

/-- Sparse updates may represent the selected implication by a path. The
same component/sink potential strictly decreases in this more general case. -/
theorem graphPotential_strict_path {G H : Graph Q} (hGH : GraphExtends G H)
    {s t : Q} (hsink : Sink G (component G s)) (hout : t ∉ component G s)
    (hnew : Path H s t) : graphPotential H < graphPotential G := by
  exact CompleteReachability.graphPotential_strict_of_path hGH hsink hout hnew

end
end RecognitionImplementation
end CompleteReachability
