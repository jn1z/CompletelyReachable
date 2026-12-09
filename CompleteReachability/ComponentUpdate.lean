import CompleteReachability.ComponentOutgoingAction
import CompleteReachability.ClosureImplementationReturn

/-!
# Operational semantics of Algorithm 1

Stored edges and selected implications are occurrence lists. `Update` performs
the exact conditional K insertion, optional G scan, and either a concrete
`ReturnedClose` (with its actual edge order) or a concrete marked `Outgoing.Run`. Its constructors do not require
any post-update graph invariant.
-/

namespace CompleteReachability.ComponentMaintenance

open DraftV30

universe u v w z
variable {Q : Type u} {I : Type v} {Γ : Type w} {Label : Type z}

structure Data (Q : Type u) (I : Type v) (Label : Type z) where
  edges : List (Q × Q)
  selected : List (Q × Q)
  K : Graph I
  fold : ClosureImplementation.State Q Label

def graph (d : Data Q I Label) : Graph Q := fun x y => (x, y) ∈ d.edges

def selectedGraph (d : Data Q I Label) : Graph Q := fun x y => (x, y) ∈ d.selected

def reference [Group Γ] [MulAction Γ Q] (d : Data Q I Label) : Graph Q :=
  imageGraph (Γ := Γ) (selectedGraph d)

variable [DecidableEq Q] [DecidableEq I] [Fintype Q] [Fintype I]
variable [DecidableEq Label] [Fintype Label]

noncomputable def initialData (P : Label → Equiv.Perm Q) : Data Q I Label :=
  ⟨[], [], fun _ _ => False, ClosureImplementation.initial P⟩

noncomputable def nextK (orbit : Q → I) (d : Data Q I Label) (s t : Q) : Graph I :=
  updateQuotient d.K (orbit s) (orbit t)

omit [DecidableEq Q] [DecidableEq I] [Fintype Q] in
theorem internal_iff_components_eq (K : Graph I) (orbit : Q → I) (s t : Q) :
    Internal K orbit s t ↔ component K (orbit s) = component K (orbit t) := by
  constructor
  · intro h
    exact component_eq_of_mutual h.1 h.2
  · intro h
    exact mem_component.mp (h.symm ▸ mem_component_self K (orbit t))

omit [DecidableEq Q] [Fintype Q] [DecidableEq Label] [Fintype Label] in
theorem nextK_of_internal {orbit : Q → I} {d : Data Q I Label} {s t : Q}
    (h : Internal d.K orbit s t) : nextK orbit d s t = d.K := by
  classical
  simp only [nextK, updateQuotient, ite_eq_left
    ((internal_iff_components_eq d.K orbit s t).mp h)]

/-- A merger scan queues every stored occurrence whose endpoints are now in
one K component. The old representative is read at both endpoints. -/
noncomputable def scanPairs (orbit : Q → I) (d : Data Q I Label) (s t : Q) : List (Q × Q) := by
  classical
  exact if Internal d.K orbit s t then [] else
    (d.edges.filter (fun e => Internal (nextK orbit d s t) orbit e.1 e.2)).map
      (fun e => (d.fold.root e.1, d.fold.root e.2))

noncomputable def queuedPairs (orbit : Q → I) (d : Data Q I Label) (s t : Q) : List (Q × Q) :=
  scanPairs orbit d s t ++ [(d.fold.root s, d.fold.root t)]

noncomputable def installed (orbit : Q → I) (d : Data Q I Label) (s t : Q)
    (fold : ClosureImplementation.State Q Label) (pairs : List (Q × Q)) : Data Q I Label :=
  ⟨pairs ++ d.edges, (s, t) :: d.selected, nextK orbit d s t, fold⟩

inductive Update (P : Label → Equiv.Perm Q) (orbit : Q → I) :
    Data Q I Label → Q → Q → Data Q I Label → List (Q × Q) → ℕ → ℕ → Prop
  | internal {d : Data Q I Label} {s t : Q} {fold : ClosureImplementation.State Q Label}
      {pairs : List (Q × Q)}
      (inside : Internal (nextK orbit d s t) orbit s t)
      (close : ClosureImplementation.ReturnedClose (ClosureImplementation.enqueue d.fold (queuedPairs orbit d s t)) fold pairs) :
      Update P orbit d s t (installed orbit d s t fold pairs) pairs 0 0
  | outgoing {d : Data Q I Label} {s t : Q} {final : Outgoing.State Q Q}
      {visits pops : ℕ}
      (outside : ¬ Internal (nextK orbit d s t) orbit s t)
      (run : Outgoing.Run (rootOut d.fold.root P) (fun b => P b) ClosureImplementation.labels
        ⟨∅, [(d.fold.root s, t)], []⟩ final visits pops) :
      Update P orbit d s t (installed orbit d s t d.fold final.pairs) final.pairs visits pops

theorem Update.shape {P : Label → Equiv.Perm Q} {orbit : Q → I}
    {d d' : Data Q I Label} {s t : Q} {pairs : List (Q × Q)} {visits pops : ℕ}
    (h : Update P orbit d s t d' pairs visits pops) :
    d'.edges = pairs ++ d.edges ∧ d'.selected = (s, t) :: d.selected ∧
      d'.K = nextK orbit d s t := by
  cases h <;> exact ⟨rfl, rfl, rfl⟩

theorem Update.graph_iff {P : Label → Equiv.Perm Q} {orbit : Q → I}
    {d d' : Data Q I Label} {s t : Q} {pairs : List (Q × Q)} {visits pops : ℕ}
    (h : Update P orbit d s t d' pairs visits pops) (x y : Q) :
    graph d' x y ↔ graph d x y ∨ (x, y) ∈ pairs := by
  simp only [graph, h.shape.1, List.mem_append, or_comm]

theorem Update.extends {P : Label → Equiv.Perm Q} {orbit : Q → I}
    {d d' : Data Q I Label} {s t : Q} {pairs : List (Q × Q)} {visits pops : ℕ}
    (h : Update P orbit d s t d' pairs visits pops) : GraphExtends (graph d) (graph d') :=
  fun x y hxy => (h.graph_iff x y).mpr (Or.inl hxy)

theorem Update.reference [Group Γ] [MulAction Γ Q]
    {P : Label → Equiv.Perm Q} {orbit : Q → I}
    {d d' : Data Q I Label} {s t : Q} {pairs : List (Q × Q)} {visits pops : ℕ}
    (h : Update P orbit d s t d' pairs visits pops) :
    reference (Γ := Γ) d' = addImages (Γ := Γ) (reference (Γ := Γ) d) s t := by
  have hselected : selectedGraph d' = insertEdge (selectedGraph d) s t := by
    funext x y
    apply propext
    simp only [selectedGraph, h.shape.2.1, List.mem_cons, Prod.mk.injEq, insertEdge, or_comm]
  unfold ComponentMaintenance.reference
  rw [hselected, imageGraph_insert]

omit [DecidableEq Q] [Fintype Q] [DecidableEq Label] [Fintype Label] in
theorem queuedPairs_rooted {orbit : Q → I} {d : Data Q I Label} {s t : Q}
    (hi : ∀ x, d.fold.root (d.fold.root x) = d.fold.root x) :
    ∀ pair ∈ queuedPairs orbit d s t,
      d.fold.root pair.1 = pair.1 ∧ d.fold.root pair.2 = pair.2 := by
  classical
  intro pair hp
  rcases List.mem_append.mp hp with hp | hp
  · unfold scanPairs at hp
    split at hp
    · contradiction
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp
      exact ⟨hi _, hi _⟩
  · have heq : pair = (d.fold.root s, d.fold.root t) := by simpa using hp
    subst pair
    exact ⟨hi _, hi _⟩

theorem update_exists (P : Label → Equiv.Perm Q) (orbit : Q → I)
    (d : Data Q I Label) (hfold : ClosureImplementation.WellFormed P d.fold) (s t : Q) :
    ∃ d' pairs visits pops, Update P orbit d s t d' pairs visits pops := by
  classical
  by_cases hint : Internal (nextK orbit d s t) orbit s t
  · have henqueue := ClosureImplementation.enqueue_wellFormed hfold (queuedPairs orbit d s t) (queuedPairs_rooted hfold.idempotent)
    obtain ⟨fold, events, hclose⟩ := ClosureImplementation.searched_close_exists
      (ClosureImplementation.enqueue d.fold (queuedPairs orbit d s t)) henqueue
    exact ⟨_, events.reverse, 0, 0, .internal hint hclose.returned_head_list⟩
  · obtain ⟨final, visits, pops, hrun⟩ := Outgoing.exists_run
      (rootOut d.fold.root P) (fun b => P b) ClosureImplementation.labels ⟨∅, [(d.fold.root s, t)], []⟩
    exact ⟨_, final.pairs, visits, pops, .outgoing hint hrun⟩

variable [Group Γ] [MulAction Γ Q]

structure Invariant (P : Label → Equiv.Perm Q) (orbit : Q → I) (d : Data Q I Label) : Prop where
  fold_wellFormed : ClosureImplementation.WellFormed P d.fold
  quiescent : d.fold.machine.pending = []
  classes_graph : ClosureImplementation.classes d.fold = componentSetoid (graph d)
  classes_reference : ClosureImplementation.classes d.fold = componentSetoid (reference (Γ := Γ) d)
  edge_paths : ∀ x y, graph d x y → Path (reference (Γ := Γ) d) x y
  selected_paths : ∀ x y, selectedGraph d x y → Path (graph d) x y
  quotient_paths : ∀ i j, Path d.K i j ↔ Path (OrbitGraph (reference (Γ := Γ) d) orbit) i j
  quotient_linear : LinearReach d.K
  same_sinks : ∀ C, Sink (graph d) C ↔ Sink (reference (Γ := Γ) d) C

end CompleteReachability.ComponentMaintenance
