import CompleteReachability.ComponentUpdateLedger

/-!
# Stored K-edge occurrences and the standard SCC interface

K's mathematical relation is realized by a list which receives exactly one
pair for each conditional insertion in Algorithm 1. Its length therefore is
the insertion counter, including any repeated occurrences. The SCC scan volume
below is derived from that actual list and the finite vertex list.

`ComponentsContract` is explicitly the standard linear-time SCC primitive
boundary. The declarations in this file do not assert or axiomatize that a
particular Tarjan implementation satisfies that contract.
-/

namespace CompleteReachability.ComponentMaintenance.KStorage

open DraftV30

universe u v z
variable {Q : Type u} {I : Type v} {Label : Type z}

def storedGraph (edges : List (I × I)) : Graph I := fun i j => (i, j) ∈ edges

def Represents (d : Data Q I Label) (edges : List (I × I)) : Prop := d.K = storedGraph edges

variable [DecidableEq I] [Fintype I]

/-- The actual conditional adjacency-list append. -/
noncomputable def appendEdge (orbit : Q → I) (d : Data Q I Label) (s t : Q)
    (edges : List (I × I)) : List (I × I) := by
  classical
  exact if Internal d.K orbit s t then edges else (orbit s, orbit t) :: edges

omit [DecidableEq I] [Fintype I] in
theorem appendEdge_length (orbit : Q → I) (d : Data Q I Label) (s t : Q)
    (edges : List (I × I)) :
    (appendEdge orbit d s t edges).length = edges.length + Kinsertions orbit d s t := by
  classical
  by_cases h : Internal d.K orbit s t <;> simp [appendEdge, Kinsertions, h]

variable [DecidableEq Q] [Fintype Q] [DecidableEq Label] [Fintype Label]

omit [DecidableEq I] [Fintype I] [DecidableEq Q] [Fintype Q] [DecidableEq Label] [Fintype Label] in
theorem initial_represents (P : Label → Equiv.Perm Q) :
    Represents (initialData P : Data Q I Label) [] := by
  funext i j
  simp [initialData, storedGraph]

theorem update_represents {P : Label → Equiv.Perm Q} {orbit : Q → I}
    {d d' : Data Q I Label} {s t : Q} {pairs : List (Q × Q)} {visits pops : ℕ}
    (step : Update P orbit d s t d' pairs visits pops) {edges : List (I × I)}
    (h : Represents d edges) : Represents d' (appendEdge orbit d s t edges) := by
  classical
  change d'.K = _
  change d.K = storedGraph edges at h
  rw [step.shape.2.2]
  by_cases hint : Internal d.K orbit s t
  · rw [nextK_of_internal hint]
    simpa only [appendEdge, ite_eq_left hint] using h
  · have hne : component d.K (orbit s) ≠ component d.K (orbit t) :=
      fun heq => hint ((internal_iff_components_eq _ _ _ _).mpr heq)
    simp only [nextK, updateQuotient, ite_eq_right hne, appendEdge, ite_eq_right hint]
    change insertEdge d.K (orbit s) (orbit t) = storedGraph ((orbit s, orbit t) :: edges)
    rw [h]
    funext i j
    apply propext
    simp only [insertEdge, storedGraph, List.mem_cons, Prod.mk.injEq, or_comm]

/-- A concrete edge-list history following the actual component updates. -/
inductive Run (P : Label → Equiv.Perm Q) (orbit : Q → I) :
    Data Q I Label → List (I × I) → ℕ → Prop
  | initial : Run P orbit (initialData P) [] 0
  | update {d d' : Data Q I Label} {edges : List (I × I)} {count : ℕ}
      {s t : Q} {pairs : List (Q × Q)} {visits pops : ℕ}
      (previous : Run P orbit d edges count)
      (step : Update P orbit d s t d' pairs visits pops) :
      Run P orbit d' (appendEdge orbit d s t edges) (count + Kinsertions orbit d s t)

theorem Run.represents {P : Label → Equiv.Perm Q} {orbit : Q → I}
    {d : Data Q I Label} {edges : List (I × I)} {count : ℕ}
    (h : Run P orbit d edges count) : Represents d edges := by
  induction h with
  | initial => exact initial_represents P
  | update _ step ih => exact update_represents step ih

theorem Run.length_eq {P : Label → Equiv.Perm Q} {orbit : Q → I}
    {d : Data Q I Label} {edges : List (I × I)} {count : ℕ}
    (h : Run P orbit d edges count) : edges.length = count := by
  induction h with
  | initial => rfl
  | update _ _ ih => rw [appendEdge_length, ih]

omit [DecidableEq Q] [Fintype Q] [DecidableEq Label] [Fintype Label] in
/-- One item per original orbit vertex and per stored K-edge occurrence. -/
noncomputable def scanItems (edges : List (I × I)) : List (I ⊕ (I × I)) :=
  (Finset.univ.toList.map Sum.inl) ++ edges.map Sum.inr

omit [DecidableEq I] [DecidableEq Q] [Fintype Q] [DecidableEq Label] [Fintype Label] in
theorem scanItems_length (edges : List (I × I)) :
    (scanItems edges).length = Fintype.card I + edges.length := by
  simp [scanItems]

/-- Recomputations occur exactly after an inserted K edge. -/
noncomputable def scanVolume (orbit : Q → I) (d : Data Q I Label) (s t : Q)
    (edges : List (I × I)) : ℕ := by
  classical
  exact if Internal d.K orbit s t then 0 else
    (scanItems (appendEdge orbit d s t edges)).length

omit [DecidableEq I] [DecidableEq Q] [Fintype Q] [DecidableEq Label] [Fintype Label] in
theorem scanVolume_eq (orbit : Q → I) (d : Data Q I Label) (s t : Q)
    (edges : List (I × I)) :
    scanVolume orbit d s t edges = Kinsertions orbit d s t *
      (Fintype.card I + edges.length + Kinsertions orbit d s t) := by
  classical
  by_cases hint : Internal d.K orbit s t
  · simp [scanVolume, Kinsertions, hint]
  · simp [scanVolume, Kinsertions, appendEdge, hint, scanItems_length, Nat.add_assoc]

/-- The charge used by the global maintenance ledger is exactly the input
enumeration volume of the represented K lists. -/
theorem Run.scanVolume {P : Label → Equiv.Perm Q} {orbit : Q → I}
    {d : Data Q I Label} {edges : List (I × I)} {count : ℕ}
    (h : Run P orbit d edges count) (s t : Q) :
    scanVolume orbit d s t edges = Kinsertions orbit d s t *
      (Fintype.card I + count + Kinsertions orbit d s t) := by
  rw [scanVolume_eq, h.length_eq]

omit [DecidableEq Q] [Fintype Q] [DecidableEq Label] [Fintype Label] in
/-- Contract for a supplied standard SCC routine. `constant` bounds its
primitive work per enumerated vertex/edge item; this is an explicit boundary,
not a theorem about the machine code of Tarjan's algorithm. -/
structure ComponentsContract (constant : ℕ) (edges : List (I × I))
    (owner : I → I) (sink : I → Bool) (work : ℕ) : Prop where
  component_eq : ∀ i j, owner i = owner j ↔ componentSetoid (storedGraph edges) i j
  sink_eq : ∀ i, sink i = true ↔ Sink (storedGraph edges) (component (storedGraph edges) i)
  work_le : work ≤ constant * (scanItems edges).length

theorem scan_cost_from_contract {P : Label → Equiv.Perm Q} {orbit : Q → I}
    {d : Data Q I Label} {edges : List (I × I)} {count : ℕ}
    (h : Run P orbit d edges count) {s t : Q}
    (hint : ¬ Internal d.K orbit s t) {constant work : ℕ}
    {owner : I → I} {sink : I → Bool}
    (routine : ComponentsContract constant (appendEdge orbit d s t edges) owner sink work) :
    work ≤ constant * (Fintype.card I + count + 1) := by
  have hlen : (appendEdge orbit d s t edges).length = count + 1 := by
    classical
    simp only [appendEdge_length, Kinsertions, ite_eq_right hint, h.length_eq]
  simpa only [scanItems_length, hlen, Nat.add_assoc] using routine.work_le

end CompleteReachability.ComponentMaintenance.KStorage
