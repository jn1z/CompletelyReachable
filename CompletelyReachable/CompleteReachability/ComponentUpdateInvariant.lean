import CompleteReachability.ComponentUpdate
import CompleteReachability.ComponentPreservation

namespace CompleteReachability.ComponentMaintenance

open DraftV30

universe u v w z
variable {Q : Type u} {I : Type v} {Γ : Type w} {Label : Type z}
variable [Group Γ] [MulAction Γ Q]
variable [DecidableEq Q] [DecidableEq I] [Fintype Q] [Fintype I]
variable [DecidableEq Label] [Fintype Label]

omit [DecidableEq Q] [DecidableEq I] [Fintype Q] [Fintype I] [DecidableEq Label] [Fintype Label] in
theorem Invariant.components {P : Label → Equiv.Perm Q} {orbit : Q → I}
    {d : Data Q I Label} (h : Invariant (Γ := Γ) P orbit d) :
    componentSetoid (graph d) = componentSetoid (reference (Γ := Γ) d) :=
  h.classes_graph.symm.trans h.classes_reference

omit [DecidableEq Q] [DecidableEq I] [Fintype Q] [Fintype I] [DecidableEq Label] [Fintype Label] in
theorem Invariant.stable {P : Label → Equiv.Perm Q} {orbit : Q → I}
    {d : Data Q I Label} (h : Invariant (Γ := Γ) P orbit d) :
    PermutationFold.Stable P (ClosureImplementation.classes d.fold) := by
  have himages : ClosureImplementation.ImageEq (ClosureImplementation.classes d.fold)
      (ClosureImplementation.Original P) (ClosureImplementation.Stored d.fold.machine) := by
    simpa only [ClosureImplementation.unresolved, h.quiescent,
      ClosureImplementation.pendingSetoid_nil] using h.fold_wellFormed.images
  exact ClosureImplementation.terminal_stable h.fold_wellFormed.reciprocal
    (fun _ _ => Iff.rfl) h.fold_wellFormed.rooted himages.1

omit [DecidableEq Q] [DecidableEq I] [Fintype Q] [Fintype I]
  [DecidableEq Label] [Fintype Label] in
/-- A reference path inside one orbit component already belongs to one
maintained state class. This applies both before a scan and after an update. -/
theorem Invariant.internal_path [Finite Q] {P : Label → Equiv.Perm Q} {orbit : Q → I}
    {d : Data Q I Label} (h : Invariant (Γ := Γ) P orbit d)
    (htrans : ∀ x y, orbit x = orbit y → ∃ g : Γ, g • x = y)
    (horbit : ∀ (g : Γ) x, orbit (g • x) = orbit x) {x y : Q}
    (hp : Path (reference (Γ := Γ) d) x y) (hint : Internal d.K orbit x y) :
    ClosureImplementation.classes d.fold x y := by
  rw [h.classes_reference]
  exact internal_path_component
    (fiberSymmetric_of_action htrans horbit (imageGraph_invariant (Γ := Γ) (selectedGraph d)))
    h.quotient_paths hp hint

omit [DecidableEq Q] [DecidableEq Label] [Fintype Label] in
theorem Invariant.state_sink_iff_orbit_sink {P : Label → Equiv.Perm Q} {orbit : Q → I}
    {d : Data Q I Label} (h : Invariant (Γ := Γ) P orbit d)
    (htrans : ∀ x y, orbit x = orbit y → ∃ g : Γ, g • x = y)
    (horbit : ∀ (g : Γ) x, orbit (g • x) = orbit x) (q : Q) :
    Sink (graph d) (component (graph d) q) ↔ Sink d.K (component d.K (orbit q)) := by
  have hsym := fiberSymmetric_of_action htrans horbit
    (imageGraph_invariant (Γ := Γ) (selectedGraph d))
  have hmem : q ∈ OrbitRegion (reference (Γ := Γ) d) orbit (orbit q) :=
    mem_orbitRegion.mpr (mem_component_self _ _)
  rw [h.same_sinks, component_eq_of_setoid_eq h.components]
  exact orbitRegion_sink_iff_of_same_paths hsym h.quotient_paths hmem

omit [DecidableEq Q] [Fintype Q] [DecidableEq I] [Fintype I] [DecidableEq Label] [Fintype Label] in
theorem initial_invariant (P : Label → Equiv.Perm Q) (orbit : Q → I) :
    Invariant (Γ := Γ) P orbit (initialData P : Data Q I Label) := by
  have hG : graph (initialData P : Data Q I Label) = fun _ _ => False := by
    funext x y
    simp [graph, initialData]
  have hH : reference (Γ := Γ) (initialData P : Data Q I Label) = fun _ _ => False := by
    funext x y
    simp [reference, imageGraph, selectedGraph, initialData]
  have hclass : ClosureImplementation.classes (initialData P : Data Q I Label).fold =
      componentSetoid (fun _ _ : Q => False) := by
    ext x y
    change x = y ↔ Path (fun _ _ : Q => False) x y ∧ Path (fun _ _ : Q => False) y x
    rw [path_empty_iff, path_empty_iff]
    exact ⟨fun h => ⟨h, h.symm⟩, And.left⟩
  refine ⟨ClosureImplementation.initial_wellFormed P, rfl, ?_, ?_, ?_, ?_, ?_, empty_linear, ?_⟩
  · rw [hG]
    exact hclass
  · rw [hH]
    exact hclass
  · intro x y hxy
    rw [hG] at hxy
    exact False.elim hxy
  · intro x y hxy
    simp only [selectedGraph, initialData, List.not_mem_nil] at hxy
  · intro i j
    have he : OrbitGraph (reference (Γ := Γ) (initialData P : Data Q I Label)) orbit =
        fun _ _ => False := by
      funext a b
      simp [hH, OrbitGraph]
    rw [he]
    exact Iff.rfl
  · intro C
    rw [hG, hH]

omit [DecidableEq Q] [Fintype Q] in
theorem roots_related_iff {R S : Setoid Q} {root : Q → Q}
    (hroot : ∀ x y, R x y ↔ root x = root y)
    (hi : ∀ x, root (root x) = root x) (hle : R ≤ S) (x y : Q) :
    S (root x) (root y) ↔ S x y := by
  have hx := hle (root_related hroot hi x)
  have hy := hle (root_related hroot hi y)
  exact ⟨fun h => S.trans (S.symm hx) (S.trans h hy),
    fun h => S.trans hx (S.trans h (S.symm hy))⟩

omit [DecidableEq Q] [Fintype Q] [DecidableEq Label] [Fintype Label] in
/-- Mapping queued endpoints to current roots, and omitting the redundant
scan when K already contains the pair internally, preserves the exact closure. -/
theorem queued_closure_eq [Finite Q] {P : Label → Equiv.Perm Q} {orbit : Q → I}
    {d : Data Q I Label} (h : Invariant (Γ := Γ) P orbit d)
    (htrans : ∀ x y, orbit x = orbit y → ∃ g : Γ, g • x = y)
    (horbit : ∀ (g : Γ) x, orbit (g • x) = orbit x) (s t : Q) :
    PermutationFold.closure P
      (fun x y => ClosureImplementation.classes d.fold x y ∨ (x, y) ∈ queuedPairs orbit d s t) =
    PermutationFold.closure P (closureSeeds (ClosureImplementation.classes d.fold)
      (graph d) (nextK orbit d s t) orbit s t) := by
  classical
  let rawPairs := (if Internal d.K orbit s t then [] else
    d.edges.filter (fun e => Internal (nextK orbit d s t) orbit e.1 e.2)) ++ [(s, t)]
  have hqueued : queuedPairs orbit d s t =
      rawPairs.map (fun pair => (d.fold.root pair.1, d.fold.root pair.2)) := by
    by_cases hold : Internal d.K orbit s t <;>
      simp [queuedPairs, scanPairs, rawPairs, hold]
  rw [← PermutationFold.closure_eqvGen P
    (fun x y => ClosureImplementation.classes d.fold x y ∨
      (x, y) ∈ queuedPairs orbit d s t)]
  change PermutationFold.closure P
    (ClosureImplementation.pendingSetoid (ClosureImplementation.classes d.fold)
      (queuedPairs orbit d s t)) = _
  rw [hqueued, ClosureImplementation.pendingSetoid_map _ _
    (fun x => (h.fold_wellFormed.idempotent x).symm),
    ClosureImplementation.pendingSetoid, PermutationFold.closure_eqvGen]
  by_cases hold : Internal d.K orbit s t
  · simp only [rawPairs, ite_eq_left hold, List.nil_append, List.mem_singleton, Prod.mk.injEq]
    apply (scan_redundant ?_).symm
    intro x y hedge hin
    exact h.internal_path htrans horbit (h.edge_paths x y hedge)
      (nextK_of_internal hold ▸ hin)
  · congr 1
    funext x y
    simp only [rawPairs, ite_eq_right hold, List.mem_append, List.mem_filter, List.mem_singleton,
      Prod.mk.injEq, decide_eq_true_eq, closureSeeds, graph]

end CompleteReachability.ComponentMaintenance
