import CompleteReachability.ComponentUpdateInvariant

namespace CompleteReachability.ComponentMaintenance

open DraftV30

universe u v w z
variable {Q : Type u} {I : Type v} {Γ : Type w} {Label : Type z}
variable [Group Γ] [MulAction Γ Q]
variable [DecidableEq Q] [DecidableEq I] [Fintype Q] [Fintype I]
variable [DecidableEq Label] [Fintype Label]

private theorem assemble_update {P : Label → Equiv.Perm Q} {orbit : Q → I}
    {d d' : Data Q I Label} {s t : Q} {pairs : List (Q × Q)} {visits pops : ℕ}
    (step : Update P orbit d s t d' pairs visits pops)
    (old : Invariant (Γ := Γ) P orbit d)
    (htrans : ∀ x y, orbit x = orbit y → ∃ g : Γ, g • x = y)
    (horbit : ∀ (g : Γ) x, orbit (g • x) = orbit x)
    (hsource : Sink (graph d) (component (graph d) s))
    (hfold : ClosureImplementation.WellFormed P d'.fold)
    (hquiet : d'.fold.machine.pending = [])
    (hclassG : ClosureImplementation.classes d'.fold = componentSetoid (graph d'))
    (hclassH : ClosureImplementation.classes d'.fold = componentSetoid (reference (Γ := Γ) d'))
    (hpaths : ∀ x y, graph d' x y → Path (reference (Γ := Γ) d') x y)
    (hsinks : ∀ C, Sink (graph d') C ↔ Sink (reference (Γ := Γ) d') C)
    (hcurrent : Path (graph d') s t) : Invariant (Γ := Γ) P orbit d' := by
  refine ⟨hfold, hquiet, hclassG, hclassH, hpaths, ?_, ?_, ?_, hsinks⟩
  · intro x y hxy
    change (x, y) ∈ d'.selected at hxy
    rw [step.shape.2.1] at hxy
    rcases List.mem_cons.mp hxy with hxy | hxy
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
      exact hcurrent
    · exact path_of_graphExtends step.extends (old.selected_paths x y hxy)
  · rw [step.shape.2.2, step.reference]
    exact quotient_paths_after_update horbit old.quotient_paths s t
  · rw [step.shape.2.2]
    exact updateQuotient_linear old.quotient_linear
      ((old.state_sink_iff_orbit_sink htrans horbit s).mp hsource)

theorem internal_update_preserves {P : Label → Equiv.Perm Q} (gen : Label → Γ)
    (hgen : Subgroup.closure (Set.range gen) = ⊤) (hP : ∀ b x, gen b • x = P b x)
    {orbit : Q → I} {d : Data Q I Label} {s t : Q}
    (old : Invariant (Γ := Γ) P orbit d)
    (htrans : ∀ x y, orbit x = orbit y → ∃ g : Γ, g • x = y)
    (horbit : ∀ (g : Γ) x, orbit (g • x) = orbit x)
    (hsource : Sink (graph d) (component (graph d) s))
    {fold : ClosureImplementation.State Q Label} {pairs : List (Q × Q)}
    (inside : Internal (nextK orbit d s t) orbit s t)
    (close : ClosureImplementation.ReturnedClose
      (ClosureImplementation.enqueue d.fold (queuedPairs orbit d s t)) fold pairs) :
    Invariant (Γ := Γ) P orbit (installed orbit d s t fold pairs) := by
  let d' := installed orbit d s t fold pairs
  let H := addImages (Γ := Γ) (reference (Γ := Γ) d) s t
  have step : Update P orbit d s t d' pairs 0 0 := .internal inside close
  have henqueue := ClosureImplementation.enqueue_wellFormed old.fold_wellFormed
    (queuedPairs orbit d s t) (queuedPairs_rooted old.fold_wellFormed.idempotent)
  have hK : ∀ i j, Path (nextK orbit d s t) i j ↔ Path (OrbitGraph H orbit) i j :=
    quotient_paths_after_update horbit old.quotient_paths s t
  have hH : ∀ (g : Γ) x y, H x y ↔ H (g • x) (g • y) :=
    addImages_invariant (imageGraph_invariant (Γ := Γ) (selectedGraph d))
  have hsym : FiberSymmetric H orbit := fiberSymmetric_of_action htrans horbit hH
  have hclass : ClosureImplementation.classes fold = componentSetoid H := by
    have hc := close.correct henqueue
    rw [ClosureImplementation.enqueue_exact_closure, old.quiescent] at hc
    simp only [List.not_mem_nil, false_or] at hc
    rw [queued_closure_eq old htrans horbit s t] at hc
    rw [internal_closure_exact gen hgen hP htrans horbit hK old.classes_reference
      old.edge_paths old.selected_paths inside] at hc
    exact hc
  have hemitted : ClosureImplementation.pendingSetoid (ClosureImplementation.classes d.fold) pairs =
      ClosureImplementation.classes fold := close.emitted_exact old.fold_wellFormed.idempotent
  have hpairs : ∀ x y, (x, y) ∈ pairs → componentSetoid H x y := by
    intro x y hxy
    have hrel := ClosureImplementation.pair_pendingSetoid (ClosureImplementation.classes d.fold) hxy
    rw [hemitted, hclass] at hrel
    exact hrel
  have hpaths : ∀ x y, graph d' x y → Path H x y := by
    intro x y hxy
    rcases (step.graph_iff x y).mp hxy with hxy | hxy
    · exact path_of_graphExtends (addImages_extends _ s t) (old.edge_paths x y hxy)
    · exact (hpairs x y hxy).1
  have hgraph : graph d' = fun x y => graph d x y ∨ (x, y) ∈ pairs := by
    funext x y
    exact propext (step.graph_iff x y)
  have hcomp : componentSetoid (graph d') = componentSetoid H := by
    apply le_antisymm
    · exact componentSetoid_le_of_edge_paths hpaths
    · intro x y hxy
      rw [← hclass, ← hemitted, old.classes_graph] at hxy
      rw [hgraph]
      exact emitted_components (fun _ _ hp => close.emitted_symmetric hp) hxy
  have hcurrentH : componentSetoid H s t :=
    internal_path_component hsym hK (path_of_edge (addImages_selected _ s t)) inside
  have hcurrentG : Path (graph d') s t := ((le_of_eq hcomp.symm) hcurrentH).1
  have hsK : Sink d.K (component d.K (orbit s)) :=
    (old.state_sink_iff_orbit_sink htrans horbit s).mp hsource
  have hsinks : ∀ C, Sink (graph d') C ↔ Sink H C := by
    apply same_sinks_of_witnesses hcomp hpaths
    intro q hn
    have hunchanged : component H q = component (reference (Γ := Γ) d) q :=
      reference_nonsink_unchanged htrans horbit
        (imageGraph_invariant (Γ := Γ) (selectedGraph d)) old.quotient_paths
        old.quotient_linear hsK hn
    have holdn : ¬ Sink (reference (Γ := Γ) d) (component (reference (Γ := Γ) d) q) := by
      apply old_nonsink_of_internal_new_edges _ hunchanged hn
      intro x y hxy hnot
      rcases hxy with hxy | ⟨g, rfl, rfl⟩
      · exact False.elim (hnot hxy)
      · exact (componentSetoid_invariant hH g s t).mp hcurrentH
    have hGcomp := component_eq_of_setoid_eq old.components q
    have hGn : ¬ Sink (graph d) (component (graph d) q) := by
      intro hq
      apply holdn
      simpa only [hGcomp] using (old.same_sinks _).mp hq
    obtain ⟨x, y, hx, hxy, hy⟩ := nonsink_has_edge hGn
    have heq : component (graph d) q = component H q := hGcomp.trans hunchanged.symm
    exact ⟨x, y, heq ▸ hx, step.extends x y hxy, heq ▸ hy⟩
  apply assemble_update step old htrans horbit hsource (close.wellFormed henqueue) close.terminal
  · exact hclass.trans hcomp.symm
  · rw [step.reference]
    exact hclass
  · rw [step.reference]
    exact hpaths
  · rw [step.reference]
    exact hsinks
  · exact hcurrentG

theorem outgoing_update_preserves {P : Label → Equiv.Perm Q} (gen : Label → Γ)
    (hgen : Subgroup.closure (Set.range gen) = ⊤) (hP : ∀ b x, gen b • x = P b x)
    {orbit : Q → I} {d : Data Q I Label} {s t : Q}
    (old : Invariant (Γ := Γ) P orbit d)
    (htrans : ∀ x y, orbit x = orbit y → ∃ g : Γ, g • x = y)
    (horbit : ∀ (g : Γ) x, orbit (g • x) = orbit x)
    (hsource : Sink (graph d) (component (graph d) s))
    {final : Outgoing.State Q Q} {visits pops : ℕ}
    (outside : ¬ Internal (nextK orbit d s t) orbit s t)
    (run : Outgoing.Run (rootOut d.fold.root P) (fun b => P b) ClosureImplementation.labels
      ⟨∅, [(d.fold.root s, t)], []⟩ final visits pops) :
    Invariant (Γ := Γ) P orbit (installed orbit d s t d.fold final.pairs) := by
  let d' := installed orbit d s t d.fold final.pairs
  let H := addImages (Γ := Γ) (reference (Γ := Γ) d) s t
  let R := ClosureImplementation.classes d.fold
  have step : Update P orbit d s t d' final.pairs visits pops := .outgoing outside run
  have hroot : ∀ x y, R x y ↔ d.fold.root x = d.fold.root y := fun _ _ => Iff.rfl
  have hinv := run.invariant (Outgoing.invariant_start
    (rootOut d.fold.root P) (fun b => P b) ClosureImplementation.labels (d.fold.root s, t))
  have hK : ∀ i j, Path (nextK orbit d s t) i j ↔ Path (OrbitGraph H orbit) i j :=
    quotient_paths_after_update horbit old.quotient_paths s t
  have hunchanged : componentSetoid H = componentSetoid (reference (Γ := Γ) d) :=
    external_reference_components horbit hK outside
  have hclass : R = componentSetoid H := old.classes_reference.trans hunchanged.symm
  have hprov : ∀ pair ∈ final.pairs,
      ∃ g : Γ, pair.1 = d.fold.root (g • s) ∧ pair.2 = g • t := by
    intro pair hp
    exact coupled_provenance gen hP hroot old.fold_wellFormed.idempotent old.stable
      ClosureImplementation.labels s t (hinv.pair_provenance pair hp)
  have hpairsOutside : ∀ pair ∈ final.pairs, ¬ componentSetoid H pair.1 pair.2 := by
    intro pair hp
    exact outgoing_pair_external old.classes_reference hroot old.fold_wellFormed.idempotent
      horbit hK outside (hprov pair hp)
  have hpaths : ∀ x y, graph d' x y → Path H x y := by
    intro x y hxy
    rcases (step.graph_iff x y).mp hxy with hxy | hxy
    · exact path_of_graphExtends (addImages_extends _ s t) (old.edge_paths x y hxy)
    · exact outgoing_edge_path old.classes_reference hroot old.fold_wellFormed.idempotent
        s t (hprov (x, y) hxy)
  have hcomp : componentSetoid (graph d') = componentSetoid H := by
    apply le_antisymm
    · exact componentSetoid_le_of_edge_paths hpaths
    · intro x y hxy
      rw [hunchanged, ← old.components] at hxy
      exact ⟨path_of_graphExtends step.extends hxy.1, path_of_graphExtends step.extends hxy.2⟩
  have hcurrent : Path (graph d') s t := by
    have hrel := root_related hroot old.fold_wellFormed.idempotent s
    change ClosureImplementation.classes d.fold (d.fold.root s) s at hrel
    rw [old.classes_graph] at hrel
    exact (path_of_graphExtends step.extends hrel.2).tail
      ((step.graph_iff _ _).mpr (Or.inr run.seed_pair))
  have hcovered : ∀ g : Γ, d.fold.root (g • s) ∈ final.marked :=
    outgoing_group_coverage gen hgen hP hroot old.fold_wellFormed.idempotent old.stable
      ClosureImplementation.labels (by simp [ClosureImplementation.labels]) s t hinv run.finished
  have hsinks : ∀ C, Sink (graph d') C ↔ Sink H C := by
    apply same_sinks_of_witnesses hcomp hpaths
    intro q hn
    have hcompOld : component H q = component (reference (Γ := Γ) d) q :=
      component_eq_of_setoid_eq hunchanged q
    have hGcomp := component_eq_of_setoid_eq old.components q
    classical
    by_cases hold : Sink (reference (Γ := Γ) d) (component (reference (Γ := Γ) d) q)
    · obtain ⟨a, b, ha, hab, hb⟩ := nonsink_has_edge hn
      rcases hab with hab | ⟨g, rfl, rfl⟩
      · exact False.elim ((hcompOld ▸ hb)
          (hold.2.1 a (hcompOld ▸ ha) b hab))
      · obtain ⟨z, hz⟩ := (hinv.marked_pairs (d.fold.root (g • s))).mp (hcovered g)
        have hrel := root_related hroot old.fold_wellFormed.idempotent (g • s)
        change ClosureImplementation.classes d.fold (d.fold.root (g • s)) (g • s) at hrel
        rw [old.classes_reference] at hrel
        have hx : d.fold.root (g • s) ∈ component H q := by
          obtain ⟨hqgs, hgsq⟩ := mem_component.mp ha
          exact mem_component.mpr
            ⟨hqgs.trans (path_of_graphExtends (addImages_extends _ s t) hrel.2),
              (path_of_graphExtends (addImages_extends _ s t) hrel.1).trans hgsq⟩
        refine ⟨d.fold.root (g • s), z, hx, (step.graph_iff _ _).mpr (Or.inr hz), ?_⟩
        intro hzC
        exact hpairsOutside (d.fold.root (g • s), z) hz
          ⟨(mem_component.mp hx).2.trans (mem_component.mp hzC).1,
            (mem_component.mp hzC).2.trans (mem_component.mp hx).1⟩
    · have hGn : ¬ Sink (graph d) (component (graph d) q) := by
        intro hq
        apply hold
        simpa only [hGcomp] using (old.same_sinks _).mp hq
      obtain ⟨x, y, hx, hxy, hy⟩ := nonsink_has_edge hGn
      have heq : component (graph d) q = component H q := hGcomp.trans hcompOld.symm
      exact ⟨x, y, heq ▸ hx, step.extends x y hxy, heq ▸ hy⟩
  apply assemble_update step old htrans horbit hsource old.fold_wellFormed old.quiescent
  · exact hclass.trans hcomp.symm
  · rw [step.reference]
    exact hclass
  · rw [step.reference]
    exact hpaths
  · rw [step.reference]
    exact hsinks
  · exact hcurrent

/-- The complete Algorithm 1 invariant follows from a literal valid update.
The operational constructors carry no component, sink, path, or closure
correctness postconditions. -/
theorem Update.preserves {P : Label → Equiv.Perm Q} (gen : Label → Γ)
    (hgen : Subgroup.closure (Set.range gen) = ⊤) (hP : ∀ b x, gen b • x = P b x)
    {orbit : Q → I} {d d' : Data Q I Label} {s t : Q}
    {pairs : List (Q × Q)} {visits pops : ℕ}
    (step : Update P orbit d s t d' pairs visits pops)
    (old : Invariant (Γ := Γ) P orbit d)
    (htrans : ∀ x y, orbit x = orbit y → ∃ g : Γ, g • x = y)
    (horbit : ∀ (g : Γ) x, orbit (g • x) = orbit x)
    (hsource : Sink (graph d) (component (graph d) s)) :
    Invariant (Γ := Γ) P orbit d' := by
  cases step with
  | internal inside close =>
      exact internal_update_preserves gen hgen hP old htrans horbit hsource inside close
  | outgoing outside run =>
      exact outgoing_update_preserves gen hgen hP old htrans horbit hsource outside run

theorem Update.current_path {P : Label → Equiv.Perm Q} {orbit : Q → I}
    {d d' : Data Q I Label} {s t : Q} {pairs : List (Q × Q)} {visits pops : ℕ}
    (step : Update P orbit d s t d' pairs visits pops)
    (h : Invariant (Γ := Γ) P orbit d') : Path (graph d') s t := by
  apply h.selected_paths
  change (s, t) ∈ d'.selected
  rw [step.shape.2.1]
  exact List.mem_cons_self

end CompleteReachability.ComponentMaintenance
