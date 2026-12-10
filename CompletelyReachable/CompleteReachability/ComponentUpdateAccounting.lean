import CompleteReachability.ComponentUpdateCorrect
import CompleteReachability.ClosureImplementationCost
import CompleteReachability.SparseAccounting
import CompleteReachability.OccurrenceAccounting

namespace CompleteReachability.ComponentMaintenance

open DraftV30
open scoped BigOperators

universe u v w z
variable {Q : Type u} {I : Type v} {Γ : Type w} {Label : Type z}
variable [Group Γ] [MulAction Γ Q]
variable [DecidableEq Q] [DecidableEq I] [Fintype Q] [Fintype I]
variable [DecidableEq Label] [Fintype Label]

theorem roots_card_eq_components {root : Q → Q} {G : Graph Q}
    (hi : ∀ x, root (root x) = root x)
    (hroot : ∀ x y, componentSetoid G x y ↔ root x = root y) :
    (ClosureImplementation.roots root).card = (components G).card := by
  classical
  apply Finset.card_bij (fun q _ => component G q)
  · intro q _
    exact component_mem_components G q
  · intro x hx y hy hxy
    have hxroot : root x = x := (Finset.mem_filter.mp hx).2
    have hyroot : root y = y := (Finset.mem_filter.mp hy).2
    have hrel : componentSetoid G x y := mem_component.mp (hxy.symm ▸ mem_component_self G y)
    exact hxroot.symm.trans (((hroot x y).mp hrel).trans hyroot)
  · intro C hC
    obtain ⟨q, rfl⟩ := mem_components.mp hC
    refine ⟨root q, by simp [ClosureImplementation.roots, hi], ?_⟩
    have hrel := (hroot (root q) q).mpr (hi q)
    exact component_eq_of_mutual hrel.1 hrel.2

omit [DecidableEq I] [Fintype I] [DecidableEq Label] [Fintype Label] in
theorem Invariant.roots_card {P : Label → Equiv.Perm Q} {orbit : Q → I}
    {d : Data Q I Label} (h : Invariant (Γ := Γ) P orbit d) :
    (ClosureImplementation.roots d.fold.root).card = (CompleteReachability.components (graph d)).card := by
  apply roots_card_eq_components h.fold_wellFormed.idempotent
  intro x y
  rw [← h.classes_graph]
  exact Iff.rfl

omit [DecidableEq Q] [DecidableEq Label] [Fintype Label] in
theorem outgoing_components_unchanged {P : Label → Equiv.Perm Q} {orbit : Q → I}
    {d : Data Q I Label} {s t : Q} {final : Outgoing.State Q Q}
    (old : Invariant (Γ := Γ) P orbit d)
    (next : Invariant (Γ := Γ) P orbit (installed orbit d s t d.fold final.pairs)) :
    ∀ q, component (graph d) q = component (graph (installed orbit d s t d.fold final.pairs)) q :=
  component_eq_of_setoid_eq (old.classes_graph.symm.trans next.classes_graph)

/-- Every marked source denotes a different old sink and has a returned edge
leaving its unchanged class. Therefore visits are charged to actual lost sinks. -/
theorem outgoing_visits_le_losses {P : Label → Equiv.Perm Q} (gen : Label → Γ)
    (hP : ∀ b x, gen b • x = P b x)
    {orbit : Q → I} {d : Data Q I Label} {s t : Q}
    (old : Invariant (Γ := Γ) P orbit d)
    (horbit : ∀ (g : Γ) x, orbit (g • x) = orbit x)
    (hsource : Sink (graph d) (component (graph d) s))
    {final : Outgoing.State Q Q} {visits pops : ℕ}
    (outside : ¬ Internal (nextK orbit d s t) orbit s t)
    (run : Outgoing.Run (rootOut d.fold.root P) (fun b => P b) ClosureImplementation.labels
      ⟨∅, [(d.fold.root s, t)], []⟩ final visits pops)
    (next : Invariant (Γ := Γ) P orbit (installed orbit d s t d.fold final.pairs)) :
    visits ≤ (sinks (graph d) \ sinks (graph (installed orbit d s t d.fold final.pairs))).card := by
  classical
  let d' := installed orbit d s t d.fold final.pairs
  let R := ClosureImplementation.classes d.fold
  let H := addImages (Γ := Γ) (reference (Γ := Γ) d) s t
  have step : Update P orbit d s t d' final.pairs visits pops := .outgoing outside run
  have hinv := run.invariant (Outgoing.invariant_start
    (rootOut d.fold.root P) (fun b => P b) ClosureImplementation.labels (d.fold.root s, t))
  have hroot : ∀ x y, R x y ↔ d.fold.root x = d.fold.root y := fun _ _ => Iff.rfl
  have hprov : ∀ pair ∈ final.pairs,
      ∃ g : Γ, pair.1 = d.fold.root (g • s) ∧ pair.2 = g • t := by
    intro pair hp
    exact coupled_provenance gen hP hroot old.fold_wellFormed.idempotent old.stable
      ClosureImplementation.labels s t (hinv.pair_provenance pair hp)
  have hfixed : ∀ u ∈ final.marked, d.fold.root u = u := by
    intro u hu
    obtain ⟨z, hz⟩ := (hinv.marked_pairs u).mp hu
    exact coupled_root_fixed old.fold_wellFormed.idempotent
      ClosureImplementation.labels s t (hinv.pair_provenance (u, z) hz)
  have hsourceH : Sink (reference (Γ := Γ) d) (component (reference (Γ := Γ) d) s) := by
    simpa only [component_eq_of_setoid_eq old.components s] using (old.same_sinks _).mp hsource
  have hK : ∀ i j, Path (nextK orbit d s t) i j ↔ Path (OrbitGraph H orbit) i j :=
    quotient_paths_after_update horbit old.quotient_paths s t
  have hmap : ∀ u ∈ final.marked,
      component (graph d) u ∈ sinks (graph d) \ sinks (graph d') := by
    intro u hu
    obtain ⟨z, hz⟩ := (hinv.marked_pairs u).mp hu
    obtain ⟨g, hg, _⟩ := hprov (u, z) hz
    change u = d.fold.root (g • s) at hg
    have hrel := root_related hroot old.fold_wellFormed.idempotent (g • s)
    change ClosureImplementation.classes d.fold (d.fold.root (g • s)) (g • s) at hrel
    rw [old.classes_reference] at hrel
    have hcomponent : component (reference (Γ := Γ) d) u =
        component (reference (Γ := Γ) d) (g • s) := by
      rw [hg]
      exact component_eq_of_mutual hrel.1 hrel.2
    have huSink : Sink (graph d) (component (graph d) u) := by
      apply (old.same_sinks _).mpr
      rw [component_eq_of_setoid_eq old.components u, hcomponent]
      exact sink_component_smul (imageGraph_invariant (Γ := Γ) (selectedGraph d)) hsourceH g
    refine Finset.mem_sdiff.mpr ⟨mem_sinks.mpr huSink, ?_⟩
    intro hnewSink
    have hsink := mem_sinks.mp hnewSink
    have houtedge : graph d' u z := (step.graph_iff u z).mpr (Or.inr hz)
    have hzC := hsink.2.1 u (mem_component_self (graph d) u) z houtedge
    have hnewcomp := outgoing_components_unchanged old next u
    rw [hnewcomp] at hzC
    have hnewrel : componentSetoid (graph d') u z := mem_component.mp hzC
    rw [next.components, step.reference] at hnewrel
    exact outgoing_pair_external old.classes_reference hroot old.fold_wellFormed.idempotent
      horbit hK outside (hprov (u, z) hz) hnewrel
  have hinj : Set.InjOn (component (graph d)) final.marked := by
    intro x hx y hy hxy
    have hrel : componentSetoid (graph d) x y :=
      mem_component.mp (hxy.symm ▸ mem_component_self (graph d) y)
    rw [← old.classes_graph] at hrel
    change d.fold.root x = d.fold.root y at hrel
    exact (hfixed x hx).symm.trans (hrel.trans (hfixed y hy))
  have hcard := Finset.card_le_card_of_injOn (component (graph d)) hmap hinj
  have hvisits : final.marked.card = visits := by simpa using run.counts.1
  exact hvisits ▸ hcard

/-- A per-update bound involving only actual graph count decreases. -/
theorem Update.pair_and_visit_bounds {P : Label → Equiv.Perm Q} (gen : Label → Γ)
    (hP : ∀ b x, gen b • x = P b x)
    {orbit : Q → I} {d d' : Data Q I Label} {s t : Q}
    {pairs : List (Q × Q)} {visits pops : ℕ}
    (step : Update P orbit d s t d' pairs visits pops)
    (old : Invariant (Γ := Γ) P orbit d) (next : Invariant (Γ := Γ) P orbit d')
    (horbit : ∀ (g : Γ) x, orbit (g • x) = orbit x)
    (hsource : Sink (graph d) (component (graph d) s)) :
    pairs.length ≤ 2 * ((components (graph d)).card - (components (graph d')).card) +
      ((sinks (graph d)).card - (sinks (graph d')).card) ∧
    visits ≤ (sinks (graph d)).card - (sinks (graph d')).card ∧
    pops ≤ 1 + Fintype.card Label * visits := by
  cases step with
  | internal inside close =>
      rename_i fold
      have he := close.edge_length
      simp only [ClosureImplementation.enqueue_root] at he
      rw [old.roots_card] at he
      have hn : (ClosureImplementation.roots fold.root).card =
          (components (graph (installed orbit d s t fold pairs))).card := next.roots_card
      rw [hn] at he
      have hm := components_card_mono (Update.extends (Update.internal (P := P) inside close))
      constructor
      · omega
      · simp
  | outgoing outside run =>
      have hc := outgoing_visits_le_losses gen hP old horbit hsource outside run next
      have hs := outgoing_components_unchanged old next
      have hstep := Update.outgoing outside run
      rw [SparseAccounting.outgoing_loss_eq hstep.extends hs] at hc
      have hpairs := run.counts.2.1
      simp only [List.length_nil, zero_add] at hpairs
      have hpops : pops = 1 + Fintype.card Label * visits := by
        simpa [ClosureImplementation.labels] using run.counts.2.2
      exact ⟨by omega, hc, hpops.le⟩

/-- Subtraction-free form for induction over a concrete execution trace. -/
theorem Update.paid {P : Label → Equiv.Perm Q} (gen : Label → Γ)
    (hP : ∀ b x, gen b • x = P b x)
    {orbit : Q → I} {d d' : Data Q I Label} {s t : Q}
    {pairs : List (Q × Q)} {visits pops : ℕ}
    (step : Update P orbit d s t d' pairs visits pops)
    (old : Invariant (Γ := Γ) P orbit d) (next : Invariant (Γ := Γ) P orbit d')
    (horbit : ∀ (g : Γ) x, orbit (g • x) = orbit x)
    (hsource : Sink (graph d) (component (graph d) s)) :
    pairs.length + 2 * (components (graph d')).card + (sinks (graph d')).card ≤
      2 * (components (graph d)).card + (sinks (graph d)).card ∧
    visits + (sinks (graph d')).card ≤ (sinks (graph d)).card ∧
    pops ≤ 1 + Fintype.card Label * visits := by
  have h := step.pair_and_visit_bounds gen hP old next horbit hsource
  have hc := components_card_mono step.extends
  have hs := sinks_card_mono step.extends
  exact ⟨by omega, by omega, h.2.2⟩

end CompleteReachability.ComponentMaintenance
