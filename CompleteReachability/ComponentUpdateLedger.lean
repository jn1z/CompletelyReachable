import CompleteReachability.ComponentUpdateAccounting

namespace CompleteReachability.ComponentMaintenance

open DraftV30
open scoped BigOperators

universe u v w z
variable {Q : Type u} {I : Type v} {Γ : Type w} {Label : Type z}
variable [Group Γ] [MulAction Γ Q]
variable [DecidableEq Q] [DecidableEq I] [Fintype Q] [Fintype I]
variable [DecidableEq Label] [Fintype Label]

noncomputable def scanTest (orbit : Q → I) (d : Data Q I Label) (s t : Q)
    (e : Q × Q) : Bool := by
  classical
  exact decide (¬ Internal d.K orbit s t ∧ Internal (nextK orbit d s t) orbit e.1 e.2)

omit [DecidableEq Q] [Fintype Q] [DecidableEq Label] [Fintype Label] in
theorem scanPairs_eq (orbit : Q → I) (d : Data Q I Label) (s t : Q) :
    scanPairs orbit d s t = (d.edges.filter (scanTest orbit d s t)).map
      (fun e => (d.fold.root e.1, d.fold.root e.2)) := by
  classical
  by_cases h : Internal d.K orbit s t
  · have ht : scanTest orbit d s t = fun _ => false := by
      funext e
      simp [scanTest, h]
    simp [scanPairs, h, ht]
  · have ht : scanTest orbit d s t =
        fun e => decide (Internal (nextK orbit d s t) orbit e.1 e.2) := by
      funext e
      simp [scanTest, h]
    simp [scanPairs, h, ht]

noncomputable def closureInputs (orbit : Q → I) (d : Data Q I Label) (s t : Q) : ℕ := by
  classical
  exact if Internal (nextK orbit d s t) orbit s t then
    (ClosureImplementation.enqueue d.fold (queuedPairs orbit d s t)).machine.pending.length else 0

theorem Update.roots_coarsen {P : Label → Equiv.Perm Q} {orbit : Q → I}
    {d d' : Data Q I Label} {s t : Q} {pairs : List (Q × Q)} {visits pops : ℕ}
    (step : Update P orbit d s t d' pairs visits pops)
    (old : Invariant (Γ := Γ) P orbit d) (next : Invariant (Γ := Γ) P orbit d') :
    ∀ x y, d.fold.root x = d.fold.root y → d'.fold.root x = d'.fold.root y := by
  intro x y hxy
  have hrel : ClosureImplementation.classes d.fold x y := hxy
  rw [old.classes_graph] at hrel
  have hrel' : componentSetoid (graph d') x y :=
    ⟨path_of_graphExtends step.extends hrel.1, path_of_graphExtends step.extends hrel.2⟩
  rw [← next.classes_graph] at hrel'
  exact hrel'

/-- Each nontrivial input of a merger scan consumes its stored occurrence's
unresolved credit. This is the concrete instantiation of occurrence accounting. -/
theorem Update.inputs_paid {P : Label → Equiv.Perm Q} {orbit : Q → I}
    {d d' : Data Q I Label} {s t : Q} {pairs : List (Q × Q)} {visits pops : ℕ}
    (step : Update P orbit d s t d' pairs visits pops)
    (old : Invariant (Γ := Γ) P orbit d) (next : Invariant (Γ := Γ) P orbit d')
    (htrans : ∀ x y, orbit x = orbit y → ∃ g : Γ, g • x = y)
    (horbit : ∀ (g : Γ) x, orbit (g • x) = orbit x) :
    OccurrenceAccounting.unresolvedCount d'.fold.root d'.edges + closureInputs orbit d s t ≤
      OccurrenceAccounting.unresolvedCount d.fold.root d.edges + pairs.length + 1 := by
  classical
  have hscan : ∀ e ∈ d.edges, scanTest orbit d s t e = true → d'.fold.root e.1 = d'.fold.root e.2 := by
    intro e he ht
    have hint : Internal d'.K orbit e.1 e.2 := by
      rw [step.shape.2.2]
      exact (of_decide_eq_true ht).2
    exact next.internal_path htrans horbit (next.edge_paths e.1 e.2 (step.extends _ _ he)) hint
  have hcoarse := step.roots_coarsen old next
  cases step with
  | internal inside close =>
      have hpaid := OccurrenceAccounting.update_input_paid d.edges pairs
        (scanTest orbit d s t) s t hcoarse hscan
      classical
      simp only [closureInputs, ite_eq_left inside]
      change OccurrenceAccounting.unresolvedCount _ (pairs ++ d.edges) +
        (ClosureImplementation.enqueuePairs d.fold.machine.pending (queuedPairs orbit d s t)).length ≤ _
      rw [old.quiescent, queuedPairs, scanPairs_eq]
      exact hpaid
  | outgoing outside run =>
      rename_i final
      classical
      simp only [closureInputs, ite_eq_right outside, add_zero]
      change OccurrenceAccounting.unresolvedCount d.fold.root (_ ++ d.edges) ≤ _
      rw [OccurrenceAccounting.unresolvedCount_append]
      have hlen := OccurrenceAccounting.unresolvedCount_le d.fold.root final.pairs
      omega

theorem Update.K_extends {P : Label → Equiv.Perm Q} {orbit : Q → I}
    {d d' : Data Q I Label} {s t : Q} {pairs : List (Q × Q)} {visits pops : ℕ}
    (step : Update P orbit d s t d' pairs visits pops) : GraphExtends d.K d'.K := by
  classical
  rw [step.shape.2.2]
  unfold nextK updateQuotient
  split
  · exact fun _ _ h => h
  · exact insert_extends _ _ _

noncomputable def Kinsertions (orbit : Q → I) (d : Data Q I Label) (s t : Q) : ℕ := by
  classical
  exact if Internal d.K orbit s t then 0 else 1

noncomputable def Kmergers (orbit : Q → I) (d : Data Q I Label) (s t : Q) : ℕ := by
  classical
  exact if ¬ Internal d.K orbit s t ∧ Internal (nextK orbit d s t) orbit s t then 1 else 0

theorem Update.Kinsertions_paid {P : Label → Equiv.Perm Q} {orbit : Q → I}
    {d d' : Data Q I Label} {s t : Q} {pairs : List (Q × Q)} {visits pops : ℕ}
    (step : Update P orbit d s t d' pairs visits pops)
    (old : Invariant (Γ := Γ) P orbit d)
    (htrans : ∀ x y, orbit x = orbit y → ∃ g : Γ, g • x = y)
    (horbit : ∀ (g : Γ) x, orbit (g • x) = orbit x)
    (hsource : Sink (graph d) (component (graph d) s)) :
    graphPotential d'.K + Kinsertions orbit d s t ≤ graphPotential d.K := by
  classical
  by_cases hint : Internal d.K orbit s t
  · simp only [Kinsertions, ite_eq_left hint, add_zero]
    exact graphPotential_mono step.K_extends
  · have hout : orbit t ∉ component d.K (orbit s) := fun h => hint (mem_component.mp h)
    have hnew : d'.K (orbit s) (orbit t) := by
      rw [step.shape.2.2]
      have hne : component d.K (orbit s) ≠ component d.K (orbit t) :=
        fun h => hint ((internal_iff_components_eq _ _ _ _).mpr h)
      simp only [nextK, updateQuotient, ite_eq_right hne]
      exact inserted_edge _ _ _
    have hsK := (old.state_sink_iff_orbit_sink htrans horbit s).mp hsource
    have hd := graphPotential_strict step.K_extends hsK hout hnew
    simp only [Kinsertions, ite_eq_right hint]
    omega

theorem Update.Kmergers_paid {P : Label → Equiv.Perm Q} {orbit : Q → I}
    {d d' : Data Q I Label} {s t : Q} {pairs : List (Q × Q)} {visits pops : ℕ}
    (step : Update P orbit d s t d' pairs visits pops) :
    (components d'.K).card + Kmergers orbit d s t ≤ (components d.K).card := by
  classical
  have hmono := components_card_mono step.K_extends
  by_cases hm : ¬ Internal d.K orbit s t ∧ Internal (nextK orbit d s t) orbit s t
  · have hin : Internal d'.K orbit s t := step.shape.2.2.symm ▸ hm.2
    have hlt := components_card_lt_of_merge step.K_extends
      (fun h => hm.1 (mem_component.mp h)) (mem_component.mpr hin)
    simp only [Kmergers, ite_eq_left hm]
    omega
  · simpa only [Kmergers, ite_eq_right hm, add_zero] using hmono

end CompleteReachability.ComponentMaintenance
