import CompleteReachability.ComponentUpdateCorrect
import CompleteReachability.ComponentUpdateLedger
import CompleteReachability.ClosureImplementationCost
import CompleteReachability.ClosureImplementationParent
import CompleteReachability.QueryAccounting

/-!
# Parent-array and operation-counter realization of Algorithm 1

The component state carries resolved root labels as proof data. This module
realizes them by the actual parent forest: optional full compression sweeps,
one or two recursive endpoint queries, then the links of the closure run.
Counters follow the same sequence of closure components as the parent writes.
-/

namespace CompleteReachability.ComponentCosted

open DraftV30 ComponentMaintenance
open ClosureImplementation

universe u v w z
variable {Q : Type u} {I : Type v} {Γ : Type w} {Label : Type z}
variable [DecidableEq Q] [DecidableEq I] [Fintype Q] [Fintype I]
variable [DecidableEq Label] [Fintype Label]

inductive ConcreteClose : State Q Label → (Q → Q) → State Q Label → (Q → Q) →
    List (Q × Q) → Counters → Prop
  | done (s : State Q Label) (p : Q → Q) (empty : s.machine.pending = []) :
      ConcreteClose s p s p [] ⟨0,0,0,0,0,0⟩
  | step {s t : State Q Label} {p p' : Q → Q}
      (c : Components s.root s.machine.pending) (nonempty : s.machine.pending ≠ [])
      {edges : List (Q × Q)} {w : Counters}
      (tail : ConcreteClose (batch s c)
        (Representative.linkBatch p c.next (active s.machine.pending)) t p' edges w) :
      ConcreteClose s p t p' (emitted c ++ edges)
        ⟨1 + w.batches, (active s.machine.pending).card + w.vertices,
          batchRecords s c + w.records, (batch s c).machine.pending.length + w.generated,
          s.machine.pending.length + w.consumed, (retired c).card + w.retired⟩

theorem ConcreteClose.counted {s t : State Q Label} {p p' : Q → Q}
    {edges : List (Q × Q)} {w : Counters} (h : ConcreteClose s p t p' edges w) :
    CountedRun s t edges w := by
  induction h with
  | done s _ he => exact .done s he
  | step c hn _ ih => exact .step c hn ih

theorem ConcreteClose.parents {s t : State Q Label} {p p' : Q → Q}
    {edges : List (Q × Q)} {w : Counters} (h : ConcreteClose s p t p' edges w) :
    ParentRun s p t p' edges := by
  induction h with
  | done s p he => exact .done s p he
  | step c hn _ ih => exact .step c hn ih

theorem ConcreteClose.edge_length {s t : State Q Label} {p p' : Q → Q}
    {edges : List (Q × Q)} {w : Counters} (h : ConcreteClose s p t p' edges w) :
    edges.length = 2 * w.retired := h.counted.edge_length

theorem realize_close {s t : State Q Label} {edges : List (Q × Q)}
    (h : CloseRun s t edges) (p : Q → Q) :
    ∃ p' w, ConcreteClose s p t p' edges w := by
  induction h generalizing p with
  | done s he => exact ⟨p, _, .done s p he⟩
  | step c hn _ ih =>
      obtain ⟨p', w, hw⟩ := ih (Representative.linkBatch p c.next (active _))
      exact ⟨p', _, .step c hn hw⟩

def NeedsSweep (orbit : Q → I) (d : Data Q I Label) (s t : Q) : Prop :=
  ¬ Internal d.K orbit s t ∧ Internal (nextK orbit d s t) orbit s t

inductive Sweep (orbit : Q → I) (d : Data Q I Label) (s t : Q) :
    (Q → Q) → (Q → Q) → ℕ → Prop
  | skip (p : Q → Q) (h : ¬ NeedsSweep orbit d s t) : Sweep orbit d s t p p 0
  | scan {p p' : Q → Q} {cost : ℕ} (h : NeedsSweep orbit d s t)
      (execution : Representative.Queries p Finset.univ.toList p' cost) :
      Sweep orbit d s t p p' cost

omit [DecidableEq Label] [Fintype Label] in
theorem sweep_exists (orbit : Q → I) (d : Data Q I Label) (s t : Q)
    {p : Q → Q} (hF : Representative.Forest p) :
    ∃ p' cost, Sweep orbit d s t p p' cost := by
  classical
  by_cases hs : NeedsSweep orbit d s t
  · obtain ⟨p', cost, hp⟩ := Representative.queries_exist hF Finset.univ.toList
    exact ⟨p', cost, .scan hs hp⟩
  · exact ⟨p, 0, .skip p hs⟩

omit [DecidableEq Label] [Fintype Label] in
theorem Sweep.rootMap {orbit : Q → I} {d : Data Q I Label} {s t : Q}
    {p p' : Q → Q} {cost : ℕ} (h : Sweep orbit d s t p p' cost)
    (hR : Representative.RootMap p d.fold.root) : Representative.RootMap p' d.fold.root := by
  cases h with
  | skip => exact hR
  | scan _ he => exact he.rootMap hR

omit [DecidableEq Label] [Fintype Label] in
theorem Sweep.preserves {orbit : Q → I} {d : Data Q I Label} {s t : Q}
    {p p' : Q → Q} {cost : ℕ} (h : Sweep orbit d s t p p' cost)
    (hF : Representative.Forest p) (hR : Representative.RootMap p d.fold.root) :
    Representative.Forest p' ∧ Representative.RootMap p' d.fold.root := by
  refine ⟨?_, h.rootMap hR⟩
  cases h with
  | skip => exact hF
  | scan _ he => exact he.forest hF

omit [DecidableEq Label] [Fintype Label] in
theorem Sweep.resolved {orbit : Q → I} {d : Data Q I Label} {s t : Q}
    {p p' : Q → Q} {cost : ℕ} (h : Sweep orbit d s t p p' cost)
    (hR : Representative.RootMap p d.fold.root) (hs : NeedsSweep orbit d s t) :
    p' = d.fold.root := by
  cases h with
  | skip hn => exact False.elim (hn hs)
  | scan _ he => exact he.sweep_roots hR (by simp)

omit [DecidableEq Label] [Fintype Label] in
theorem Sweep.cost_le {orbit : Q → I} {d : Data Q I Label} {s t : Q}
    {p p' : Q → Q} {cost : ℕ} (h : Sweep orbit d s t p p' cost) :
    cost ≤ 3 * Fintype.card Q := by
  cases h with
  | skip => omega
  | scan _ he =>
      have hc := he.cost_le
      simp only [Finset.length_toList, Finset.card_univ] at hc
      omega

omit [DecidableEq Label] [Fintype Label] in
theorem Sweep.zero_of_not_needed {orbit : Q → I} {d : Data Q I Label} {s t : Q}
    {p p' : Q → Q} {cost : ℕ} (h : Sweep orbit d s t p p' cost)
    (hn : ¬ NeedsSweep orbit d s t) : cost = 0 := by
  cases h with
  | skip => rfl
  | scan hs _ => exact False.elim (hn hs)

structure Work where
  sweepCalls : ℕ
  queryCalls : ℕ
  inputPairs : ℕ
  closure : Counters

def noClosure : Counters := ⟨0,0,0,0,0,0⟩

inductive CountedUpdate (P : Label → Equiv.Perm Q) (orbit : Q → I) :
    Data Q I Label → (Q → Q) → Q → Q → Data Q I Label → (Q → Q) →
      List (Q × Q) → ℕ → ℕ → Work → Prop
  | internal {d : Data Q I Label} {s t : Q} {fold : State Q Label}
      {p ps pm pq p' : Q → Q} {sc ca cb : ℕ} {pairs canonical : List (Q × Q)} {w : Counters}
      (inside : Internal (nextK orbit d s t) orbit s t)
      (sweep : Sweep orbit d s t p ps sc)
      (first : Representative.Find ps s pm (d.fold.root s) ca)
      (second : Representative.Find pm t pq (d.fold.root t) cb)
      (close : ConcreteClose (enqueue d.fold (queuedPairs orbit d s t)) pq fold p' canonical w)
      (returned : ∀ pair, pair ∈ pairs ↔ pair ∈ canonical)
      (returnedLength : pairs.length = canonical.length) :
      CountedUpdate P orbit d p s t (installed orbit d s t fold pairs) p' pairs 0 0
        ⟨sc, ca + cb, (enqueue d.fold (queuedPairs orbit d s t)).machine.pending.length, w⟩
  | outgoing {d : Data Q I Label} {s t : Q} {p p' : Q → Q} {cost : ℕ}
      {final : Outgoing.State Q Q} {visits pops : ℕ}
      (outside : ¬ Internal (nextK orbit d s t) orbit s t)
      (query : Representative.Find p s p' (d.fold.root s) cost)
      (run : Outgoing.Run (rootOut d.fold.root P) (fun b => P b) labels
        ⟨∅, [(d.fold.root s, t)], []⟩ final visits pops) :
      CountedUpdate P orbit d p s t (installed orbit d s t d.fold final.pairs) p'
        final.pairs visits pops ⟨0, cost, 0, noClosure⟩

theorem CountedUpdate.forget {P : Label → Equiv.Perm Q} {orbit : Q → I}
    {d d' : Data Q I Label} {p p' : Q → Q} {s t : Q} {pairs : List (Q × Q)}
    {visits pops : ℕ} {w : Work} (h : CountedUpdate P orbit d p s t d' p' pairs visits pops w) :
    Update P orbit d s t d' pairs visits pops := by
  cases h with
  | internal inside _ _ _ close hm hl => exact .internal inside (.ofRun close.counted.run hm hl)
  | outgoing outside _ run => exact .outgoing outside run

theorem realize_update {P : Label → Equiv.Perm Q} {orbit : Q → I}
    {d d' : Data Q I Label} {s t : Q} {pairs : List (Q × Q)} {visits pops : ℕ}
    (h : Update P orbit d s t d' pairs visits pops)
    (p : Q → Q) (hF : Representative.Forest p) (hR : Representative.RootMap p d.fold.root) :
    ∃ p' w, CountedUpdate P orbit d p s t d' p' pairs visits pops w := by
  cases h with
  | internal inside close =>
      obtain ⟨canonical, run, hm, hl⟩ := close.witness
      obtain ⟨ps, sc, hs⟩ := sweep_exists orbit d s t hF
      have hps := hs.preserves hF hR
      obtain ⟨pm, rs, ca, hfirst⟩ := Representative.find_exists hps.1 s
      have hrs := hfirst.result hps.2
      subst rs
      obtain ⟨pq, rt, cb, hsecond⟩ := Representative.find_exists (hfirst.forest hps.1) t
      have hrt := hsecond.result (hfirst.rootMap hps.2)
      subst rt
      obtain ⟨p', w, hc⟩ := realize_close run pq
      exact ⟨p', _, .internal inside hs hfirst hsecond hc hm hl⟩
  | outgoing outside run =>
      obtain ⟨p', rs, cost, hf⟩ := Representative.find_exists hF s
      have hrs := hf.result hR
      subst rs
      exact ⟨p', _, .outgoing outside hf run⟩

theorem CountedUpdate.parents {P : Label → Equiv.Perm Q} {orbit : Q → I}
    {d d' : Data Q I Label} {p p' : Q → Q} {s t : Q} {pairs : List (Q × Q)}
    {visits pops : ℕ} {w : Work} (h : CountedUpdate P orbit d p s t d' p' pairs visits pops w)
    (hf : WellFormed P d.fold) (hF : Representative.Forest p)
    (hR : Representative.RootMap p d.fold.root) :
    Representative.Forest p' ∧ Representative.RootMap p' d'.fold.root := by
  cases h with
  | internal _ sweep first second close _ _ =>
      have hs := sweep.preserves hF hR
      have hmid := first.forest hs.1
      have hmidR := first.rootMap hs.2
      exact close.parents.forest_rootMap
        (enqueue_wellFormed hf _ (queuedPairs_rooted hf.idempotent))
        (second.forest hmid) (second.rootMap hmidR)
  | outgoing _ query _ => exact ⟨query.forest hF, query.rootMap hR⟩

theorem CountedUpdate.closure_paid {P : Label → Equiv.Perm Q} {orbit : Q → I}
    {d d' : Data Q I Label} {p p' : Q → Q} {s t : Q} {pairs : List (Q × Q)}
    {visits pops : ℕ} {w : Work} (h : CountedUpdate P orbit d p s t d' p' pairs visits pops w)
    (hf : WellFormed P d.fold) :
    w.closure.primitiveSteps (Fintype.card Label) (2 * w.closure.retired) ≤
      3 * w.inputPairs + 80 * (Fintype.card Label + 1) * w.closure.retired := by
  cases h with
  | internal _ _ _ _ close _ _ =>
      have hwf := enqueue_wellFormed hf (queuedPairs orbit d s t)
        (queuedPairs_rooted hf.idempotent)
      have hlen := close.edge_length
      have hc := close.counted.retired_cost hwf
      simpa only [hlen] using hc
  | outgoing => simp [noClosure, Counters.primitiveSteps]

theorem CountedUpdate.query_le {P : Label → Equiv.Perm Q} {orbit : Q → I}
    {d d' : Data Q I Label} {p p' : Q → Q} {s t : Q} {pairs : List (Q × Q)}
    {visits pops : ℕ} {w : Work} (h : CountedUpdate P orbit d p s t d' p' pairs visits pops w) :
    w.queryCalls ≤ 2 * Fintype.card Q := by
  cases h with
  | internal _ sweep first second _ _ _ =>
      exact QueryAccounting.external_pair_cost first second
  | outgoing _ query _ =>
      exact (QueryAccounting.find_cost_le_n query).trans (by omega)

theorem CountedUpdate.retirement {P : Label → Equiv.Perm Q} {orbit : Q → I}
    {d d' : Data Q I Label} {p p' : Q → Q} {s t : Q} {pairs : List (Q × Q)}
    {visits pops : ℕ} {w : Work} (h : CountedUpdate P orbit d p s t d' p' pairs visits pops w) :
    w.closure.retired + (roots d'.fold.root).card = (roots d.fold.root).card := by
  cases h with
  | internal _ _ _ _ close _ _ => exact close.counted.retirement
  | outgoing => simp [noClosure, installed]

theorem CountedUpdate.input_eq {P : Label → Equiv.Perm Q} {orbit : Q → I}
    {d d' : Data Q I Label} {p p' : Q → Q} {s t : Q} {pairs : List (Q × Q)}
    {visits pops : ℕ} {w : Work} (h : CountedUpdate P orbit d p s t d' p' pairs visits pops w) :
    w.inputPairs = closureInputs orbit d s t := by
  classical
  cases h with
  | internal inside => simp only [closureInputs, ite_eq_left inside]
  | outgoing outside => simp only [closureInputs, ite_eq_right outside]

theorem CountedUpdate.sweep_paid {P : Label → Equiv.Perm Q} {orbit : Q → I}
    {d d' : Data Q I Label} {p p' : Q → Q} {s t : Q} {pairs : List (Q × Q)}
    {visits pops : ℕ} {w : Work} (h : CountedUpdate P orbit d p s t d' p' pairs visits pops w) :
    w.sweepCalls ≤ 3 * Fintype.card Q * Kmergers orbit d s t := by
  classical
  cases h with
  | internal _ sweep _ _ _ _ _ =>
      by_cases hs : NeedsSweep orbit d s t
      · have hc := sweep.cost_le
        change ¬ Internal d.K orbit s t ∧ Internal (nextK orbit d s t) orbit s t at hs
        simpa only [Kmergers, ite_eq_left hs, Nat.mul_one] using hc
      · have hc := sweep.zero_of_not_needed hs
        change ¬ (¬ Internal d.K orbit s t ∧ Internal (nextK orbit d s t) orbit s t) at hs
        simp only [Kmergers, ite_eq_right hs, Nat.mul_zero]
        exact hc.le
  | outgoing outside =>
      exact Nat.zero_le _

variable [Group Γ] [MulAction Γ Q]

theorem CountedUpdate.internal_query_paid {P : Label → Equiv.Perm Q} {orbit : Q → I}
    {anchor : I → Q} {d d' : Data Q I Label} {p p' : Q → Q} {s t : Q}
    {pairs : List (Q × Q)} {visits pops : ℕ} {w : Work}
    (h : CountedUpdate P orbit d p s t d' p' pairs visits pops w)
    (old : Invariant (Γ := Γ) P orbit d) (next : Invariant (Γ := Γ) P orbit d')
    (htrans : ∀ x y, orbit x = orbit y → ∃ g : Γ, g • x = y)
    (horbit : ∀ (g : Γ) x, orbit (g • x) = orbit x)
    (hanchor : ∀ i, orbit (anchor i) = i)
    (hR : Representative.RootMap p d.fold.root)
    (hint : Internal d.K orbit s t) (hout : t ∉ component (graph d) s) :
    w.queryCalls + 2 * QueryAccounting.orbitPotential (reference (Γ := Γ) d) orbit anchor ≤
      2 * QueryAccounting.orbitPotential (reference (Γ := Γ) d') orbit anchor := by
  have hupdate := h.forget
  have hG := imageGraph_invariant (Γ := Γ) (selectedGraph d)
  have hH := imageGraph_invariant (Γ := Γ) (selectedGraph d')
  have hle : GraphExtends (reference (Γ := Γ) d) (reference (Γ := Γ) d') := by
    rw [hupdate.reference]
    exact addImages_extends _ s t
  have hs : s ∈ OrbitRegion (reference (Γ := Γ) d) orbit (orbit s) :=
    mem_orbitRegion.mpr (mem_component_self _ _)
  have ht : t ∈ OrbitRegion (reference (Γ := Γ) d) orbit (orbit s) :=
    mem_orbitRegion.mpr (mem_component.mpr
      ⟨(old.quotient_paths _ _).mp hint.1, (old.quotient_paths _ _).mp hint.2⟩)
  have hnewInside : Internal d'.K orbit s t := by
    rw [hupdate.shape.2.2, nextK_of_internal hint]
    exact hint
  have hmerge : componentSetoid (reference (Γ := Γ) d') s t :=
    internal_path_component (fiberSymmetric_of_action htrans horbit hH) next.quotient_paths
      (path_of_edge_paths next.edge_paths (hupdate.current_path next)) hnewInside
  have hdistinct : ¬ componentSetoid (reference (Γ := Γ) d) s t := by
    intro hrel
    rw [← old.components] at hrel
    exact hout (mem_component.mpr hrel)
  cases h with
  | internal _ sweep first second _ _ _ =>
      exact QueryAccounting.internal_pair_amortized htrans horbit hG hH hle hs ht hanchor
        hmerge hdistinct first second (sweep.rootMap hR) old.classes_reference
  | outgoing outside _ _ =>
      exact False.elim (outside (by rwa [nextK_of_internal hint]))

/-- Uniform charge for every update: internal queries consume orbit growth;
updates across old K components pay at most two full-state queries. -/
theorem CountedUpdate.query_paid {P : Label → Equiv.Perm Q} {orbit : Q → I}
    {anchor : I → Q} {d d' : Data Q I Label} {p p' : Q → Q} {s t : Q}
    {pairs : List (Q × Q)} {visits pops : ℕ} {w : Work}
    (h : CountedUpdate P orbit d p s t d' p' pairs visits pops w)
    (old : Invariant (Γ := Γ) P orbit d) (next : Invariant (Γ := Γ) P orbit d')
    (htrans : ∀ x y, orbit x = orbit y → ∃ g : Γ, g • x = y)
    (horbit : ∀ (g : Γ) x, orbit (g • x) = orbit x)
    (hanchor : ∀ i, orbit (anchor i) = i)
    (hR : Representative.RootMap p d.fold.root)
    (hout : t ∉ component (graph d) s) :
    w.queryCalls + 2 * QueryAccounting.orbitPotential (reference (Γ := Γ) d) orbit anchor ≤
      2 * QueryAccounting.orbitPotential (reference (Γ := Γ) d') orbit anchor +
        2 * Fintype.card Q * Kinsertions orbit d s t := by
  classical
  by_cases hint : Internal d.K orbit s t
  · simpa only [Kinsertions, ite_eq_left hint, Nat.mul_zero, add_zero] using
      h.internal_query_paid old next htrans horbit hanchor hR hint hout
  · have hc := h.query_le
    have hle : GraphExtends (reference (Γ := Γ) d) (reference (Γ := Γ) d') := by
      rw [h.forget.reference]
      exact addImages_extends _ s t
    have hp := QueryAccounting.orbitPotential_mono hle orbit anchor
    simp only [Kinsertions, ite_eq_right hint, Nat.mul_one]
    omega

end CompleteReachability.ComponentCosted
