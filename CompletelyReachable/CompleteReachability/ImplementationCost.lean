import CompleteReachability.MaintenanceRun
import CompleteReachability.OrbitCount

/-!
# Linear operation bound for the concrete implementation

`primitiveCharge c` is a conservative word-RAM envelope for the actual
instrumented recognition run. The multiplier eight covers the fixed number
of reads, writes, comparisons, and loop operations per counted event.
`closureWork` already expands component search, slot work, record detach and
reinsert, generated equalities, and emitted star-edge writes. The other terms
name parent recursion/sweeps, queued inputs, outgoing traversal, graph-pair
installation, full scans, scheduler events, and complete letter passes.

Preprocessing is charged by sixteen passes over sigma*n table cells, covering
bucket headers/nodes, classification, choices, and graph/slot/reached arrays,
and by n+p*n orbit-graph
vertices/edges. The last component/certificate pass uses n+m. A standard SCC
routine with cost at most c*(vertices+stored edge occurrences) contributes
`c*SCCUnits`. This is the explicit library-primitive contract; no SCC
implementation or machine-clock timing is asserted here.

Every maintenance and scheduler quantity in the envelope is obtained from
the concrete runs. In particular, none of the amortized upper bounds occurs
as a premise of either run relation.
-/

namespace CompleteReachability
namespace ImplementationCost

open RecognitionImplementation

noncomputable section

universe u v
variable {Q : Type u} {Alphabet : Type v}
variable [Fintype Q] [DecidableEq Q] [Nonempty Q]
variable [Fintype Alphabet] [DecidableEq Alphabet]

abbrev permutationCount (A : Automaton Q Alphabet) : ℕ :=
  Fintype.card (PermutationAction.Label A)

abbrev orbitCount (A : Automaton Q Alphabet) : ℕ :=
  Fintype.card (PermutationAction.OrbitIndex A)

omit [Nonempty Q] [DecidableEq Alphabet] in
theorem permutationCount_eq (A : Automaton Q Alphabet) :
    permutationCount A = (DraftV30.permutationLetters A).card := by
  classical
  simp only [permutationCount,PermutationAction.Label,DraftV30.permutationLetters]
  exact Fintype.card_subtype _

omit [DecidableEq Alphabet] in
theorem passing_dimensions {A : Automaton Q Alphabet}
    (hpass : DraftV30.OrbitTest A (PermutationAction.orbit A)) :
    permutationCount A + orbitCount A ≤ Fintype.card Alphabet ∧
    1 ≤ orbitCount A ∧ orbitCount A ≤ Fintype.card Q ∧
    permutationCount A + 1 ≤ Fintype.card Alphabet ∧
    Fintype.card Q ≤ Fintype.card Alphabet * Fintype.card Q := by
  have hsum := DraftV30.permutation_count_add_orbit_count_le hpass
  rw [← permutationCount_eq A] at hsum
  change permutationCount A + orbitCount A ≤ Fintype.card Alphabet at hsum
  have hrn : orbitCount A ≤ Fintype.card Q := PermutationAction.orbit_count_le_states A
  have hrpos : 0 < orbitCount A := by
    apply Fintype.card_pos_iff.mpr
    exact ⟨PermutationAction.orbit A (Classical.choice ‹Nonempty Q›)⟩
  have hsig : 1 ≤ Fintype.card Alphabet := by omega
  exact ⟨hsum,hrpos,hrn,by omega,by simpa using Nat.mul_le_mul_right (Fintype.card Q) hsig⟩

/-- The sharper occurrence/input counts stated in the paper follow directly
from the nonempty final SCC/sink and root families. -/
theorem sharp_counts {A : Automaton Q Alphabet} {d : Data A} {parent : Q → Q}
    {total : MaintenanceRun.Totals} (h : MaintenanceRun.Run A d parent total) :
    d.edges.length ≤ 3*(Fintype.card Q-1) ∧
    total.updates ≤ 2*(Fintype.card Q-1) ∧
    total.inputs ≤ 5*(Fintype.card Q-1) ∧
    total.retired ≤ Fintype.card Q-1 ∧
    total.outgoingVisits ≤ Fintype.card Q-1 := by
  have hc := SparseAccounting.components_card_pos (ComponentMaintenance.graph d)
  have hs : 0 < (sinks (ComponentMaintenance.graph d)).card :=
    SparseAccounting.sinks_card_pos _
  have hg := h.graph_accounting
  have hi := h.input_accounting
  have hret := h.retirement_accounting
  rw [h.invariants.1.roots_card] at hret
  simp only [graphPotential] at hg
  omega

/-- The quotient graph also retains at least one SCC and one sink, giving
the paper's sharper bounds rather than only their asymptotic versions. -/
theorem sharp_quotient_counts {A : Automaton Q Alphabet} {d : Data A} {parent : Q → Q}
    {total : MaintenanceRun.Totals} (h : MaintenanceRun.Run A d parent total) :
    total.Kinsertions ≤ 2*(orbitCount A-1) ∧ total.Kmergers ≤ orbitCount A-1 := by
  classical
  let i := PermutationAction.orbit A (Classical.choice ‹Nonempty Q›)
  let : Nonempty (PermutationAction.OrbitIndex A) := ⟨i⟩
  have hc := SparseAccounting.components_card_pos d.K
  have hs : 0 < (sinks d.K).card := SparseAccounting.sinks_card_pos _
  have hq := h.quotient_accounting
  simp only [graphPotential] at hq
  change total.Kinsertions ≤ 2*(Fintype.card (PermutationAction.OrbitIndex A)-1) ∧
    total.Kmergers ≤ Fintype.card (PermutationAction.OrbitIndex A)-1
  omega

structure MaintenanceBounds (A : Automaton Q Alphabet) (total : MaintenanceRun.Totals) : Prop where
  closure : total.closureWork ≤ 95*Fintype.card Alphabet*Fintype.card Q
  sweeps : total.sweeps ≤ 3*Fintype.card Alphabet*Fintype.card Q
  queries : total.queries ≤ 6*Fintype.card Alphabet*Fintype.card Q
  inputs : total.inputs ≤ 5*Fintype.card Alphabet*Fintype.card Q
  outgoing : (permutationCount A+1)*total.outgoingVisits ≤ Fintype.card Alphabet*Fintype.card Q
  pops : total.outgoingPops ≤ 3*Fintype.card Alphabet*Fintype.card Q
  updates : total.updates ≤ 2*Fintype.card Alphabet*Fintype.card Q
  Kscan : total.Kscan ≤ 6*Fintype.card Alphabet*Fintype.card Q
  Gscan : total.Gscan ≤ 4*Fintype.card Alphabet*Fintype.card Q

theorem maintenance_bounds {A : Automaton Q Alphabet} {d : Data A} {parent : Q → Q}
    {total : MaintenanceRun.Totals} (h : MaintenanceRun.Run A d parent total)
    (hpass : DraftV30.OrbitTest A (PermutationAction.orbit A)) : MaintenanceBounds A total := by
  obtain ⟨hpr,hrpos,hrn,hp1,hnσ⟩ := passing_dimensions hpass
  obtain ⟨hedges,hu,hi,hret,hv⟩ := sharp_counts h
  have hup : total.updates ≤ 2*Fintype.card Q := by omega
  have hin : total.inputs ≤ 5*Fintype.card Q := by omega
  have hretN : total.retired ≤ Fintype.card Q := by omega
  have hvN : total.outgoingVisits ≤ Fintype.card Q := by omega
  have hpσ : permutationCount A ≤ Fintype.card Alphabet := by omega
  have hrσ : orbitCount A ≤ Fintype.card Alphabet := by omega
  have hkin := h.quotient_accounting.1
  have hmer := h.quotient_accounting.2
  change total.Kinsertions + graphPotential d.K ≤ 2*orbitCount A at hkin
  change total.Kmergers + (components d.K).card ≤ orbitCount A at hmer
  have hki : total.Kinsertions ≤ 2*orbitCount A := by omega
  have hkm : total.Kmergers ≤ orbitCount A := by omega
  have hrσn := Nat.mul_le_mul_right (Fintype.card Q) hrσ
  have hc := h.work_accounting.1
  have hs := h.work_accounting.2
  have hq := h.query_accounting
  have hpot := QueryAccounting.orbitPotential_le (Reference d)
    (PermutationAction.orbit A) (PermutationAction.anchor A)
  have hpop := h.graph_accounting.2.2.1
  have hscan := h.scan_accounting
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have hm := Nat.mul_le_mul_left (80*(permutationCount A+1)) hretN
    have hp := Nat.mul_le_mul_right (Fintype.card Q) hp1
    nlinarith only [hc,hm,hp,hin,hnσ]
  · have hm := Nat.mul_le_mul_left (3*Fintype.card Q) hkm
    nlinarith only [hs,hm,hrσn]
  · have hm := Nat.mul_le_mul_left (2*Fintype.card Q) hki
    nlinarith only [hq,hpot,hm,hrσn,hnσ]
  · nlinarith only [hin,hnσ]
  · exact Nat.mul_le_mul hp1 hvN
  · have hm := Nat.mul_le_mul hpσ hvN
    nlinarith only [hpop,hm,hup,hnσ]
  · nlinarith only [hup,hnσ]
  · have hm := Nat.mul_le_mul hki (show orbitCount A+total.Kinsertions ≤ 3*orbitCount A by omega)
    have hrr := Nat.mul_le_mul_left (orbitCount A) hrn
    nlinarith only [hscan.1,hm,hrr,hrσn]
  · have hm := Nat.mul_le_mul_left (4*Fintype.card Q) hkm
    nlinarith only [hscan.2,hm,hrσn]

def schedulerUnits (A : Automaton Q Alphabet) (ledger : Alphabet → SchedulerImplementation.Ledger) : ℕ :=
  ∑ a ∈ singulars A, (ledger a).work

def orbitUnits (A : Automaton Q Alphabet) : ℕ :=
  Fintype.card Q + permutationCount A*Fintype.card Q

def finalUnits {A : Automaton Q Alphabet} (d : Data A) : ℕ :=
  Fintype.card Q + d.edges.length

def SCCUnits (A : Automaton Q Alphabet) (d : Data A) (total : MaintenanceRun.Totals) : ℕ :=
  orbitUnits A + total.Kscan + finalUnits d

/-- Each summand is either an actual trace counter or one complete input,
orbit, letter-pass, or final-output scan of its documented size. -/
def nonSCCUnits (A : Automaton Q Alphabet) (d : Data A)
    (ledger : Alphabet → SchedulerImplementation.Ledger) (total : MaintenanceRun.Totals) : ℕ :=
  16*Fintype.card Alphabet*Fintype.card Q + orbitUnits A +
  total.closureWork + total.sweeps + total.queries + total.inputs +
  (permutationCount A+1)*total.outgoingVisits + total.outgoingPops +
  d.edges.length + total.Gscan + total.Kscan + total.updates +
  schedulerUnits A ledger + (singulars A).card*(total.updates+1) +
  finalUnits d + Fintype.card Q

def primitiveCharge (c : ℕ) (A : Automaton Q Alphabet) (d : Data A)
    (ledger : Alphabet → SchedulerImplementation.Ledger) (total : MaintenanceRun.Totals) : ℕ :=
  8*nonSCCUnits A d ledger total + c*SCCUnits A d total

/-- The only external timing contract: an SCC call is linear in its explicit
vertex and stored-adjacency counts. -/
def SCCPrimitiveContract (c : ℕ) (cost : ℕ → ℕ → ℕ) : Prop :=
  ∀ vertices edges, cost vertices edges ≤ c*(vertices+edges)

theorem scc_trace_cost {c : ℕ} {cost : ℕ → ℕ → ℕ}
    (h : SCCPrimitiveContract c cost) (calls : List (ℕ × ℕ)) :
    (calls.map (fun p => cost p.1 p.2)).sum ≤
      c*(calls.map (fun p => p.1+p.2)).sum := by
  induction calls with
  | nil => simp
  | cons p rest ih =>
      have hp := h p.1 p.2
      simp only [Nat.mul_add] at hp
      simp only [List.map_cons,List.sum_cons,Nat.mul_add]
      omega

theorem scheduler_bound {A : Automaton Q Alphabet} {pick dup : Alphabet → Q}
    {d : Data A} {rows : Alphabet → SchedulerImplementation.Row Q}
    {updates visits pops : ℕ} {ledger : Alphabet → SchedulerImplementation.Ledger}
    (h : RecognitionImplementation.Run A pick dup d rows updates ledger visits pops) :
    schedulerUnits A ledger ≤ 25*Fintype.card Alphabet*Fintype.card Q := by
  obtain ⟨parent,total,hm,_⟩ := MaintenanceRun.realize_recognition h
  have hedge : d.edges.length ≤ 3*Fintype.card Q := by
    have he := (sharp_counts hm).1
    omega
  have hwork := h.linear_scheduler_bound
  have hk : (singulars A).card ≤ Fintype.card Alphabet := Finset.card_le_univ _
  have hm := Nat.mul_le_mul hk
    (show 4*Fintype.card Q+7*d.edges.length ≤ 25*Fintype.card Q by omega)
  change (∑ a ∈ singulars A, (ledger a).work) ≤ _
  nlinarith only [hwork,hm]

theorem SCCUnits_bound {A : Automaton Q Alphabet} {d : Data A} {parent : Q → Q}
    {total : MaintenanceRun.Totals} (h : MaintenanceRun.Run A d parent total)
    (hpass : DraftV30.OrbitTest A (PermutationAction.orbit A)) :
    SCCUnits A d total ≤ 11*Fintype.card Alphabet*Fintype.card Q := by
  have hb := maintenance_bounds h hpass
  have hp := (passing_dimensions hpass).2.2.2.1
  have hnσ := (passing_dimensions hpass).2.2.2.2
  have horbit : orbitUnits A ≤ Fintype.card Alphabet*Fintype.card Q := by
    have hm := Nat.mul_le_mul_right (Fintype.card Q) hp
    dsimp [orbitUnits]
    nlinarith only [hm]
  have hedge : d.edges.length ≤ 3*Fintype.card Q := by
    have he := (sharp_counts h).1
    omega
  have hfinal : finalUnits d ≤ 4*Fintype.card Alphabet*Fintype.card Q := by
    dsimp [finalUnits]
    nlinarith only [hedge,hnσ]
  have hk := hb.Kscan
  unfold SCCUnits
  simp only [Nat.mul_assoc] at hk hfinal ⊢
  omega

theorem combined_units {A : Automaton Q Alphabet} {pick dup : Alphabet → Q}
    {d : Data A} {rows : Alphabet → SchedulerImplementation.Row Q}
    {updates visits pops : ℕ} {ledger : Alphabet → SchedulerImplementation.Ledger}
    (hrun : RecognitionImplementation.Run A pick dup d rows updates ledger visits pops)
    {parent : Q → Q} {total : MaintenanceRun.Totals} (hm : MaintenanceRun.Run A d parent total)
    (hpass : DraftV30.OrbitTest A (PermutationAction.orbit A)) :
    nonSCCUnits A d ledger total ≤ 180*Fintype.card Alphabet*Fintype.card Q ∧
    SCCUnits A d total ≤ 11*Fintype.card Alphabet*Fintype.card Q := by
  obtain ⟨hpr,hrpos,hrn,hp1,hnσ⟩ := passing_dimensions hpass
  have hb := maintenance_bounds hm hpass
  have hedge : d.edges.length ≤ 3*Fintype.card Q := by
    have h := (sharp_counts hm).1
    omega
  have hk : (singulars A).card ≤ Fintype.card Alphabet := Finset.card_le_univ _
  have hscheduler := scheduler_bound hrun
  have hpassCount : (singulars A).card*(total.updates+1) ≤
      2*Fintype.card Alphabet*Fintype.card Q := by
    have hup := (sharp_counts hm).2.1
    have hm := Nat.mul_le_mul hk (show total.updates+1 ≤ 2*Fintype.card Q by omega)
    nlinarith only [hm]
  have horbit : orbitUnits A ≤ Fintype.card Alphabet*Fintype.card Q := by
    have hm := Nat.mul_le_mul_right (Fintype.card Q) hp1
    dsimp [orbitUnits]
    nlinarith only [hm]
  have hfinal : finalUnits d ≤ 4*Fintype.card Alphabet*Fintype.card Q := by
    dsimp [finalUnits]
    nlinarith only [hedge,hnσ]
  have hedgeσ : d.edges.length ≤ 3*Fintype.card Alphabet*Fintype.card Q := by
    nlinarith only [hedge,hnσ]
  constructor
  · unfold nonSCCUnits
    have h₁ := hb.closure
    have h₂ := hb.sweeps
    have h₃ := hb.queries
    have h₄ := hb.inputs
    have h₅ := hb.outgoing
    have h₆ := hb.pops
    have h₇ := hb.updates
    have h₈ := hb.Kscan
    have h₉ := hb.Gscan
    simp only [Nat.mul_assoc] at hscheduler hpassCount hfinal hedgeσ h₁ h₂ h₃ h₄ h₆ h₇ h₈ h₉ ⊢
    omega
  · exact SCCUnits_bound hm hpass

/-- The time envelope applies to the supplied maintenance realization; no
second choice of a realization is needed when combining time and space. -/
theorem primitiveCharge_bound {A : Automaton Q Alphabet} {pick dup : Alphabet → Q}
    {d : Data A} {rows : Alphabet → SchedulerImplementation.Row Q}
    {updates visits pops : ℕ} {ledger : Alphabet → SchedulerImplementation.Ledger}
    (h : RecognitionImplementation.Run A pick dup d rows updates ledger visits pops)
    {parent : Q → Q} {total : MaintenanceRun.Totals} (hm : MaintenanceRun.Run A d parent total)
    (hpass : DraftV30.OrbitTest A (PermutationAction.orbit A)) (c : ℕ) :
    primitiveCharge c A d ledger total ≤ 2048*(c+1)*Fintype.card Alphabet*Fintype.card Q := by
  obtain ⟨hnon,hscc⟩ := combined_units h hm hpass
  have hc := Nat.mul_le_mul_left c hscc
  unfold primitiveCharge
  nlinarith only [hnon,hc,Nat.zero_le (c*Fintype.card Alphabet*Fintype.card Q)]

/-- Every actual passed-test recognition trace has a concrete parent/closure
realization whose conservative RAM envelope is bounded by the advertised
linear input size. The SCC multiplier is kept explicit. -/
theorem recognition_time_bound {A : Automaton Q Alphabet} {pick dup : Alphabet → Q}
    {d : Data A} {rows : Alphabet → SchedulerImplementation.Row Q}
    {updates visits pops : ℕ} {ledger : Alphabet → SchedulerImplementation.Ledger}
    (h : RecognitionImplementation.Run A pick dup d rows updates ledger visits pops)
    (hpass : DraftV30.OrbitTest A (PermutationAction.orbit A)) (c : ℕ) :
    ∃ parent total, MaintenanceRun.Run A d parent total ∧ total.updates = updates ∧
      total.outgoingVisits = visits ∧ total.outgoingPops = pops ∧
      primitiveCharge c A d ledger total ≤ 2048*(c+1)*Fintype.card Alphabet*Fintype.card Q := by
  obtain ⟨parent,total,hm,hu,hv,hp⟩ := MaintenanceRun.realize_recognition h
  exact ⟨parent,total,hm,hu,hv,hp,primitiveCharge_bound h hm hpass c⟩

end
end ImplementationCost
end CompleteReachability
