import CompleteReachability.ImplementationCost
import CompleteReachability.SpaceAllocation

/-!
# Linear word-space bound

The inventory deliberately retains every allocated Ready and closure node,
including freed ones. It bounds every prefix by the final allocation count.
Only one scheduler row runs at a time; its live task stack is bounded by
`Execution.live_tasks_bound`. A parent-query stack has at most n frames.

`fixedWords` reserves Out/In, inverse tables and Reached, eight state arrays,
six per-letter fields, four orbit arrays, and three words per stored K edge.
The dynamic inventory adds three words per closure/Ready/Outgoing node, six
per graph-pair occurrence, four per scheduler task, and three per Find frame.
The SCC workspace contract is linear in vertices plus stored adjacency
entries. Its *total* call volume is used here, conservatively bounding peak
workspace without assuming that old SCC scratch is reused.

This is the draft's mutable array/list RAM representation, not the space
usage of Lean's noncomputable specification objects or proof terms.
-/

namespace CompleteReachability
namespace SpaceUpper

open RecognitionImplementation ImplementationCost

noncomputable section

universe u v
variable {Q : Type u} {Alphabet : Type v}
variable [Fintype Q] [DecidableEq Q] [Nonempty Q]
variable [Fintype Alphabet] [DecidableEq Alphabet]

def fixedWords (A : Automaton Q Alphabet) (total : MaintenanceRun.Totals) : ℕ :=
  2*permutationCount A*Fintype.card Q + 4*Fintype.card Alphabet*Fintype.card Q +
  8*Fintype.card Q + 6*Fintype.card Alphabet + 4*orbitCount A + 3*total.Kinsertions

def readyNodes (A : Automaton Q Alphabet) (ledger : Alphabet → SchedulerImplementation.Ledger) : ℕ :=
  ∑ a ∈ singulars A, (1 + (ledger a).pushes)

def workingWords (c : ℕ) (A : Automaton Q Alphabet) (d : Data A)
    (ledger : Alphabet → SchedulerImplementation.Ledger) (total : MaintenanceRun.Totals)
    (closureAllocations : ℕ) : ℕ :=
  fixedWords A total + 3*closureAllocations + 3*readyNodes A ledger +
  6*d.edges.length + 3*total.outgoingPops +
  4*(Fintype.card Q+1+4*d.edges.length) + 3*Fintype.card Q + c*SCCUnits A d total

/-- An explicit contract for the standard SCC routine's temporary words. -/
def SCCSpaceContract (c : ℕ) (words : ℕ → ℕ → ℕ) : Prop :=
  ∀ vertices edges, words vertices edges ≤ c*(vertices+edges)

theorem fixedWords_bound {A : Automaton Q Alphabet} {d : Data A} {parent : Q → Q}
    {total : MaintenanceRun.Totals} (h : MaintenanceRun.Run A d parent total)
    (hpass : DraftV30.OrbitTest A (PermutationAction.orbit A)) :
    fixedWords A total ≤ 32*Fintype.card Alphabet*Fintype.card Q := by
  obtain ⟨hpr,_,hrn,_,hnσ⟩ := passing_dimensions hpass
  have hn : 1 ≤ Fintype.card Q := Fintype.card_pos_iff.mpr ‹Nonempty Q›
  have hsσ := Nat.mul_le_mul_left (Fintype.card Alphabet) hn
  have hpσ : permutationCount A ≤ Fintype.card Alphabet := by omega
  have hpn := Nat.mul_le_mul_right (Fintype.card Q) hpσ
  have hk := h.quotient_accounting.1
  unfold fixedWords
  nlinarith only [hpr,hrn,hnσ,hsσ,hpn,hk]

theorem workingWords_bound {A : Automaton Q Alphabet} {pick dup : Alphabet → Q}
    {d : Data A} {rows : Alphabet → SchedulerImplementation.Row Q}
    {updates visits pops : ℕ} {ledger : Alphabet → SchedulerImplementation.Ledger}
    (hr : RecognitionImplementation.Run A pick dup d rows updates ledger visits pops)
    {parent : Q → Q} {total : MaintenanceRun.Totals} {nodes : ℕ}
    (ha : SpaceAllocation.Run A d parent total nodes) (_hu : total.updates = updates)
    (hpass : DraftV30.OrbitTest A (PermutationAction.orbit A)) (c : ℕ) :
    workingWords c A d ledger total nodes ≤
      512*(c+1)*Fintype.card Alphabet*Fintype.card Q := by
  have hm := ha.maintenance
  have hfixed := fixedWords_bound hm hpass
  have hb := maintenance_bounds hm hpass
  have hnσ := (passing_dimensions hpass).2.2.2.2
  have hn : 1 ≤ Fintype.card Q := Fintype.card_pos_iff.mpr ‹Nonempty Q›
  have hedge : d.edges.length ≤ 3*Fintype.card Q := by
    have h := (sharp_counts hm).1
    omega
  have hready := hr.scheduler_bounds.2.2.1
  have hletters : (singulars A).card ≤ Fintype.card Alphabet := Finset.card_le_univ _
  have hready' : readyNodes A ledger ≤ 7*Fintype.card Alphabet*Fintype.card Q := by
    have hmul := Nat.mul_le_mul hletters
      (show 1+2*d.edges.length ≤ 7*Fintype.card Q by omega)
    change (∑ a ∈ singulars A, (1+(ledger a).pushes)) ≤ _
    nlinarith only [hready,hmul]
  have hnodes := ha.paid.trans hb.closure
  have hpops := hb.pops
  have hscc := Nat.mul_le_mul_left c (SCCUnits_bound hm hpass)
  have htask : Fintype.card Q+1+4*d.edges.length ≤ 14*Fintype.card Q := by omega
  unfold workingWords
  nlinarith only [hfixed,hready',hnodes,hpops,hscc,htask,hnσ,hedge,
    Nat.zero_le (c*Fintype.card Alphabet*Fintype.card Q)]

/-- Every passed-test operational recognition run admits a concrete allocation
trace with the linear working-word bound. -/
theorem recognition_space_bound {A : Automaton Q Alphabet} {pick dup : Alphabet → Q}
    {d : Data A} {rows : Alphabet → SchedulerImplementation.Row Q}
    {updates visits pops : ℕ} {ledger : Alphabet → SchedulerImplementation.Ledger}
    (h : RecognitionImplementation.Run A pick dup d rows updates ledger visits pops)
    (hpass : DraftV30.OrbitTest A (PermutationAction.orbit A)) (c : ℕ) :
    ∃ parent total nodes, SpaceAllocation.Run A d parent total nodes ∧
      total.updates = updates ∧ total.outgoingVisits = visits ∧ total.outgoingPops = pops ∧
      workingWords c A d ledger total nodes ≤
        512*(c+1)*Fintype.card Alphabet*Fintype.card Q := by
  obtain ⟨parent,total,hm,hu,hv,hp⟩ := MaintenanceRun.realize_recognition h
  obtain ⟨nodes,hnodes⟩ := SpaceAllocation.realize hm
  exact ⟨parent,total,nodes,hnodes,hu,hv,hp,workingWords_bound h hnodes hu hpass c⟩

end
end SpaceUpper
end CompleteReachability
