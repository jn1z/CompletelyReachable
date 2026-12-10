import CompleteReachability.VerificationSCC
import CompleteReachability.SCCCalls
import CompleteReachability.SCCExecution

/-!
# Complete recognition with proved SCC executions

Every SCC invocation below has the concrete implementation's execution
witness, returned arrays/lists, and measured RAM resources.  The `K` inputs
are the actual stored graph snapshots recorded by `SCCCalls.Run`.  The final
output is obtained by running the verified minimum-list scan on the concrete
SCC output.  The old abstract execution is used only as a refinement target;
no SCC correctness or resource contract is a hypothesis of the final theorem.
-/

namespace CompleteReachability.Verification

open RecognitionImplementation ImplementationCost SpaceUpper

noncomputable section

universe u v w

section Calls

variable {R : Type w} [Fintype R] [DecidableEq R]

def inputVolume (graphs : List (List (R × R))) : ℕ :=
  (graphs.map (fun edges => Fintype.card R + edges.length)).sum

/-- Actual executions of a list of concrete SCC input graphs. -/
inductive SCCRuns : List (List (R × R)) → List (SCCIntegration.Result R) → ℕ → ℕ → Prop
  | nil : SCCRuns [] [] 0 0
  | cons {edges graphs result results time words restTime restWords}
      (head : SCCResources.Execution edges result time words)
      (tail : SCCRuns graphs results restTime restWords) :
      SCCRuns (edges :: graphs) (result :: results) (time + restTime) (words + restWords)

theorem SCCRuns.bounds {graphs : List (List (R × R))}
    {results : List (SCCIntegration.Result R)} {time words : ℕ}
    (h : SCCRuns graphs results time words) :
    time ≤ 1024 * inputVolume graphs ∧ words ≤ 1024 * inputVolume graphs := by
  induction h with
  | nil => simp [inputVolume]
  | @cons edges graphs result results time words restTime restWords head tail ih =>
      have hh := head.bounds
      simp only [inputVolume, List.map_cons, List.sum_cons] at *
      omega

/-- Exact owner/sink semantics for each returned result on its corresponding
stored graph.  The resource bound here is only the counted output wrapper;
the complete call's resources are proved separately by `SCCRuns.bounds`. -/
def CallInterface (edges : List (R × R)) (result : SCCIntegration.Result R) : Prop :=
  ComponentMaintenance.KStorage.ComponentsContract 5 edges
    result.owner result.sink result.work ∧
    ComponentOutput.SinkLists (SCCIntegration.edgeGraph edges) result.lists

theorem SCCRuns.interfaces {graphs : List (List (R × R))}
    {results : List (SCCIntegration.Result R)} {time words : ℕ}
    (h : SCCRuns graphs results time words) : List.Forall₂ CallInterface graphs results := by
  induction h with
  | nil => exact .nil
  | cons head _ ih => exact .cons ⟨head.componentsContract,head.sinkLists⟩ ih

structure SCCInvocation (edges : List (R × R)) where
  result : SCCIntegration.Result R
  time : ℕ
  words : ℕ
  run : SCCResources.Execution edges result time words

theorem invocation_exists (edges : List (R × R)) : Nonempty (SCCInvocation edges) := by
  obtain ⟨result,time,words,run⟩ := SCCResources.exists_execution edges
  exact ⟨⟨result,time,words,run⟩⟩

structure SCCBatch (graphs : List (List (R × R))) where
  results : List (SCCIntegration.Result R)
  time : ℕ
  words : ℕ
  runs : SCCRuns graphs results time words

theorem batch_exists (graphs : List (List (R × R))) : Nonempty (SCCBatch graphs) := by
  induction graphs with
  | nil => exact ⟨⟨[],0,0,.nil⟩⟩
  | cons edges graphs ih =>
      obtain ⟨head⟩ := invocation_exists edges
      obtain ⟨tail⟩ := ih
      exact ⟨⟨head.result :: tail.results,head.time + tail.time,head.words + tail.words,
        .cons head.run tail.runs⟩⟩

end Calls

variable {Q : Type u} {Alphabet : Type v}
variable [Fintype Q] [DecidableEq Q] [Fintype Alphabet] [DecidableEq Alphabet]

omit [DecidableEq Alphabet] in
theorem permutation_input_size (A : Automaton Q Alphabet) :
    Fintype.card Q + (PreprocessingOrbit.permutationEdges A).length = orbitUnits A := by
  rw [PreprocessingOrbit.permutationEdges_length]
  unfold orbitUnits permutationCount
  apply congrArg (fun k : ℕ => Fintype.card Q + k * Fintype.card Q)
  exact congrArg (@Fintype.card (PermutationAction.Label A)) (Subsingleton.elim _ _)

/-- The preliminary marking test expressed solely through the computed
component-owner table.  It tests the classes actually represented by vertices. -/
def ComputedOrbitTest (A : Automaton Q Alphabet) (owner : Q → Q) : Prop :=
  ∀ q, ∃ a e, excluded A a = {e} ∧ owner e = owner q

omit [DecidableEq Alphabet] in
theorem initial_test_iff (A : Automaton Q Alphabet)
    (call : SCCInvocation (PreprocessingOrbit.permutationEdges A)) :
    ComputedOrbitTest A call.result.owner ↔
      DraftV30.OrbitTest A (PermutationAction.orbit A) := by
  rw [DraftV30.OrbitTest, (PermutationAction.orbit_surjective A).forall]
  simp only [ComputedOrbitTest, SCCCalls.initial_indices_correct A call.run.componentsContract]

omit [DecidableEq Alphabet] in
theorem initial_failed_states (A : Automaton Q Alphabet)
    (call : SCCInvocation (PreprocessingOrbit.permutationEdges A)) (q : Q) :
    q ∈ Main.failedStates A ↔
      ¬ ∃ a e, excluded A a = {e} ∧ call.result.owner e = call.result.owner q := by
  classical
  simp only [Main.failedStates, Finset.mem_filter, Finset.mem_univ, true_and,
    SCCCalls.initial_indices_correct A call.run.componentsContract]

/-- The terminating ordinary-array/list execution proved by the recognition
development, before its SCC specifications are replaced by computed calls. -/
structure CompletedRun (A : Automaton Q Alphabet) where
  default : Q
  data : Data A
  rows : Alphabet → SchedulerImplementation.Row Q
  updates : ℕ
  ledger : Alphabet → SchedulerImplementation.Ledger
  visits : ℕ
  pops : ℕ
  parent : Q → Q
  total : MaintenanceRun.Totals
  nodes : ℕ
  passed : DraftV30.OrbitTest A (PermutationAction.orbit A)
  run : RecognitionImplementation.Run A (Preprocessing.pick A default)
    (Preprocessing.dup A default) data rows updates ledger visits pops
  halted : choice A rows (flags (Preprocessing.pick A default) data) = none
  allocation : SpaceAllocation.Run A data parent total nodes
  update_count : total.updates = updates
  visit_count : total.outgoingVisits = visits
  pop_count : total.outgoingPops = pops

def CompletedRun.abstractTime {A : Automaton Q Alphabet} (r : CompletedRun A) : ℕ :=
  primitiveCharge 1024 A r.data r.ledger r.total

def CompletedRun.abstractWords {A : Automaton Q Alphabet} (r : CompletedRun A) : ℕ :=
  workingWords 1024 A r.data r.ledger r.total r.nodes

theorem CompletedRun.execution {A : Automaton Q Alphabet} (r : CompletedRun A) :
    Execution A 1024 (Main.terminalOutput (ComponentMaintenance.graph r.data))
      r.abstractTime r.abstractWords :=
  .completed r.default r.passed r.run r.halted r.allocation
    r.update_count r.visit_count r.pop_count

/-- The initial call, every actual `K` graph, and the final stored `G` graph
are all executed by the proved SCC implementation. -/
structure ActualCalls {A : Automaton Q Alphabet} (r : CompletedRun A) where
  edges : List (SCCCalls.Edge A)
  graphs : List (List (SCCCalls.Edge A))
  recorded : SCCCalls.Run A r.data r.parent r.total edges graphs
  initial : SCCInvocation (PreprocessingOrbit.permutationEdges A)
  middle : SCCBatch graphs
  final : SCCInvocation r.data.edges

theorem actual_calls_exist {A : Automaton Q Alphabet} (r : CompletedRun A) :
    Nonempty (ActualCalls r) := by
  obtain ⟨edges,graphs,recorded⟩ := SCCCalls.realize r.allocation.maintenance
  obtain ⟨initial⟩ := invocation_exists (PreprocessingOrbit.permutationEdges A)
  obtain ⟨middle⟩ := batch_exists graphs
  obtain ⟨final⟩ := invocation_exists r.data.edges
  exact ⟨⟨edges,graphs,recorded,initial,middle,final⟩⟩

def ActualCalls.time {A : Automaton Q Alphabet} {r : CompletedRun A} (calls : ActualCalls r) : ℕ :=
  calls.initial.time + calls.middle.time + calls.final.time

def ActualCalls.words {A : Automaton Q Alphabet} {r : CompletedRun A} (calls : ActualCalls r) : ℕ :=
  calls.initial.words + calls.middle.words + calls.final.words

theorem ActualCalls.bounds {A : Automaton Q Alphabet} {r : CompletedRun A}
    (calls : ActualCalls r) :
    calls.time ≤ 1024 * SCCUnits A r.data r.total ∧
      calls.words ≤ 1024 * SCCUnits A r.data r.total := by
  have hi := calls.initial.run.bounds
  have hm := calls.middle.runs.bounds
  have hf := calls.final.run.bounds
  have hv := calls.recorded.full_volume
  have hmiddle : inputVolume calls.graphs = SCCAccounting.volume (SCCCalls.sizes A calls.graphs) := by
    simp only [inputVolume, SCCAccounting.volume, SCCCalls.sizes, List.map_map, Function.comp_def]
  rw [hmiddle] at hm
  rw [permutation_input_size A] at hi
  simp only [SCCAccounting.fullCalls, SCCAccounting.volume_cons,
    SCCAccounting.volume_append, SCCAccounting.volume_nil, Nat.add_zero] at hv
  unfold ActualCalls.time ActualCalls.words
  change orbitUnits A +
    (SCCAccounting.volume (SCCCalls.sizes A calls.graphs) +
      (Fintype.card Q + r.data.edges.length)) = SCCUnits A r.data r.total at hv
  omega

def ActualCalls.output {A : Automaton Q Alphabet} {r : CompletedRun A}
    (calls : ActualCalls r) : Main.Output Q :=
  (ComponentOutput.terminal (Fintype.card Q) calls.final.result.lists).view

theorem ActualCalls.output_eq {A : Automaton Q Alphabet} {r : CompletedRun A}
    (calls : ActualCalls r) :
    calls.output = Main.terminalOutput (ComponentMaintenance.graph r.data) := by
  let : Nonempty Q := ⟨r.default⟩
  exact SCCCalls.final_output_eq r.data calls.final.run.sinkLists

/-- These are the semantic replacements for all three SCC uses.  In the
middle conjunction, `recorded` already ties every list to the exact `K`
snapshot after its insertion.  `component_eq` replaces the cycle/merger
tests and `sink_eq` replaces the scheduler flags on that same snapshot;
`SCCCalls.owner_internal_iff` and `SCCCalls.sink_flags_eq` express those
substitutions for any represented maintenance state. -/
theorem ActualCalls.interfaces_correct {A : Automaton Q Alphabet} {r : CompletedRun A}
    (calls : ActualCalls r) :
    (∀ x y, calls.initial.result.owner x = calls.initial.result.owner y ↔
      PermutationAction.orbit A x = PermutationAction.orbit A y) ∧
      ComputedOrbitTest A calls.initial.result.owner ∧
      List.Forall₂ CallInterface calls.graphs calls.middle.results ∧
      calls.output = Main.terminalOutput (ComponentMaintenance.graph r.data) :=
  ⟨SCCCalls.initial_indices_correct A calls.initial.run.componentsContract,
    (initial_test_iff A calls.initial).mpr r.passed,calls.middle.runs.interfaces,calls.output_eq⟩

def concreteTime {A : Automaton Q Alphabet} {r : CompletedRun A} (calls : ActualCalls r) : ℕ :=
  8 * nonSCCUnits A r.data r.ledger r.total + calls.time

def concreteWords {A : Automaton Q Alphabet} {r : CompletedRun A} (calls : ActualCalls r) : ℕ :=
  workingWords 0 A r.data r.ledger r.total r.nodes + calls.words

theorem ActualCalls.refines {A : Automaton Q Alphabet} {r : CompletedRun A}
    (calls : ActualCalls r) :
    concreteTime calls ≤ r.abstractTime ∧ concreteWords calls ≤ r.abstractWords := by
  have hb := calls.bounds
  unfold concreteTime concreteWords CompletedRun.abstractTime CompletedRun.abstractWords
    primitiveCharge workingWords
  simp only [Nat.zero_mul, Nat.add_zero]
  omega

def preliminaryTime (A : Automaton Q Alphabet)
    (call : SCCInvocation (PreprocessingOrbit.permutationEdges A)) : ℕ :=
  16 * Fintype.card Alphabet * Fintype.card Q + 8 * orbitUnits A + call.time + Fintype.card Q

def preliminaryWords (A : Automaton Q Alphabet)
    (call : SCCInvocation (PreprocessingOrbit.permutationEdges A)) : ℕ :=
  4 * Fintype.card Alphabet * Fintype.card Q + 8 * Fintype.card Q +
    6 * Fintype.card Alphabet + call.words

omit [DecidableEq Alphabet] in
theorem preliminary_resources (A : Automaton Q Alphabet)
    (call : SCCInvocation (PreprocessingOrbit.permutationEdges A)) :
    preliminaryTime A call ≤ screeningSteps 1024 A ∧
      preliminaryWords A call ≤ screeningWords 1024 A := by
  have hb := call.run.bounds
  rw [permutation_input_size A] at hb
  unfold preliminaryTime preliminaryWords screeningSteps screeningWords
  omega

/-- Complete operational execution with the verified SCC routine and its
actual output lists.  No constructor assumes an SCC contract or cost bound. -/
inductive ConcreteExecution (A : Automaton Q Alphabet) : Main.Output Q → ℕ → ℕ → Prop
  | early (call : SCCInvocation (PreprocessingOrbit.permutationEdges A))
      (failed : ¬ ComputedOrbitTest A call.result.owner) :
      ConcreteExecution A (Main.earlyOutput A) (preliminaryTime A call) (preliminaryWords A call)
  | completed (r : CompletedRun A) (calls : ActualCalls r) :
      ConcreteExecution A calls.output (concreteTime calls) (concreteWords calls)

theorem ConcreteExecution.refines {A : Automaton Q Alphabet} {result : Main.Output Q}
    {time words : ℕ} (h : ConcreteExecution A result time words) :
    ∃ upperTime upperWords, Execution A 1024 result upperTime upperWords ∧
      time ≤ upperTime ∧ words ≤ upperWords := by
  cases h with
  | early call failed =>
      have hfail : ¬ DraftV30.OrbitTest A (PermutationAction.orbit A) :=
        fun hp => failed ((initial_test_iff A call).mpr hp)
      exact ⟨_,_,.early hfail,preliminary_resources A call⟩
  | completed r calls =>
      refine ⟨r.abstractTime,r.abstractWords,?_,calls.refines⟩
      rw [calls.output_eq]
      exact r.execution

theorem realize_concrete_execution {A : Automaton Q Alphabet} {result : Main.Output Q}
    {time words : ℕ} (h : Execution A 1024 result time words) :
    ∃ actualTime actualWords, ConcreteExecution A result actualTime actualWords := by
  cases h with
  | early failed =>
      obtain ⟨call⟩ := invocation_exists (PreprocessingOrbit.permutationEdges A)
      exact ⟨_,_,.early call (fun hp => failed ((initial_test_iff A call).mp hp))⟩
  | @completed default d rows updates visits pops ledger parent total nodes
      passed run halted allocation hu hv hp =>
      let r : CompletedRun A :=
        ⟨default,d,rows,updates,ledger,visits,pops,parent,total,nodes,
          passed,run,halted,allocation,hu,hv,hp⟩
      obtain ⟨calls⟩ := actual_calls_exist r
      have hc := ConcreteExecution.completed r calls
      rw [calls.output_eq] at hc
      exact ⟨_,_,hc⟩

theorem ConcreteExecution.correct_and_bounds {A : Automaton Q Alphabet}
    {result : Main.Output Q} {time words : ℕ} (h : ConcreteExecution A result time words)
    (hn : 2 ≤ Fintype.card Q) (hsigma : 2 ≤ Fintype.card Alphabet) :
    Main.CorrectOutput A result ∧
      time ≤ 2048 * 1025 * Fintype.card Alphabet * Fintype.card Q ∧
      words ≤ 512 * 1025 * Fintype.card Alphabet * Fintype.card Q := by
  obtain ⟨ut,uw,base,ht,hw⟩ := h.refines
  have hb := base.bounds hn hsigma
  exact ⟨base.correct hn,ht.trans hb.1,hw.trans hb.2⟩

/-- Correct decision, termination, exact rejection output, and linear RAM
time/word space, with every SCC invocation proved internally.  The caller
supplies only the input automaton and the paper's dimension assumptions. -/
theorem full_verification_no_scc_assumptions (A : Automaton Q Alphabet)
    (hn : 2 ≤ Fintype.card Q) (hsigma : 2 ≤ Fintype.card Alphabet) :
    ∃ result time words, ConcreteExecution A result time words ∧
      Main.CorrectOutput A result ∧
      time ≤ 2048 * 1025 * Fintype.card Alphabet * Fintype.card Q ∧
      words ≤ 512 * 1025 * Fintype.card Alphabet * Fintype.card Q := by
  obtain ⟨result,_,_,base,_⟩ := full_verification A hn hsigma 1024
  obtain ⟨time,words,run⟩ := realize_concrete_execution base
  exact ⟨result,time,words,run,run.correct_and_bounds hn hsigma⟩

end
end CompleteReachability.Verification
