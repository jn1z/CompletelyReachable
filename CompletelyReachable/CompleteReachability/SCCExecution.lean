import CompleteReachability.SCCBackend
import CompleteReachability.SCCStorageTrace

/-!
# Complete, counted SCC calls

`Execution` uses the direct-list Tarjan backend, its actual DFS branch trace,
the occurrence-preserving adjacency construction, and the counted owner/sink
passes. No correctness or complexity premise is supplied by the caller.

As elsewhere in the implementation development, time and words are explicit
RAM inventories. Finite equivalences choose the indexed representation at the
call boundary. These statements do not assert a running-time bound for Lean's
compiled persistent arrays, functions, or hash-table implementation.
-/

namespace CompleteReachability.SCCResources

open Lasso SCCTraversal

universe u

/-- A call either returns immediately on an empty vertex universe or executes
the concrete driver to completion. No resource bound is a constructor premise. -/
inductive IndexedRun {n : ℕ} (edges : List (Fin n × Fin n)) : Work → Prop
  | empty (hn : n = 0) : IndexedRun edges 0
  | search {work : Work} (hn : n ≠ 0)
      (trace : Trace ops (SCCBackend.succs edges) (fun _ _ => ∅)
        (expand (SCCBackend.succs edges)) retired
        ⟨ops.initAux, SCCBackend.vertices n, []⟩
        ⟨finalState (SCCBackend.succs edges) (SCCBackend.vertices n), [], []⟩ work) :
      IndexedRun edges work

theorem exists_indexedRun {n : ℕ} (edges : List (Fin n × Fin n)) :
    ∃ work, IndexedRun edges work := by
  by_cases hn : n = 0
  · exact ⟨0, .empty hn⟩
  · let : NeZero n := ⟨hn⟩
    obtain ⟨work, h⟩ := run_trace (SCCBackend.succs edges) (SCCBackend.vertices n)
      SCCBackend.mem_vertices
    exact ⟨work, .search hn h⟩

theorem IndexedRun.bounds {n : ℕ} {edges : List (Fin n × Fin n)} {work : Work}
    (h : IndexedRun edges work) :
    time n work ≤ 208 * (n + edges.length) ∧ words n work ≤ 64 * (n + edges.length) := by
  cases h with
  | empty hn => subst n; simp [time, words]
  | search hn trace =>
      let : NeZero n := ⟨hn⟩
      have hb := resources (SCCBackend.succs edges)
        (by simp : (SCCBackend.vertices n).length = Fintype.card (Fin n)) trace
      have he : edgeCount (expand (SCCBackend.succs edges)) = edges.length :=
        SCCBackend.succs_entries edges
      simpa only [Fintype.card_fin, he] using hb

/-- The exact table updates of this call execute on fixed indexed arrays.
The final arrays represent the status tables of the computed Tarjan state. -/
theorem IndexedRun.storage {n : ℕ} {edges : List (Fin n × Fin n)} {work : Work}
    (h : IndexedRun edges work) :
    ∃ changes : List (SCCMemory.Mutation n),
      changes.length ≤ 2 * n ∧
      SCCMemory.Represents (SCCMemory.execute changes SCCMemory.initial).1
        (SCCStorageTrace.model (finalState (SCCBackend.succs edges)
          (SCCBackend.vertices n)).1) ∧
      (SCCMemory.execute changes SCCMemory.initial).2 ≤ 4 * n := by
  cases h with
  | empty hn =>
      subst n
      refine ⟨[], by simp, ?_, by simp [SCCMemory.execute]⟩
      constructor <;> intro q <;> exact Fin.elim0 q
  | search hn trace =>
      let : NeZero n := ⟨hn⟩
      have hb := prefix_bounds (SCCBackend.succs edges) trace
      exact SCCStorageTrace.trace_storage_bound trace SCCMemory.initial
        SCCStorageTrace.initial_represents (by simpa using hb.2.1)
        (by simpa using hb.2.2.2.1)

variable {Q : Type u} [Fintype Q] [DecidableEq Q]

/-- The owner table, sink flags, and sink lists are computed from the direct
Tarjan output by the three concrete wrapper passes. -/
noncomputable def result (edges : List (Q × Q)) : SCCIntegration.Result Q :=
  SCCIntegration.finish edges (SCCBackend.parts edges)

/-- Conversion visits the roots and adjacency headers, renames every input
occurrence, copies adjacency entries, and visits output entries and component
list nodes. The eight-operation allowance covers index reads,
list/array writes, and loop control for each such item. -/
noncomputable def conversionItems (edges : List (Q × Q)) : ℕ :=
  2 * Fintype.card Q + 2 * edges.length + (SCCBackend.parts edges).flatten.length +
    (SCCBackend.parts edges).length

noncomputable def callTime (edges : List (Q × Q)) (work : Work) : ℕ :=
  SCCAdjacency.constructionTime (Fintype.card Q) edges.length +
    8 * conversionItems edges + time (Fintype.card Q) work + 16 * (result edges).work

noncomputable def callWords (edges : List (Q × Q)) (work : Work) : ℕ :=
  SCCAdjacency.constructionWords (Fintype.card Q) edges.length +
    4 * conversionItems edges + words (Fintype.card Q) work +
      SCCIntegration.wrapperWords edges (SCCBackend.parts edges)

/-- The execution records the exact computed result and a trace of the exact
indexed input graph. The time and space fields are the inventories of that
trace and of the adjacency/conversion/wrapper loops. -/
def Execution (edges : List (Q × Q)) (out : SCCIntegration.Result Q)
    (measuredTime measuredWords : ℕ) : Prop :=
  ∃ work, IndexedRun (SCCBackend.indexedEdges edges) work ∧
    out = result edges ∧ measuredTime = callTime edges work ∧
    measuredWords = callWords edges work

theorem exists_execution (edges : List (Q × Q)) :
    ∃ out measuredTime measuredWords, Execution edges out measuredTime measuredWords := by
  obtain ⟨work, h⟩ := exists_indexedRun (SCCBackend.indexedEdges edges)
  exact ⟨result edges, callTime edges work, callWords edges work, work, h, rfl, rfl, rfl⟩

theorem Execution.result_eq {edges : List (Q × Q)} {out : SCCIntegration.Result Q}
    {measuredTime measuredWords : ℕ} (h : Execution edges out measuredTime measuredWords) :
    out = result edges := by
  obtain ⟨_, _, ho, _, _⟩ := h
  exact ho

theorem Execution.componentsContract {edges : List (Q × Q)} {out : SCCIntegration.Result Q}
    {measuredTime measuredWords : ℕ} (h : Execution edges out measuredTime measuredWords) :
    ComponentMaintenance.KStorage.ComponentsContract 5 edges out.owner out.sink out.work := by
  rw [h.result_eq]
  exact (SCCBackend.partition edges).finish_componentsContract

theorem Execution.sinkLists {edges : List (Q × Q)} {out : SCCIntegration.Result Q}
    {measuredTime measuredWords : ℕ} (h : Execution edges out measuredTime measuredWords) :
    ComponentOutput.SinkLists (SCCIntegration.edgeGraph edges) out.lists := by
  rw [h.result_eq]
  exact (SCCBackend.partition edges).finish_sinkLists

/-- Both resource bounds follow from the run and partition proofs. The caller
does not provide an SCC primitive, a cost function, or either bound. -/
theorem Execution.bounds {edges : List (Q × Q)} {out : SCCIntegration.Result Q}
    {measuredTime measuredWords : ℕ} (h : Execution edges out measuredTime measuredWords) :
    measuredTime ≤ 1024 * (Fintype.card Q + edges.length) ∧
    measuredWords ≤ 1024 * (Fintype.card Q + edges.length) := by
  obtain ⟨work, hr, _, rfl, rfl⟩ := h
  obtain ⟨ht, hs⟩ := hr.bounds
  rw [SCCBackend.indexedEdges_length] at ht hs
  have hp := SCCBackend.partition edges
  have hw := hp.wrapperWork_le
  have hspace := hp.wrapperWords_le
  have hn := hp.number_le_card
  have he := hp.entries_eq_card
  simp only [callTime, callWords, conversionItems, result, SCCIntegration.finish_work,
    SCCAdjacency.constructionTime, SCCAdjacency.constructionWords]
  omega

end CompleteReachability.SCCResources
