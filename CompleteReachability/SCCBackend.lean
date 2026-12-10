import CompleteReachability.SCCResources
import CompleteReachability.SCCAdjacency

/-!
# A finite-index SCC backend

Every input occurrence is renamed through one fixed finite equivalence.  The
search then uses `Fin n` vertices, so its semantic tables have the indexed RAM
representation established in `SCCMemory`.  Parallel edges and loops are kept.
The resulting lists are renamed back through the inverse equivalence.

The equivalence is a representation choice, not a search through the vertex
type.  The counted implementation receives its indexed representation at the
call boundary, as the other finite-function arrays in this development do.
-/

namespace CompleteReachability.SCCBackend

universe u

/-- The explicit enumeration supplied to the driver. -/
def vertices (n : ℕ) : List (Fin n) := List.ofFn id

@[simp] theorem mem_vertices {n : ℕ} (q : Fin n) : q ∈ vertices n := by
  simp [vertices]

@[simp] theorem vertices_length (n : ℕ) : (vertices n).length = n := by
  simp [vertices]

theorem vertices_nodup (n : ℕ) : (vertices n).Nodup := by
  rw [vertices, List.nodup_ofFn]
  exact Function.injective_id

/-- Adjacency arrays retain all occurrences of the supplied list. -/
def succs {n : ℕ} (edges : List (Fin n × Fin n)) (q : Fin n) : Array (Fin n) :=
  ((SCCAdjacency.build edges).outgoing q).toArray

@[simp] theorem mem_succs {n : ℕ} (edges : List (Fin n × Fin n)) (x y : Fin n) :
    y ∈ succs edges x ↔ (x, y) ∈ edges := by
  simp [succs]

theorem succs_graph {n : ℕ} (edges : List (Fin n × Fin n)) :
    SCCLasso.graph (succs edges) = SCCIntegration.edgeGraph edges := by
  funext x y
  exact propext (mem_succs edges x y)

/-- This sum counts edge occurrences, including repeats and loops. -/
theorem succs_entries {n : ℕ} (edges : List (Fin n × Fin n)) :
    (∑ q, (succs edges q).size) = edges.length := by
  simpa [succs, SCCAdjacency.entries] using (SCCAdjacency.build_entries edges).1

/-- The empty type is handled before invoking the inhabited-state search. -/
def indexedParts {n : ℕ} (edges : List (Fin n × Fin n)) : List (List (Fin n)) :=
  if n = 0 then [] else
    let indexed := SCCAdjacency.prepare edges
    SCCLists.parts (fun q => indexed.outgoing[q.val].toArray) (vertices n)

theorem indexedParts_of_pos {n : ℕ} (hn : n ≠ 0)
    (edges : List (Fin n × Fin n)) :
    indexedParts edges = SCCLists.parts (succs edges) (vertices n) := by
  simp only [indexedParts, ite_eq_right hn]
  congr 1
  funext q
  exact congrArg List.toArray (SCCAdjacency.prepare_represents edges q).1

theorem indexed_partition {n : ℕ} (edges : List (Fin n × Fin n)) :
    SCCIntegration.Partition (SCCIntegration.edgeGraph edges) (indexedParts edges) := by
  by_cases hn : n = 0
  · subst n
    simp only [indexedParts]
    refine ⟨by simp, ?_, ?_, ?_⟩
    · intro states hstates
      simp at hstates
    · intro q
      exact Fin.elim0 q
    · intro states hstates
      simp at hstates
  · let : NeZero n := ⟨hn⟩
    rw [indexedParts_of_pos hn, ← succs_graph]
    exact SCCLists.partition_of_length (succs edges) (vertices n) mem_vertices
      (SCCResources.parts_entries_le (succs edges) (vertices n) mem_vertices)

@[simp] theorem indexedParts_entries {n : ℕ} (edges : List (Fin n × Fin n)) :
    (indexedParts edges).flatten.length = n := by
  simpa using (indexed_partition edges).entries_eq_card

theorem indexedParts_number {n : ℕ} (edges : List (Fin n × Fin n)) :
    (indexedParts edges).length ≤ n := by
  simpa using (indexed_partition edges).number_le_card

variable {Q : Type u} [Fintype Q]

/-- One fixed representation of the finite vertex type by array indices. -/
noncomputable def index : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q

noncomputable def indexedEdges (edges : List (Q × Q)) :
    List (Fin (Fintype.card Q) × Fin (Fintype.card Q)) :=
  edges.map (Prod.map index index)

@[simp] theorem indexedEdges_length (edges : List (Q × Q)) :
    (indexedEdges edges).length = edges.length := by
  simp [indexedEdges]

@[simp] theorem mem_indexedEdges (edges : List (Q × Q)) (x y : Q) :
    (index x, index y) ∈ indexedEdges edges ↔ (x, y) ∈ edges := by
  unfold indexedEdges
  have hinj : Function.Injective (Prod.map (index (Q := Q)) (index (Q := Q))) := by
    intro a b hab
    exact Prod.ext (index.injective (congrArg Prod.fst hab))
      (index.injective (congrArg Prod.snd hab))
  exact List.mem_map_of_injective hinj (a := (x, y)) (l := edges)

theorem indexed_edge_iff (edges : List (Q × Q))
    (x y : Fin (Fintype.card Q)) :
    SCCIntegration.edgeGraph (indexedEdges edges) x y ↔
      SCCIntegration.edgeGraph edges (index.symm x) (index.symm y) := by
  change (x, y) ∈ indexedEdges edges ↔ (index.symm x, index.symm y) ∈ edges
  simpa only [Equiv.apply_symm_apply] using
    mem_indexedEdges edges (index.symm x) (index.symm y)

noncomputable def parts (edges : List (Q × Q)) : List (List Q) :=
  (indexedParts (indexedEdges edges)).map (List.map index.symm)

theorem partition (edges : List (Q × Q)) :
    SCCIntegration.Partition (SCCIntegration.edgeGraph edges) (parts edges) := by
  exact SCCIntegration.Partition.map_equiv index.symm (indexed_edge_iff edges)
    (indexed_partition (indexedEdges edges))

@[simp] theorem parts_entries [DecidableEq Q] (edges : List (Q × Q)) :
    (parts edges).flatten.length = Fintype.card Q :=
  (partition edges).entries_eq_card

theorem parts_number [DecidableEq Q] (edges : List (Q × Q)) :
    (parts edges).length ≤ Fintype.card Q :=
  (partition edges).number_le_card

end CompleteReachability.SCCBackend
