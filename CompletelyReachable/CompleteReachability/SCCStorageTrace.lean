import CompleteReachability.SCCMemory
import CompleteReachability.SCCFlush
import CompleteReachability.SCCLists
import CompleteReachability.SCCTraversal

/-!
# Indexed table simulation of the actual SCC trace

Each PUSH contributes the index insertion it performs.  Each closing POP
contributes precisely the erasures and dead-flag writes of `liveFlush`.
The recovered sequence executes to the tables in the actual final state,
and its length is the traversal's PUSH count plus its retirement count.
`SCCMemory.execute` implements that same sequence with fixed indexed arrays.
-/

namespace CompleteReachability.SCCStorageTrace

open Lasso SCCMemory SCCTraversal

variable {n : Nat}

abbrev ops : DFSOps (Fin n) := SCCLists.tarjanListOps

def model (aux : TarjanAux (Fin n)) : Model n := ⟨aux.liveIndex, aux.dead⟩

def retired (aux : (ops (n := n)).Aux) (frame : DFSStep (Fin n) Nat) : Nat :=
  aux.1.live.size - (tarjanPop 0 aux.1 frame).1.live.size

/-- The table operations occur in the same order as the recursive flush. -/
def flushMutations (live : Array (Fin n)) (pos : Nat) : List (Mutation n) :=
  if live.size > pos then
    match live.back? with
    | none => []
    | some q => .retire q :: flushMutations live.pop pos
  else []
termination_by live.size
decreasing_by simp only [Array.size_pop]; omega

theorem flush_model (pos : Nat) :
    ∀ (live : Array (Fin n)) (index : Std.HashMap (Fin n) Nat)
      (dead : Std.HashSet (Fin n)),
      executeModel (flushMutations live pos) ⟨index, dead⟩ =
        ⟨(liveFlush live index dead pos).2.1, (liveFlush live index dead pos).2.2⟩ := by
  intro live
  induction live using flushMutations.induct (pos := pos) with
  | case1 live hgt hnone =>
      intro index dead
      unfold flushMutations liveFlush
      simp only [hgt, ite_true, hnone, executeModel]
  | case2 live hgt q hback ih =>
      intro index dead
      unfold flushMutations liveFlush
      simp only [hgt, ite_true, hback, executeModel, applyModel]
      exact ih (index.erase q) (dead.insert q)
  | case3 live hle =>
      intro index dead
      unfold flushMutations liveFlush
      simp only [hle, ite_false, executeModel]

theorem flush_length (pos : Nat) :
    ∀ (live : Array (Fin n)) (index : Std.HashMap (Fin n) Nat)
      (dead : Std.HashSet (Fin n)),
      (flushMutations live pos).length = (SCCFlush.counted live index dead pos).2 := by
  intro live
  induction live using flushMutations.induct (pos := pos) with
  | case1 live hgt hnone =>
      intro index dead
      unfold flushMutations SCCFlush.counted
      simp only [hgt, ite_true, hnone, List.length_nil]
  | case2 live hgt q hback ih =>
      intro index dead
      unfold flushMutations SCCFlush.counted
      simp only [hgt, ite_true, hback, List.length_cons]
      exact congrArg (· + 1) (ih (index.erase q) (dead.insert q))
  | case3 live hle =>
      intro index dead
      unfold flushMutations SCCFlush.counted
      simp only [hle, ite_false, List.length_nil]

/-- A POP either leaves both tables intact or executes its literal flush. -/
theorem pop_mutations (aux : TarjanAux (Fin n)) (frame : DFSStep (Fin n) Nat) :
    ∃ changes : List (Mutation n),
      executeModel changes (model aux) = model (tarjanPop 0 aux frame).1 ∧
      changes.length = aux.live.size - (tarjanPop 0 aux frame).1.live.size := by
  cases hb : aux.dstack.back? with
  | none =>
      exact ⟨[], by simp [executeModel, model, tarjanPop, hb], by simp [tarjanPop, hb]⟩
  | some pair =>
      rcases pair with ⟨low, acc⟩
      by_cases hc : low = frame.pos
      · refine ⟨flushMutations aux.live frame.pos, ?_, ?_⟩
        · simp only [model, tarjanPop, hb, ite_eq_left hc]
          split <;> exact flush_model frame.pos aux.live aux.liveIndex aux.dead
        · rw [flush_length frame.pos aux.live aux.liveIndex aux.dead,
            SCCFlush.iterations_eq_decrement]
          simp only [tarjanPop, hb, ite_eq_left hc]
          split <;> rfl
      · cases hp : aux.dstack.pop.back? with
        | none =>
            exact ⟨[], by simp [executeModel, model, tarjanPop, hb, hc, hp],
              by simp [tarjanPop, hb, hc, hp]⟩
        | some pair =>
            rcases pair with ⟨low', acc'⟩
            exact ⟨[], by simp [executeModel, model, tarjanPop, hb, hc, hp],
              by simp [tarjanPop, hb, hc, hp]⟩

theorem update_model (aux : TarjanAux (Fin n)) (marks : Std.HashSet Nat) (q : Fin n) :
    model (tarjanUpdate 0 aux marks q).1 = model aux := by
  cases hb : aux.dstack.back? with
  | none => simp [model, tarjanUpdate, hb]
  | some pair => rcases pair with ⟨low, acc⟩; simp [model, tarjanUpdate, hb]

theorem executeModel_append (first second : List (Mutation n)) (state : Model n) :
    executeModel (first ++ second) state = executeModel second (executeModel first state) := by
  induction first generalizing state with
  | nil => rfl
  | cons op rest ih => exact ih (applyModel op state)

variable {succs : Fin n → Array (Fin n)}
variable {edgeMarks : Fin n → Fin n → Std.HashSet Nat}
variable {expand : Fin n → Array (Fin n) × Array (Std.HashSet Nat) × Array Nat}

theorem step_mutations {a b : Config (ops (n := n))} {work : Work}
    (h : Step ops succs edgeMarks expand retired a b work) :
    ∃ changes : List (Mutation n),
      executeModel changes (model a.aux.1) = model b.aux.1 ∧
      changes.length = work.pushes + work.flushed := by
  cases h with
  | rootSkip => exact ⟨[], rfl, rfl⟩
  | rootEnter aux q roots fresh => exact ⟨[.enter q aux.1.live.size], rfl, rfl⟩
  | dead => exact ⟨[], rfl, rfl⟩
  | live aux roots frame rest pending live continues =>
      exact ⟨[], (update_model _ _ _).symm, rfl⟩
  | enter aux roots frame rest pending fresh =>
      exact ⟨[.enter frame.succ[frame.idx] aux.1.live.size], rfl, rfl⟩
  | leave aux roots frame rest exhausted continues =>
      simpa only [ops, SCCLists.tarjanListOps, SCCLists.listOps, tarjanOps,
        retired, Nat.zero_add] using
        pop_mutations aux.1 frame

/-- The mutations are recovered from this execution, including every nested
flush iteration.  No independent upper bound is assumed here. -/
theorem trace_mutations {a b : Config (ops (n := n))} {work : Work}
    (h : Trace ops succs edgeMarks expand retired a b work) :
    ∃ changes : List (Mutation n),
      executeModel changes (model a.aux.1) = model b.aux.1 ∧
      changes.length = work.pushes + work.flushed := by
  induction h with
  | refl => exact ⟨[], rfl, rfl⟩
  | @step a mid b x y head tail ih =>
      obtain ⟨first, hfirst, hfirstLength⟩ := step_mutations head
      obtain ⟨second, hsecond, hsecondLength⟩ := ih
      refine ⟨first ++ second, ?_, ?_⟩
      · rw [executeModel_append, hfirst, hsecond]
      · change (first ++ second).length = (x.pushes + y.pushes) + (x.flushed + y.flushed)
        rw [List.length_append, hfirstLength, hsecondLength]
        omega

/-- The fixed indexed arrays execute the exact state-changing operations of
the DFS trace.  Each mutation costs two word writes in this RAM model. -/
theorem trace_represents {a b : Config (ops (n := n))} {work : Work}
    (h : Trace ops succs edgeMarks expand retired a b work)
    (tables : Tables n) (hrep : Represents tables (model a.aux.1)) :
    ∃ changes : List (Mutation n),
      changes.length = work.pushes + work.flushed ∧
      Represents (execute changes tables).1 (model b.aux.1) ∧
      (execute changes tables).2 = 2 * (work.pushes + work.flushed) := by
  obtain ⟨changes, he, hc⟩ := trace_mutations h
  refine ⟨changes, hc, ?_, ?_⟩
  · rw [← he]
    exact execute_represents changes hrep
  · rw [execute_work, hc]

def getStatus (tables : Tables n) (q : Fin n) : DFSStatus :=
  if tables.live[q.val].isSome then .live else if tables.dead[q.val] then .dead else .unknown

/-- Every branch's status test agrees with its indexed reads. -/
theorem getStatus_eq {tables : Tables n} {aux : TarjanAux (Fin n)}
    (hrep : Represents tables (model aux)) (q : Fin n) :
    getStatus tables q = tarjanGetStatus aux q := by
  unfold getStatus tarjanGetStatus
  rw [hrep.1.contains, hrep.2 q]
  rfl

theorem initial_represents :
    Represents (initial : Tables n) (model (ops (n := n)).initAux.1) := by
  constructor <;> intro q <;>
    simp [initial, model, SCCLists.tarjanListOps, SCCLists.listOps, tarjanOps, tarjanInitAux]

/-- Combining trace simulation with the discovery/retirement bounds limits
the entire mutation sequence to `2n` operations and `4n` word writes. -/
theorem trace_storage_bound {a b : Config (ops (n := n))} {work : Work}
    (h : Trace ops succs edgeMarks expand retired a b work)
    (tables : Tables n) (hrep : Represents tables (model a.aux.1))
    (hpush : work.pushes ≤ n) (hflush : work.flushed ≤ n) :
    ∃ changes : List (Mutation n),
      changes.length ≤ 2 * n ∧
      Represents (execute changes tables).1 (model b.aux.1) ∧
      (execute changes tables).2 ≤ 4 * n := by
  obtain ⟨changes, hcount, hfinal, hwork⟩ := trace_represents h tables hrep
  exact ⟨changes, by omega, hfinal, by omega⟩

end CompleteReachability.SCCStorageTrace
