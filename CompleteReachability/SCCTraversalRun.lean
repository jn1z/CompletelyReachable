import CompleteReachability.SCCTraversal

/-!
# The actual SCC driver realizes its counted trace

The trace used in the resource proof is obtained from the defining equations
of Lasso's driver.  The inner-loop proof uses the generated partial-correctness
principle; the existing termination theorem rules out `getD`'s fallback at
each root.  Thus the trace ends in the same auxiliary state as the actual
enumeration run.
-/

namespace CompleteReachability.SCCTraversal

open Lasso

universe u v w
variable {Q : Type u} [BEq Q] [Hashable Q]

variable (ops : DFSOps.{u,v,w} Q) (succs : Q → Array Q)
variable (edgeMarks : Q → Q → Std.HashSet ℕ)
variable (expand : Q → Array Q × Array (Std.HashSet ℕ) × Array ℕ)
variable (retired : ops.Aux → DFSStep Q ops.Position → ℕ)

/-- A returning, non-reporting inner driver has a literal counted trace. -/
theorem dfsGo_trace :
    ∀ (aux : ops.Aux) (stack : List (DFSStep Q ops.Position))
      (r : Option (Q × List Q) × ops.Aux),
      dfsGo ops succs edgeMarks expand aux stack = some r → r.1 = none →
      ∀ roots, ∃ cost, Trace ops succs edgeMarks expand retired
        ⟨aux, roots, stack⟩ ⟨r.2, roots, []⟩ cost := by
  refine dfsGo.partial_correctness ops succs edgeMarks expand
    (fun aux stack r => r.1 = none → ∀ roots, ∃ cost,
      Trace ops succs edgeMarks expand retired ⟨aux, roots, stack⟩ ⟨r.2, roots, []⟩ cost) ?_
  intro loop ih aux stack r hr hnone roots
  cases stack with
  | nil =>
      simp only [Option.some.injEq] at hr
      cases hr
      exact ⟨0, .refl _⟩
  | cons frame rest =>
      by_cases pending : frame.idx < frame.succ.size
      · simp only [pending, dite_true] at hr
        cases status : ops.getStatus aux frame.succ[frame.idx] with
        | dead =>
            simp only [status] at hr
            obtain ⟨cost, ht⟩ := ih _ _ r hr hnone roots
            exact ⟨_, .step (.dead aux roots frame rest pending status) ht⟩
        | live =>
            simp only [status] at hr
            rcases updated : ops.update aux frame.succMarks[frame.idx]! frame.succ[frame.idx] with
              ⟨aux', found⟩
            simp only [updated] at hr
            cases found with
            | true =>
                simp only [ite_true, Option.some.injEq] at hr
                cases hr
                contradiction
            | false =>
                simp only [Bool.false_eq_true, ite_false] at hr
                obtain ⟨cost, ht⟩ := ih _ _ r hr hnone roots
                have hs := Step.live (ops := ops) (succs := succs) (edgeMarks := edgeMarks)
                  (expand := expand) (retired := retired) aux roots frame rest pending status
                  (congrArg Prod.snd updated)
                simp only [updated] at hs
                exact ⟨_, .step hs ht⟩
        | unknown =>
            simp only [status] at hr
            obtain ⟨cost, ht⟩ := ih _ _ r hr hnone roots
            exact ⟨_, .step (.enter aux roots frame rest pending status) ht⟩
      · simp only [pending, dite_false] at hr
        rcases popped : ops.pop succs edgeMarks aux frame with ⟨aux', found⟩
        simp only [popped] at hr
        cases found with
        | true =>
            simp only [Option.some.injEq] at hr
            cases hr
            contradiction
        | false =>
            obtain ⟨cost, ht⟩ := ih _ _ r hr hnone roots
            have hs := Step.leave (ops := ops) (succs := succs) (edgeMarks := edgeMarks)
              (expand := expand) (retired := retired) aux roots frame rest pending
              (congrArg Prod.snd popped)
            simp only [popped] at hs
            exact ⟨_, .step hs ht⟩

variable [LawfulBEq Q]

/-- Root setup followed by the actual inner search; termination excludes its
fallback result before the partial-correctness trace is used. -/
theorem dfsFromRoot_trace (L : LawfulDFSOps ops)
    (hexp : ExpandCoherent succs edgeMarks expand) (initialStates : List Q)
    (fr : FiniteReach initialStates succs) (aux : ops.Aux) (q : Q) (roots : List Q)
    (hwf : L.WellFormed aux) (fresh : ops.getStatus aux q = .unknown)
    (reachable : Reachable initialStates succs q)
    (hnone : (dfsFromRoot ops succs edgeMarks expand aux q).1 = none) :
    ∃ cost, Trace ops succs edgeMarks expand retired ⟨aux, q :: roots, []⟩
      ⟨(dfsFromRoot ops succs edgeMarks expand aux q).2, roots, []⟩ cost := by
  let frame := newFrame expand q (ops.push aux q rootMarks).2 0
  have htotal : dfsGo ops succs edgeMarks expand (ops.push aux q rootMarks).1 [frame] ≠ none := by
    apply dfsGo_ne_none ops succs edgeMarks expand hexp initialStates fr L
    · exact L.wf_push aux q rootMarks fresh hwf
    · intro st hst
      have heq : st = frame := List.mem_singleton.mp hst
      subst st
      exact hexp.fst q
    · intro st hst
      have heq : st = frame := List.mem_singleton.mp hst
      subst st
      exact reachable
  cases hrun : dfsGo ops succs edgeMarks expand (ops.push aux q rootMarks).1 [frame] with
  | none => exact (htotal hrun).elim
  | some r =>
      have heq : dfsFromRoot ops succs edgeMarks expand aux q = r := by
        change (dfsGo ops succs edgeMarks expand (ops.push aux q rootMarks).1 [frame]).getD
          (none, (ops.push aux q rootMarks).1) = r
        rw [hrun]
        rfl
      obtain ⟨cost, ht⟩ := dfsGo_trace ops succs edgeMarks expand retired _ _ r hrun
        (by simpa only [heq] using hnone) roots
      rw [heq]
      exact ⟨_, .step (.rootEnter aux q roots fresh) ht⟩

/-- The outer root loop and its inner runs share exactly the same auxiliary
state and counted transitions. -/
theorem genericDFSGo_trace (L : LawfulDFSOps ops)
    (hexp : ExpandCoherent succs edgeMarks expand) (initialStates : List Q)
    (fr : FiniteReach initialStates succs) :
    ∀ (roots : List Q) (aux : ops.Aux) (r : Option (Q × List Q) × ops.Aux),
      genericDFSGo ops succs edgeMarks expand roots aux = some r →
      L.WellFormed aux → (∀ q ∈ roots, Reachable initialStates succs q) → r.1 = none →
      ∃ cost, Trace ops succs edgeMarks expand retired ⟨aux, roots, []⟩ ⟨r.2, [], []⟩ cost := by
  intro roots
  induction roots with
  | nil =>
      intro aux r hr _ _ _
      rw [genericDFSGo.eq_def] at hr
      simp only [Option.some.injEq] at hr
      cases hr
      exact ⟨0, .refl _⟩
  | cons q roots ih =>
      intro aux r hr hwf hreach hnone
      have htail : ∀ x ∈ roots, Reachable initialStates succs x :=
        fun x hx => hreach x (List.mem_cons_of_mem q hx)
      rw [genericDFSGo.eq_def] at hr
      cases status : ops.getStatus aux q with
      | dead =>
          simp only [status] at hr
          obtain ⟨cost, ht⟩ := ih aux r hr hwf htail hnone
          exact ⟨_, .step (.rootSkip aux q roots (by rw [status]; simp)) ht⟩
      | live =>
          simp only [status] at hr
          obtain ⟨cost, ht⟩ := ih aux r hr hwf htail hnone
          exact ⟨_, .step (.rootSkip aux q roots (by rw [status]; simp)) ht⟩
      | unknown =>
          simp only [status] at hr
          rcases rootResult : dfsFromRoot ops succs edgeMarks expand aux q with ⟨found, aux'⟩
          simp only [rootResult] at hr
          cases found with
          | some answer =>
              simp only [Option.some.injEq] at hr
              cases hr
              contradiction
          | none =>
              obtain ⟨first, hf⟩ := dfsFromRoot_trace ops succs edgeMarks expand retired L hexp
                initialStates fr aux q roots hwf status (hreach q List.mem_cons_self)
                (by rw [rootResult])
              simp only [rootResult] at hf
              obtain ⟨later, ht⟩ := ih aux' r hr (hf.wellFormed L hwf) htail hnone
              exact ⟨_, hf.append ht⟩

/-- The completed trace ends at the exact auxiliary state returned by the
actual SCC driver.  Its costs are subsequently bounded by `Trace.bounds`. -/
theorem genericDFS_trace (L : LawfulDFSOps ops)
    (hexp : ExpandCoherent succs edgeMarks expand) (initialStates : List Q)
    (fr : FiniteReach initialStates succs) (hwf : L.WellFormed ops.initAux)
    (hnone : (genericDFS ops succs edgeMarks expand initialStates ops.initAux).1 = none) :
    ∃ cost, Trace ops succs edgeMarks expand retired ⟨ops.initAux, initialStates, []⟩
      ⟨(genericDFS ops succs edgeMarks expand initialStates ops.initAux).2, [], []⟩ cost := by
  have htotal := genericDFSGo_ne_none ops succs edgeMarks expand initialStates ops.initAux
  cases hrun : genericDFSGo ops succs edgeMarks expand initialStates ops.initAux with
  | none => exact (htotal hrun).elim
  | some r =>
      have heq : genericDFS ops succs edgeMarks expand initialStates ops.initAux = r := by
        simp only [genericDFS, hrun, Option.getD_some]
      rw [heq]
      apply genericDFSGo_trace ops succs edgeMarks expand retired L hexp initialStates fr
        initialStates ops.initAux r hrun hwf
      · exact fun q hq => .base hq
      · simpa only [heq] using hnone

end CompleteReachability.SCCTraversal
