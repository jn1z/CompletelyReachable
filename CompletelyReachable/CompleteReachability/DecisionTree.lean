import CompleteReachability.LowerBound

/-!
# Deterministic transition-query programs

The lower bound is instantiated for actual adaptive finite decision trees.
Agreement on the queries made by one execution is proved to force the same
answer; transcript determination is a consequence of program correctness.
-/

namespace CompleteReachability.DecisionTree

universe u v
variable {Q : Type u} {Alphabet : Type v}

inductive Program (Q : Type u) (Alphabet : Type v)
  | answer (result : Bool)
  | query (cell : Alphabet × Q) (next : Q → Program Q Alphabet)

def evaluate : Program Q Alphabet → Automaton Q Alphabet → Bool × List (Alphabet × Q)
  | .answer b, _ => (b, [])
  | .query c next, A =>
      let result := evaluate (next (A.step c.1 c.2)) A
      (result.1, c :: result.2)

/-- Adaptive branches are forced to coincide when every query in the first
execution receives the same answer on the second input. -/
theorem agreement (program : Program Q Alphabet) (A B : Automaton Q Alphabet)
    (h : ∀ c ∈ (evaluate program A).2, B.step c.1 c.2 = A.step c.1 c.2) :
    evaluate program B = evaluate program A := by
  induction program with
  | answer => rfl
  | query c next ih =>
      have hc : B.step c.1 c.2 = A.step c.1 c.2 := h c List.mem_cons_self
      have htail : ∀ d ∈ (evaluate (next (A.step c.1 c.2)) A).2,
          B.step d.1 d.2 = A.step d.1 d.2 :=
        fun d hd => h d (List.mem_cons_of_mem c hd)
      have hrec := ih (A.step c.1 c.2) htail
      simp only [evaluate, hc, hrec]

variable [Fintype Q] [DecidableEq Q]

def Correct (program : Program Q Alphabet) : Prop :=
  ∀ A : Automaton Q Alphabet, (evaluate program A).1 = true ↔ CompletelyReachable A

variable [DecidableEq Alphabet]

theorem determines (program : Program Q Alphabet) (hcorrect : Correct program)
    (A : Automaton Q Alphabet) :
    LowerBound.DeterminesCR A (evaluate program A).2.toFinset := by
  intro B hagree
  have heq := agreement program A B (fun c hc => hagree c (List.mem_toFinset.mpr hc))
  rw [← hcorrect B, ← hcorrect A, heq]

/-- Theorem 9.1 for every correct deterministic adaptive query program.
The all-cycle input itself forces at least sigma*n queries. -/
theorem worst_case_lower_bound {n sigma : ℕ} [NeZero n]
    (hn : 2 ≤ n) (hsigma : 2 ≤ sigma)
    (program : Program (ZMod n) (Fin sigma)) (hcorrect : Correct program) :
    sigma * n ≤ (evaluate program (LowerBound.cycleAutomaton n sigma)).2.length :=
  LowerBound.determining_query_list_length hn hsigma _
    (determines program hcorrect _)

end CompleteReachability.DecisionTree
