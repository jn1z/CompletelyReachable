import CompleteReachability.RecognitionImplementationCorrect
import CompleteReachability.DecisionTree
import CompleteReachability.Storage

/-!
# Recognition and optimality statements

The output theorem includes both the preliminary orbit rejection and the
concrete sparse recognition run. Certificates are stored by their pairwise
disjoint complements, including every maximum-cardinality unreachable set.

The scheduler's costs are actual instruction/list-entry charges; the main
maintenance cost theorem is kept separate so its RAM primitive contracts,
including SCC computation, remain explicit. The lower bound is for adaptive
deterministic transition-query programs. Mandatory word-cell allocation is
counted independently of the algorithm's later lists.
-/

namespace CompleteReachability
namespace Main

open DraftV30 PermutationAction RecognitionImplementation

noncomputable section

universe u v
variable {Q : Type u} {Alphabet : Type v}
variable [Fintype Q] [DecidableEq Q] [Fintype Alphabet] [DecidableEq Alphabet]

def failedStates (A : Automaton Q Alphabet) : Finset Q := by
  classical
  exact Finset.univ.filter (fun q =>
    ¬ ∃ a e, excluded A a = {e} ∧ orbit A e = orbit A q)

omit [DecidableEq Alphabet] in
@[simp] theorem mem_failedStates (A : Automaton Q Alphabet) (q : Q) :
    q ∈ failedStates A ↔ ¬ ∃ a e, excluded A a = {e} ∧ PermutationOrbit A e q := by
  classical
  simp [failedStates, permutationOrbit_iff]

omit [DecidableEq Alphabet] in
theorem failedStates_nonempty_iff (A : Automaton Q Alphabet) :
    (failedStates A).Nonempty ↔ ¬ OrbitTest A (orbit A) := by
  classical
  rw [OrbitTest, (orbit_surjective A).forall]
  simp [failedStates, Finset.filter_nonempty_iff]

structure Output (Q : Type u) where
  accepted : Bool
  complements : Finset (Finset Q)

def earlyOutput (A : Automaton Q Alphabet) : Output Q :=
  ⟨false,(failedStates A).image (fun q => {q})⟩

def terminalOutput (G : Graph Q) : Output Q := by
  classical
  exact if ∀ x y, Path G x y then ⟨true,∅⟩ else ⟨false,minimumSinks G⟩

/-- The stored family contains precisely the complements of all nonempty
unreachable sets of maximum cardinality, and occupies at most n state cells. -/
structure CorrectOutput (A : Automaton Q Alphabet) (result : Output Q) : Prop where
  decision : result.accepted = true ↔ CompletelyReachable A
  certificates : ∀ W : Finset Q,
    MaxUnreachable A W ↔ ∃ C ∈ result.complements, W = Cᶜ

omit [Fintype Alphabet] [DecidableEq Alphabet] in
/-- Exact certificate membership already excludes empty and universal complements. -/
theorem CorrectOutput.nonempty_proper {A : Automaton Q Alphabet} {result : Output Q}
    (h : CorrectOutput A result) :
    ∀ C ∈ result.complements, C.Nonempty ∧ C ≠ Finset.univ := by
  intro C hC
  have hW := (h.certificates Cᶜ).mpr ⟨C, hC, rfl⟩
  exact ⟨(Finset.compl_ne_univ_iff_nonempty C).mp hW.ne_univ,
    by simpa only [compl_compl] using compl_ne_univ_of_nonempty hW.nonempty⟩

omit [Fintype Alphabet] [DecidableEq Alphabet] in
theorem CorrectOutput.disjoint {A : Automaton Q Alphabet} {result : Output Q}
    (h : CorrectOutput A result) :
    (result.complements : Set (Finset Q)).PairwiseDisjoint id := by
  intro C hC D hD hne
  have hc := (h.certificates Cᶜ).mpr ⟨C, hC, rfl⟩
  have hd := (h.certificates Dᶜ).mpr ⟨D, hD, rfl⟩
  have hu := hc.union_eq_univ hd (fun heq => hne (compl_injective heq))
  apply Finset.disjoint_iff_inter_eq_empty.mpr
  simpa using congrArg (fun S : Finset Q => Sᶜ) hu

omit [Fintype Alphabet] [DecidableEq Alphabet] in
/-- Disjoint complements occupy at most one finite-set entry for each state. -/
theorem CorrectOutput.total_size {A : Automaton Q Alphabet} {result : Output Q}
    (h : CorrectOutput A result) :
    (∑ C ∈ result.complements, C.card) ≤ Fintype.card Q := by
  classical
  exact (Finset.card_biUnion h.disjoint).symm.le.trans (Finset.card_le_univ _)

theorem singleton_compl (q : Q) : ({q} : Finset Q)ᶜ = Finset.univ.erase q := by
  ext x
  simp

omit [DecidableEq Alphabet] in
theorem early_output_correct (A : Automaton Q Alphabet) (hn : 2 ≤ Fintype.card Q)
    (hfail : ¬ OrbitTest A (orbit A)) : CorrectOutput A (earlyOutput A) := by
  classical
  have hstates := (failedStates_nonempty_iff A).mpr hfail
  have hbad : ∃ q, ¬ ∃ a e, excluded A a = {e} ∧ PermutationOrbit A e q := by
    obtain ⟨q,hq⟩ := hstates
    exact ⟨q,(mem_failedStates A q).mp hq⟩
  refine ⟨?_, ?_⟩
  · constructor
    · intro h
      cases h
    · intro hA
      exact False.elim (hfail (Storage.completelyReachable_passes hn hA))
  · intro W
    rw [orbit_failure_certificates hn hbad W]
    simp only [earlyOutput, Finset.mem_image]
    constructor
    · rintro ⟨q,hW,hq⟩
      exact ⟨{q},⟨q,(mem_failedStates A q).mpr hq,rfl⟩,
        hW.trans (singleton_compl q).symm⟩
    · rintro ⟨C,⟨q,hq,rfl⟩,hW⟩
      exact ⟨q,hW.trans (singleton_compl q),(mem_failedStates A q).mp hq⟩

omit [Fintype Alphabet] [DecidableEq Alphabet] in
theorem terminal_output_correct [Nonempty Q] (A : Automaton Q Alphabet) (G : Graph Q)
    (hdecision : CompletelyReachable A ↔ ∀ x y, Path G x y)
    (hcert : ∀ W : Finset Q, MaxUnreachable A W ↔ W.Nonempty ∧ MinimumSink G Wᶜ) :
    CorrectOutput A (terminalOutput G) := by
  classical
  by_cases hc : ∀ x y, Path G x y
  · have hA := hdecision.mpr hc
    have hout : terminalOutput G = ⟨true,∅⟩ := by simp [terminalOutput, hc]
    rw [hout]
    refine ⟨by simp [hA], ?_⟩
    intro W
    constructor
    · intro hW
      exact False.elim (hW.not_reachable (hA W hW.nonempty))
    · simp
  · have hproper : ∀ C ∈ minimumSinks G, C ≠ Finset.univ := by
      intro C hC heq
      have hSink := (mem_minimumSinks.mp hC).1
      rw [heq] at hSink
      exact hc ((sink_univ_iff G).mp hSink)
    have hout : terminalOutput G = ⟨false,minimumSinks G⟩ := by simp [terminalOutput, hc]
    rw [hout]
    refine ⟨?_, ?_⟩
    · constructor
      · intro h
        cases h
      · intro hA
        exact False.elim (hc (hdecision.mp hA))
    · intro W
      rw [hcert W]
      constructor
      · rintro ⟨hne,hW⟩
        exact ⟨Wᶜ,mem_minimumSinks.mpr hW,by simp⟩
      · rintro ⟨C,hC,rfl⟩
        exact ⟨compl_nonempty_of_ne_univ (hproper C hC),
          by simpa only [compl_compl] using mem_minimumSinks.mp hC⟩

/-- Both branches of the draft's algorithm. The second constructor retains
the operational traces of all three algorithms through `Run` and `Update`. -/
inductive Recognition (A : Automaton Q Alphabet) : Output Q → Prop
  | early (failed : ¬ OrbitTest A (orbit A)) : Recognition A (earlyOutput A)
  | completed {pick dup : Alphabet → Q} {d : Data A}
      {rows : Alphabet → SchedulerImplementation.Row Q} {updates visits pops : ℕ}
      {ledger : Alphabet → SchedulerImplementation.Ledger}
      (passed : OrbitTest A (orbit A))
      (pick_valid : ValidChoice A pick) (dup_valid : ValidDuplicateChoice A dup)
      (run : RecognitionImplementation.Run A pick dup d rows updates ledger visits pops)
      (halted : choice A rows (flags pick d) = none) :
      Recognition A (terminalOutput (ComponentMaintenance.graph d))

theorem Recognition.correct {A : Automaton Q Alphabet} {result : Output Q}
    (hn : 2 ≤ Fintype.card Q) (h : Recognition A result) : CorrectOutput A result := by
  let : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
  cases h with
  | early failed => exact early_output_correct A hn failed
  | completed _ hp hd hr hh =>
      obtain ⟨hdecision,hcert⟩ := hr.correct_at_halt hp hd hh
      exact terminal_output_correct A _ hdecision hcert

/-- Correctness and certificate representation for every input dimension in
Theorem 1.1. No terminal or implementation invariant is assumed by the caller. -/
theorem recognition_exists (A : Automaton Q Alphabet) (hn : 2 ≤ Fintype.card Q)
    (_hsigma : 2 ≤ Fintype.card Alphabet) :
    ∃ result, Recognition A result ∧ CorrectOutput A result := by
  classical
  let : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
  by_cases hpass : OrbitTest A (orbit A)
  · obtain ⟨pick,hpick⟩ := exists_validChoice A
    obtain ⟨dup,hdup⟩ := exists_validDuplicateChoice A
    obtain ⟨d,rows,updates,ledger,visits,pops,hr,hh⟩ := terminal_run_exists A pick dup
    have h : Recognition A (terminalOutput (ComponentMaintenance.graph d)) :=
      .completed hpass hpick hdup hr hh
    exact ⟨_,h,h.correct hn⟩
  · exact ⟨_,.early hpass,early_output_correct A hn hpass⟩

/-- Every correct deterministic adaptive transition-query program has a
sigma*n-query input, for each n,sigma ≥ 2. -/
theorem transition_query_lower_bound {n sigma : ℕ} [NeZero n]
    (hn : 2 ≤ n) (hsigma : 2 ≤ sigma)
    (program : DecisionTree.Program (ZMod n) (Fin sigma))
    (hcorrect : DecisionTree.Correct program) :
    sigma * n ≤ (DecisionTree.evaluate program (LowerBound.cycleAutomaton n sigma)).2.length :=
  DecisionTree.worst_case_lower_bound hn hsigma program hcorrect

/-- Passing inputs attain the compulsory sigma*n word cells at every valid
dimension, so the lower space bound is not confined to screened-out inputs. -/
theorem passing_space_lower_bound (n sigma : ℕ) (hn : 2 ≤ n) (hsigma : 2 ≤ sigma) :
    letI : NeZero n := ⟨by omega⟩
    ∃ A : Automaton (ZMod n) (Fin sigma), OrbitTest A (orbit A) ∧
      Fintype.card (Storage.MandatoryCell A) = sigma * n ∧
      ∀ capacity (address : Storage.MandatoryCell A → Fin capacity),
        Function.Injective address → sigma * n ≤ capacity := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨A,hpass,hcells⟩ := Storage.passing_inputs_exist n sigma hn hsigma
  refine ⟨A,hpass,hcells,?_⟩
  intro capacity address hinj
  simpa only [Fintype.card_fin, ZMod.card] using
    Storage.mandatory_allocation_lower_bound A address hinj

end
end Main
end CompleteReachability
