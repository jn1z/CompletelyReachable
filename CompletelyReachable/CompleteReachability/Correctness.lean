import CompleteReachability.Reduction

/-!
# Correctness of the mathematical recognition algorithm

The principal results are terminal_run_correct, which identifies both
decision outcomes and all maximum unreachable sets, and
exists_correct_terminal_run, which combines correctness with termination.
No correctness result about the automaton is assumed as an input.
-/

namespace CompleteReachability

universe u v
variable {Q : Type u} {Alphabet : Type v} [Fintype Q] [DecidableEq Q]

theorem compl_nonempty_of_ne_univ {S : Finset Q} (hS : S ≠ Finset.univ) :
    Sᶜ.Nonempty := by
  apply Finset.nonempty_iff_ne_empty.mpr
  intro hempty
  exact hS ((Finset.compl_eq_empty_iff S).mp hempty)

theorem compl_ne_univ_of_nonempty {S : Finset Q} (hS : S.Nonempty) :
    Sᶜ ≠ Finset.univ :=
  (Finset.compl_ne_univ_iff_nonempty S).mpr hS

/-- A terminal minimum sink is closed under each applicable full preimage. -/
theorem terminal_minimumSink_preimage {A : Automaton Q Alphabet} {pick : Alphabet → Q}
    {E : Edges Q} (hchoice : ValidChoice A pick) (hterm : Terminal A pick E)
    {V : Finset Q} (hV : MinimumSink (edgeGraph E) V)
    {a : Alphabet} (hE : excluded A a ⊆ V) :
    MinimumSink (edgeGraph E) (preimage A a V) := by
  have hD : duplicate A a ⊆ V := by
    intro d hd
    have hne := excluded_nonempty_of_mem_duplicate hd
    exact terminal_candidate hterm hV.1
      (Candidate.initial a hne d hd) (hE (hchoice a hne)) hE
  have hcard := card_preimage_eq_of_excluded_duplicate_subset hE hD
  have hclosed : Closed (edgeGraph E) (preimage A a V) := by
    intro x hx y hxy
    apply (mem_preimage A a V y).mpr
    exact terminal_candidate hterm hV.1 (Candidate.image hxy a)
      ((mem_preimage A a V x).mp hx) hE
  exact minimumSink_of_closed_card_eq hV hclosed hcard

theorem completelyReachable_of_graphSound_stronglyConnected
    {A : Automaton Q Alphabet} {G : Graph Q} (hG : GraphSound A G)
    (hconn : ∀ x y : Q, Path G x y) : CompletelyReachable A := by
  classical
  by_contra hnot
  obtain ⟨W, hW⟩ := exists_maxUnreachable A hnot
  obtain ⟨x, hx⟩ := compl_nonempty_of_ne_univ hW.ne_univ
  obtain ⟨y, hy⟩ := hW.nonempty
  exact hG.path (hconn x y) W hW (Finset.mem_compl.mp hx) hy

/-- Preimage closure of the minimum sinks suffices for unreachable complements;
this statement is independent of how a terminal graph is constructed. -/
theorem minimumSink_compl_unreachable_of_preimage_closed
    {A : Automaton Q Alphabet} {G : Graph Q}
    (hpre : ∀ a V, MinimumSink G V → excluded A a ⊆ V →
      MinimumSink G (preimage A a V))
    {V : Finset Q} (hV : MinimumSink G V) : ¬ Reachable A Vᶜ :=
  minimum_compl_unreachable_of_preimage_closed A (MinimumSink G) hpre hV hV.1.1
    (fun C hC => hV.2 C hC.1)

/-- The common correctness argument for the old and current candidate schemes.
Only safety and unreachability of minimum-sink complements enter this step. -/
theorem correct_of_minimumSink_compl_unreachable [Nonempty Q]
    {A : Automaton Q Alphabet} {G : Graph Q} (hsafe : GraphSound A G)
    (hunreachable : ∀ V, MinimumSink G V → ¬ Reachable A Vᶜ) :
    (CompletelyReachable A ↔ ∀ x y : Q, Path G x y) ∧
    (∀ W : Finset Q, MaxUnreachable A W ↔ W.Nonempty ∧ MinimumSink G Wᶜ) := by
  classical
  obtain ⟨V, hV⟩ := exists_minimumSink G
  have proper : (¬ ∀ x y : Q, Path G x y) → V ≠ Finset.univ := by
    intro hnot heq
    exact hnot ((sink_univ_iff G).mp (heq ▸ hV.1))
  constructor
  · constructor
    · intro hcomplete
      by_contra hnot
      exact hunreachable V hV
        (hcomplete Vᶜ (compl_nonempty_of_ne_univ (proper hnot)))
    · exact completelyReachable_of_graphSound_stronglyConnected hsafe
  · intro W
    constructor
    · intro hW
      have hnot : ¬ ∀ x y : Q, Path G x y := by
        intro hconn
        exact hW.not_reachable
          (completelyReachable_of_graphSound_stronglyConnected hsafe hconn W hW.nonempty)
      have hmax := hW.max_card Vᶜ (compl_nonempty_of_ne_univ (proper hnot))
        (hunreachable V hV)
      have hsize : Wᶜ.card ≤ V.card := by
        have hsumW := Finset.card_add_card_compl W
        have hsumV := Finset.card_add_card_compl V
        omega
      exact ⟨hW.nonempty, minimumSink_of_nonempty_closed_card_le hV
        (compl_nonempty_of_ne_univ hW.ne_univ) (hsafe.closed_compl hW) hsize⟩
    · rintro ⟨hne, hWc⟩
      have hn : ¬ Reachable A W := by
        simpa only [compl_compl] using hunreachable Wᶜ hWc
      obtain ⟨U, hU⟩ := exists_maxUnreachable A (fun h => hn (h W hne))
      have hle := minimumSink_card_le_closed hWc
        (compl_nonempty_of_ne_univ hU.ne_univ) (hsafe.closed_compl hU)
      have hsumW := Finset.card_add_card_compl W
      have hsumU := Finset.card_add_card_compl U
      refine ⟨hne, hn, ?_⟩
      intro S hS hSn
      have hSU := hU.max_card S hS hSn
      omega

/-- Complements of terminal minimum sinks are unreachable. -/
theorem minimumSink_compl_unreachable {A : Automaton Q Alphabet} {pick : Alphabet → Q}
    {E : Edges Q} (hchoice : ValidChoice A pick) (hterm : Terminal A pick E)
    {V : Finset Q} (hV : MinimumSink (edgeGraph E) V) :
    ¬ Reachable A Vᶜ :=
  minimumSink_compl_unreachable_of_preimage_closed
    (fun _ _ hC hE => terminal_minimumSink_preimage hchoice hterm hC hE) hV

/-- The stronger certificate assertion uses the accepted-edge invariant. -/
theorem minimumSink_compl_maxUnreachable {A : Automaton Q Alphabet} {pick : Alphabet → Q}
    {E : Edges Q} (hchoice : ValidChoice A pick)
    (hrun : Run A pick E) (hterm : Terminal A pick E)
    {V : Finset Q} (hV : MinimumSink (edgeGraph E) V) (hproper : V ≠ Finset.univ) :
    MaxUnreachable A Vᶜ := by
  let : Nonempty Q := ⟨hV.1.1.choose⟩
  exact ((correct_of_minimumSink_compl_unreachable hrun.sound
    (fun _ hC => minimumSink_compl_unreachable hchoice hterm hC)).2 Vᶜ).mpr
    ⟨compl_nonempty_of_ne_univ hproper, by simpa only [compl_compl] using hV⟩

variable [Nonempty Q]

omit [DecidableEq Q] in
theorem terminal_minimumSink_ne_univ_of_not_connected
    {E : Edges Q} (hnot : ¬ ∀ x y : Q, Path (edgeGraph E) x y)
    {V : Finset Q} (hV : MinimumSink (edgeGraph E) V) : V ≠ Finset.univ := by
  intro heq
  apply hnot
  apply (sink_univ_iff (edgeGraph E)).mp
  simpa only [heq] using hV.1

theorem terminal_decision_correct {A : Automaton Q Alphabet} {pick : Alphabet → Q}
    {E : Edges Q} (hchoice : ValidChoice A pick)
    (hrun : Run A pick E) (hterm : Terminal A pick E) :
    CompletelyReachable A ↔ ∀ x y : Q, Path (edgeGraph E) x y :=
  (correct_of_minimumSink_compl_unreachable hrun.sound
    (fun _ hC => minimumSink_compl_unreachable hchoice hterm hC)).1

/-- Every maximum unreachable set is the complement of a minimum sink. -/
theorem maxUnreachable_compl_minimumSink {A : Automaton Q Alphabet} {pick : Alphabet → Q}
    {E : Edges Q} (hchoice : ValidChoice A pick)
    (hrun : Run A pick E) (hterm : Terminal A pick E)
    {W : Finset Q} (hW : MaxUnreachable A W) :
    MinimumSink (edgeGraph E) Wᶜ :=
  (((correct_of_minimumSink_compl_unreachable hrun.sound
    (fun _ hC => minimumSink_compl_unreachable hchoice hterm hC)).2 W).mp hW).2

/-- Mathematical correctness of any terminal run, including all certificates. -/
theorem terminal_run_correct {A : Automaton Q Alphabet} {pick : Alphabet → Q}
    {E : Edges Q} (hchoice : ValidChoice A pick)
    (hrun : Run A pick E) (hterm : Terminal A pick E) :
    (CompletelyReachable A ↔ ∀ x y : Q, Path (edgeGraph E) x y) ∧
    (∀ W : Finset Q,
      MaxUnreachable A W ↔ W.Nonempty ∧ MinimumSink (edgeGraph E) Wᶜ) :=
  correct_of_minimumSink_compl_unreachable hrun.sound
    (fun _ hC => minimumSink_compl_unreachable hchoice hterm hC)

/-- The abstract algorithm has a terminating execution with the asserted result. -/
theorem exists_correct_terminal_run (A : Automaton Q Alphabet) :
    ∃ (pick : Alphabet → Q) (E : Edges Q),
      ValidChoice A pick ∧ Run A pick E ∧ Terminal A pick E ∧
      (CompletelyReachable A ↔ ∀ x y : Q, Path (edgeGraph E) x y) ∧
      (∀ W : Finset Q,
        MaxUnreachable A W ↔ W.Nonempty ∧ MinimumSink (edgeGraph E) Wᶜ) := by
  obtain ⟨pick, hchoice⟩ := exists_validChoice A
  obtain ⟨E, hrun, hterm⟩ := exists_terminal_run A pick
  obtain ⟨hdecision, hcertificates⟩ := terminal_run_correct hchoice hrun hterm
  exact ⟨pick, E, hchoice, hrun, hterm, hdecision, hcertificates⟩

end CompleteReachability
