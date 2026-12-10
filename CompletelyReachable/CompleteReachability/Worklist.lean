import CompleteReachability.Correctness

/-!
# Pending candidates

This abstract worklist model removes an applicable candidate before discarding
an internal target or inserting an edge from a state in its source component.
This list model retains repeated triples and permits any applicable removal.
Images are generated from the actual inserted endpoints. Every generated
candidate remains pending or has an established source-to-target path.
-/

noncomputable section

namespace CompleteReachability

universe u v
variable {Q : Type u} {Alphabet : Type v}

structure PendingCandidate (Q : Type u) (Alphabet : Type v) where
  source : Q
  target : Q
  letter : Alphabet

theorem path_of_edges_subset {E F : Edges Q} (hEF : E ⊆ F) {x y : Q}
    (h : Path (edgeGraph E) x y) : Path (edgeGraph F) x y := by
  exact Relation.ReflTransGen.mono (fun _ _ hedge => hEF hedge) _ _ h

private theorem pending_or_path_after_pop {E F : Edges Q} (hEF : E ⊆ F)
    {left right : List (PendingCandidate Q Alphabet)} {c d : PendingCandidate Q Alphabet}
    (hhandled : Path (edgeGraph F) c.source c.target)
    (h : d ∈ left ++ c :: right ∨ Path (edgeGraph E) d.source d.target) :
    d ∈ left ++ right ∨ Path (edgeGraph F) d.source d.target := by
  rcases h with hm | hp
  · rcases List.mem_append.mp hm with hl | hr
    · exact Or.inl (List.mem_append.mpr (Or.inl hl))
    · rcases List.mem_cons.mp hr with heq | hr
      · subst d
        exact Or.inr hhandled
      · exact Or.inl (List.mem_append.mpr (Or.inr hr))
  · exact Or.inr (path_of_edges_subset hEF hp)

variable [Fintype Q] [DecidableEq Q]

/-- The draft's applicability condition, also required for internal targets. -/
def Ready (A : Automaton Q Alphabet) (E : Edges Q)
    (c : PendingCandidate Q Alphabet) : Prop :=
  Sink (edgeGraph E) (component (edgeGraph E) c.source) ∧
    Eligible A (edgeGraph E) c.source c.letter

def PendingTerminal (A : Automaton Q Alphabet) (E : Edges Q)
    (pending : List (PendingCandidate Q Alphabet)) : Prop :=
  ¬ ∃ c ∈ pending, Ready A E c

def PendingValid (A : Automaton Q Alphabet) (pick : Alphabet → Q) (E : Edges Q)
    (pending : List (PendingCandidate Q Alphabet)) : Prop :=
  ∀ c ∈ pending, Candidate A pick (edgeGraph E) c.source c.target c.letter

/-- Removed candidates are accounted for by permanent paths. -/
def Covered (A : Automaton Q Alphabet) (pick : Alphabet → Q) (E : Edges Q)
    (pending : List (PendingCandidate Q Alphabet)) : Prop :=
  ∀ c : PendingCandidate Q Alphabet,
    Candidate A pick (edgeGraph E) c.source c.target c.letter →
    c ∈ pending ∨ Path (edgeGraph E) c.source c.target

theorem candidate_of_edges_subset {A : Automaton Q Alphabet} {pick : Alphabet → Q}
    {E F : Edges Q} (hEF : E ⊆ F) {s t : Q} {a : Alphabet}
    (h : Candidate A pick (edgeGraph E) s t a) :
    Candidate A pick (edgeGraph F) s t a := by
  cases h with
  | initial a hne d hd => exact Candidate.initial _ hne _ hd
  | image hedge a => exact Candidate.image (hEF hedge) a

/-- The pending-list stopping condition implies the graph stopping condition. -/
theorem Covered.terminal {A : Automaton Q Alphabet} {pick : Alphabet → Q}
    {E : Edges Q} {pending : List (PendingCandidate Q Alphabet)}
    (hcover : Covered A pick E pending) (hstop : PendingTerminal A E pending) :
    Terminal A pick E := by
  rintro ⟨s, t, a, hstep⟩
  rcases hcover ⟨s, t, a⟩ hstep.candidate with hpending | hpath
  · exact hstop ⟨⟨s, t, a⟩, hpending, hstep.sink, hstep.eligible⟩
  · exact hstep.external
      (closed_path hstep.sink.2.1 (mem_component_self (edgeGraph E) s) hpath)

variable [Fintype Alphabet]

/-- One initial record for each duplicated target of each letter. -/
def initialCandidates (A : Automaton Q Alphabet) (pick : Alphabet → Q) :
    List (PendingCandidate Q Alphabet) :=
  (Finset.univ : Finset Alphabet).toList.flatMap fun a =>
    (duplicate A a).toList.map fun d => ⟨pick a, d, a⟩

/-- One record per letter, using the endpoints actually inserted in the graph. -/
def imageCandidates (A : Automaton Q Alphabet) (s t : Q) :
    List (PendingCandidate Q Alphabet) :=
  (Finset.univ : Finset Alphabet).toList.map fun a => ⟨A.step a s, A.step a t, a⟩

/-- A finite execution; the natural-number index counts removed candidates. -/
inductive PendingRun (A : Automaton Q Alphabet) (pick : Alphabet → Q) :
    ℕ → Edges Q → List (PendingCandidate Q Alphabet) → Prop
  | start : PendingRun A pick 0 ∅ (initialCandidates A pick)
  | discard {k : ℕ} {E : Edges Q}
      {left right : List (PendingCandidate Q Alphabet)} {c : PendingCandidate Q Alphabet}
      (previous : PendingRun A pick k E (left ++ c :: right))
      (ready : Ready A E c) (inside : c.target ∈ component (edgeGraph E) c.source) :
      PendingRun A pick (k + 1) E (left ++ right)
  | accept {k : ℕ} {E : Edges Q}
      {left right : List (PendingCandidate Q Alphabet)} {c : PendingCandidate Q Alphabet}
      {u : Q} (previous : PendingRun A pick k E (left ++ c :: right))
      (step : Admissible A pick E c.source c.target c.letter)
      (representative : u ∈ component (edgeGraph E) c.source) :
      PendingRun A pick (k + 1) (insert (u, c.target) E)
        ((left ++ right) ++ imageCandidates A u c.target)

/-- Proven provenance and coverage of all initial and generated candidates. -/
theorem PendingRun.invariants {A : Automaton Q Alphabet} {pick : Alphabet → Q}
    {k : ℕ} {E : Edges Q} {pending : List (PendingCandidate Q Alphabet)}
    (h : PendingRun A pick k E pending) :
    Run A pick E ∧ PendingValid A pick E pending ∧ Covered A pick E pending := by
  classical
  induction h with
  | start =>
      refine ⟨Run.start, ?_, ?_⟩
      · intro c hc
        rcases List.mem_flatMap.mp hc with ⟨a, _, hmap⟩
        rcases List.mem_map.mp hmap with ⟨d, hd, heq⟩
        subst c
        have hdD := Finset.mem_toList.mp hd
        exact Candidate.initial a (excluded_nonempty_of_mem_duplicate hdD) d hdD
      · rintro ⟨s, t, a⟩ hc
        change Candidate A pick (edgeGraph ∅) s t a at hc
        cases hc with
        | initial a hne d hd =>
            exact Or.inl (List.mem_flatMap.mpr ⟨a, by simp,
              List.mem_map.mpr ⟨_, Finset.mem_toList.mpr hd, rfl⟩⟩)
        | image hedge a => simp [edgeGraph] at hedge
  | @discard k E left right c previous ready inside ih =>
      rcases ih with ⟨hrun, hvalid, hcover⟩
      refine ⟨hrun, ?_, ?_⟩
      · intro d hd
        rcases List.mem_append.mp hd with hl | hr
        · exact hvalid d (List.mem_append.mpr (Or.inl hl))
        · exact hvalid d
            (List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr hr))))
      · intro d hd
        exact pending_or_path_after_pop (Finset.Subset.refl E)
          (mem_component.mp inside).1 (hcover d hd)
  | @accept k E left right c u previous step representative ih =>
      rcases ih with ⟨hrun, hvalid, hcover⟩
      have hEF : E ⊆ insert (u, c.target) E := Finset.subset_insert _ _
      have hhandled : Path (edgeGraph (insert (u, c.target) E)) c.source c.target :=
        (path_of_edges_subset hEF (mem_component.mp representative).1).trans
          (path_of_edge (Finset.mem_insert_self _ _))
      refine ⟨Run.accept hrun step representative, ?_, ?_⟩
      · intro d hd
        rcases List.mem_append.mp hd with hold | hnew
        · have hbefore : d ∈ left ++ c :: right := by
            rcases List.mem_append.mp hold with hl | hr
            · exact List.mem_append.mpr (Or.inl hl)
            · exact List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr hr)))
          exact candidate_of_edges_subset hEF (hvalid d hbefore)
        · rcases List.mem_map.mp hnew with ⟨a, _, heq⟩
          subst d
          exact Candidate.image (Finset.mem_insert_self _ _) a
      · have hkeep : ∀ d : PendingCandidate Q Alphabet,
            Candidate A pick (edgeGraph E) d.source d.target d.letter →
            d ∈ (left ++ right) ++ imageCandidates A u c.target ∨
              Path (edgeGraph (insert (u, c.target) E)) d.source d.target := by
          intro d hd
          rcases pending_or_path_after_pop hEF hhandled (hcover d hd) with hm | hp
          · exact Or.inl (List.mem_append.mpr (Or.inl hm))
          · exact Or.inr hp
        rintro ⟨s, t, a⟩ hc
        change Candidate A pick (edgeGraph (insert (u, c.target) E)) s t a at hc
        cases hc with
        | initial a hne d hd =>
            exact hkeep ⟨pick a, _, a⟩ (Candidate.initial a hne _ hd)
        | @image x y hedge a =>
            rcases Finset.mem_insert.mp hedge with heq | hold
            · have hx : x = u := congrArg Prod.fst heq
              have hy : y = c.target := congrArg Prod.snd heq
              subst x
              subst y
              exact Or.inl (List.mem_append.mpr (Or.inr
                (List.mem_map.mpr ⟨a, by simp, rfl⟩)))
            · exact hkeep ⟨A.step a x, A.step a y, a⟩ (Candidate.image hold a)

/-- The latest draft's stopping rule gives the same decision and certificates. -/
theorem pending_run_correct [Nonempty Q] {A : Automaton Q Alphabet}
    {pick : Alphabet → Q} {k : ℕ} {E : Edges Q}
    {pending : List (PendingCandidate Q Alphabet)} (hchoice : ValidChoice A pick)
    (hrun : PendingRun A pick k E pending) (hstop : PendingTerminal A E pending) :
    (CompletelyReachable A ↔ ∀ x y : Q, Path (edgeGraph E) x y) ∧
    (∀ W : Finset Q,
      MaxUnreachable A W ↔ W.Nonempty ∧ MinimumSink (edgeGraph E) Wᶜ) := by
  obtain ⟨hgraph, _, hcover⟩ := hrun.invariants
  exact terminal_run_correct hchoice hgraph (hcover.terminal hstop)

end CompleteReachability
