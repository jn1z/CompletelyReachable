import CompleteReachability.Core
import CompleteReachability.Graph
import Mathlib.Data.Fintype.Prod

/-!
# Candidate edges and abstract runs

A run records the accepted edges of the mathematical algorithm. Candidate
lists and queue records do not enter this specification. An admissible step
accepts an eligible external candidate from a sink component and inserts
an edge from any state of that component, as in Algorithm 1 of the note.
-/

namespace CompleteReachability

universe u v
variable {Q : Type u} {Alphabet : Type v} [Fintype Q] [DecidableEq Q]

/-- The selected initial source is excluded whenever the letter is singular. -/
def ValidChoice (A : Automaton Q Alphabet) (pick : Alphabet → Q) : Prop :=
  ∀ a, (excluded A a).Nonempty → pick a ∈ excluded A a

theorem exists_validChoice [Nonempty Q] (A : Automaton Q Alphabet) :
    ∃ pick : Alphabet → Q, ValidChoice A pick := by
  classical
  let pick : Alphabet → Q := fun a =>
    if h : (excluded A a).Nonempty then h.choose else Classical.choice ‹Nonempty Q›
  refine ⟨pick, ?_⟩
  intro a ha
  simp only [pick, dite_eq_left ha]
  exact ha.choose_spec

/-- Initial candidates and letter images of the actual accepted edges. -/
inductive Candidate (A : Automaton Q Alphabet) (pick : Alphabet → Q) (G : Graph Q) :
    Q → Q → Alphabet → Prop
  | initial (a : Alphabet) (hne : (excluded A a).Nonempty)
      (d : Q) (hd : d ∈ duplicate A a) :
      Candidate A pick G (pick a) d a
  | image {x y : Q} (hxy : G x y) (a : Alphabet) :
      Candidate A pick G (A.step a x) (A.step a y) a

/-- All excluded states lie in the source component. -/
def Eligible (A : Automaton Q Alphabet) (G : Graph Q) (x : Q) (a : Alphabet) : Prop :=
  excluded A a ⊆ component G x

/-- An edge preserves the complement of every maximum unreachable set. -/
def EdgeSound (A : Automaton Q Alphabet) (x y : Q) : Prop :=
  ∀ W : Finset Q, MaxUnreachable A W → x ∉ W → y ∉ W

def GraphSound (A : Automaton Q Alphabet) (G : Graph Q) : Prop :=
  ∀ ⦃x y : Q⦄, G x y → EdgeSound A x y

/-- A reachability-preserving map transports a safe implication relative to
each maximal witness contained in its image. -/
theorem EdgeSound.image_of_preserves_reachable {A : Automaton Q Alphabet}
    {f : Q → Q} {s t : Q} (hst : EdgeSound A s t)
    (hreach : ∀ S, Reachable A S → Reachable A (S.image f))
    {W : Finset Q} (hW : MaxUnreachable A W) (hsub : W ⊆ Finset.univ.image f) :
    f s ∉ W → f t ∉ W := by
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
    hst _ (hW.preimage_of_preserves_reachable hreach hsub)

theorem GraphSound.closed_compl {A : Automaton Q Alphabet} {G : Graph Q}
    (hG : GraphSound A G) {W : Finset Q} (hW : MaxUnreachable A W) :
    Closed G Wᶜ := by
  intro x hx y hxy
  exact Finset.mem_compl.mpr (hG hxy W hW (Finset.mem_compl.mp hx))

/-- Safe implications compose along every directed path. -/
theorem GraphSound.path {A : Automaton Q Alphabet} {G : Graph Q}
    (hG : GraphSound A G) {x y : Q} (hxy : Path G x y) : EdgeSound A x y := by
  intro W hW hx
  exact Finset.mem_compl.mp
    (closed_path (hG.closed_compl hW) (Finset.mem_compl.mpr hx) hxy)

theorem eligible_disjoint {A : Automaton Q Alphabet} {G : Graph Q}
    {x : Q} {a : Alphabet} (hG : GraphSound A G) (helig : Eligible A G x a)
    {W : Finset Q} (hW : MaxUnreachable A W) (hx : x ∉ W) :
    Disjoint (excluded A a) W :=
  Finset.subset_compl_iff_disjoint_right.mp
    (helig.trans (component_subset_of_mem (hG.closed_compl hW) (Finset.mem_compl.mpr hx)))

/-- The two generation rules preserve the accepted-edge invariant. -/
theorem candidate_sound {A : Automaton Q Alphabet} {pick : Alphabet → Q} {G : Graph Q}
    (hG : GraphSound A G)
    {x y : Q} {a : Alphabet} (hc : Candidate A pick G x y a)
    (helig : Eligible A G x a) : EdgeSound A x y := by
  cases hc with
  | initial a hne d hd =>
      intro W hW hx hdW
      have havoid := eligible_disjoint hG helig hW hx
      exact (Finset.disjoint_left.mp (hW.disjoint_duplicate havoid)) hd hdW
  | @image x y hxy a =>
      intro W hW hx
      exact (hG hxy).image_of_preserves_reachable (fun _ h => reachable_image h a)
        hW (disjoint_compl_left_iff.mp (eligible_disjoint hG helig hW hx)) hx

/-- Moving the source of a sound edge within its SCC preserves soundness. -/
theorem representative_edge_sound {A : Automaton Q Alphabet} {G : Graph Q}
    (hG : GraphSound A G) {x y u : Q} (hxy : EdgeSound A x y)
    (hu : u ∈ component G x) : EdgeSound A u y := by
  intro W hW huW
  exact hxy W hW (hG.path (mem_component.mp hu).2 W hW huW)

abbrev Edges (Q : Type u) := Finset (Q × Q)

def edgeGraph (E : Edges Q) : Graph Q := fun x y => (x, y) ∈ E

/-- A candidate with an external target and an eligible source sink. -/
structure Admissible (A : Automaton Q Alphabet) (pick : Alphabet → Q)
    (E : Edges Q) (x y : Q) (a : Alphabet) : Prop where
  candidate : Candidate A pick (edgeGraph E) x y a
  eligible : Eligible A (edgeGraph E) x a
  sink : Sink (edgeGraph E) (component (edgeGraph E) x)
  external : y ∉ component (edgeGraph E) x

/-- Runs may replace an admissible candidate's source by any state in its SCC. -/
inductive Run (A : Automaton Q Alphabet) (pick : Alphabet → Q) : Edges Q → Prop
  | start : Run A pick ∅
  | accept {E : Edges Q} {x y u : Q} {a : Alphabet}
      (previous : Run A pick E) (step : Admissible A pick E x y a)
      (hu : u ∈ component (edgeGraph E) x) :
      Run A pick (insert (u, y) E)

def CanStep (A : Automaton Q Alphabet) (pick : Alphabet → Q) (E : Edges Q) : Prop :=
  ∃ x y a, Admissible A pick E x y a

def Terminal (A : Automaton Q Alphabet) (pick : Alphabet → Q) (E : Edges Q) : Prop :=
  ¬ CanStep A pick E

theorem Admissible.representative_not_mem {A : Automaton Q Alphabet}
    {pick : Alphabet → Q} {E : Edges Q} {x y u : Q} {a : Alphabet}
    (h : Admissible A pick E x y a) (hu : u ∈ component (edgeGraph E) x) :
    (u, y) ∉ E := by
  intro huy
  exact h.external (h.sink.2.1 u hu y huy)

theorem Admissible.not_mem {A : Automaton Q Alphabet} {pick : Alphabet → Q}
    {E : Edges Q} {x y : Q} {a : Alphabet} (h : Admissible A pick E x y a) :
    (x, y) ∉ E :=
  h.representative_not_mem (mem_component_self (edgeGraph E) x)

theorem Admissible.representative_card_insert {A : Automaton Q Alphabet}
    {pick : Alphabet → Q} {E : Edges Q} {x y u : Q} {a : Alphabet}
    (h : Admissible A pick E x y a) (hu : u ∈ component (edgeGraph E) x) :
    (insert (u, y) E).card = E.card + 1 :=
  Finset.card_insert_of_notMem (h.representative_not_mem hu)

theorem Admissible.card_insert {A : Automaton Q Alphabet} {pick : Alphabet → Q}
    {E : Edges Q} {x y : Q} {a : Alphabet} (h : Admissible A pick E x y a) :
    (insert (x, y) E).card = E.card + 1 :=
  Finset.card_insert_of_notMem h.not_mem

theorem Run.sound {A : Automaton Q Alphabet} {pick : Alphabet → Q} {E : Edges Q}
    (h : Run A pick E) :
    GraphSound A (edgeGraph E) := by
  induction h with
  | start =>
      intro x y hxy
      simp [edgeGraph] at hxy
  | @accept E x y u a previous step hu ih =>
      have hnew := representative_edge_sound ih
        (candidate_sound ih step.candidate step.eligible) hu
      intro s t hst
      rcases Finset.mem_insert.mp hst with heq | hold
      · have hs : s = u := congrArg Prod.fst heq
        have ht : t = y := congrArg Prod.snd heq
        simpa only [hs, ht] using hnew
      · exact ih hold

/-- At a terminal graph, every eligible generated candidate stays in its sink. -/
theorem terminal_candidate {A : Automaton Q Alphabet} {pick : Alphabet → Q} {E : Edges Q}
    (hterm : Terminal A pick E) {V : Finset Q} (hV : Sink (edgeGraph E) V)
    {x y : Q} {a : Alphabet} (hc : Candidate A pick (edgeGraph E) x y a)
    (hx : x ∈ V) (hE : excluded A a ⊆ V) : y ∈ V := by
  classical
  by_contra hy
  have hcomp : component (edgeGraph E) x = V := hV.component_eq hx
  apply hterm
  refine ⟨x, y, a, hc, ?_, ?_, ?_⟩
  · simpa only [Eligible, hcomp] using hE
  · simpa only [hcomp] using hV
  · simpa only [hcomp] using hy

/-- Every abstract run can be extended to a terminal run.

Strict growth of edge sets is well-founded because the state set is finite.
Each recursive step continues the current run by inserting a new edge.
-/
theorem exists_terminal_extension {A : Automaton Q Alphabet} {pick : Alphabet → Q}
    {E : Edges Q} (hE : Run A pick E) :
    ∃ F : Edges Q, E ⊆ F ∧ Run A pick F ∧ Terminal A pick F := by
  classical
  revert hE
  induction E using WellFoundedGT.induction with
  | ind E ih =>
      intro hE
      by_cases ht : Terminal A pick E
      · exact ⟨E, Finset.Subset.refl E, hE, ht⟩
      · obtain ⟨x, y, a, hs⟩ := Classical.not_not.mp ht
        obtain ⟨F, hsub, hrun, hterm⟩ :=
          ih _ (Finset.ssubset_insert hs.not_mem)
            (Run.accept hE hs (mem_component_self (edgeGraph E) x))
        exact ⟨F, (Finset.subset_insert _ _).trans hsub, hrun, hterm⟩

theorem exists_terminal_run (A : Automaton Q Alphabet) (pick : Alphabet → Q) :
    ∃ E : Edges Q, Run A pick E ∧ Terminal A pick E := by
  obtain ⟨E, _, hrun, hterm⟩ :=
    exists_terminal_extension (Run.start : Run A pick ∅)
  exact ⟨E, hrun, hterm⟩

end CompleteReachability
