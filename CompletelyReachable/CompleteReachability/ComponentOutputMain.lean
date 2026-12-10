import CompleteReachability.ComponentOutput
import CompleteReachability.Main

/-!
# The final list scan realizes the recognizer's output

The computational result stores component lists and a Boolean. Conversion to
finite sets below is only its mathematical interpretation. The computation
itself uses the cached list size and never enumerates subsets of states.
-/

namespace CompleteReachability.ComponentOutput

universe u v
variable {Q : Type u} {Alphabet : Type v}

structure ListOutput (Q : Type u) where
  accepted : Bool
  complements : List (List Q)

def finish (n : ℕ) (result : MinimumLists Q) : ListOutput Q :=
  if result.size = n then ⟨true, []⟩ else ⟨false, result.kept⟩

/-- The empty-list branch is unreachable for a valid nonempty SCC input. -/
def terminal (n : ℕ) (lists : List (List Q)) : ListOutput Q :=
  match (scan lists none).1 with
  | none => ⟨true, []⟩
  | some result => finish n result

variable [DecidableEq Q]

def ListOutput.view (result : ListOutput Q) : Main.Output Q :=
  ⟨result.accepted, (result.complements.map List.toFinset).toFinset⟩

variable [Fintype Q] [Nonempty Q]

theorem finish_view_eq {G : Graph Q} {lists : List (List Q)}
    (h : SinkLists G lists) {result : MinimumLists Q}
    (hresult : (scan lists none).1 = some result) :
    (finish (Fintype.card Q) result).view = Main.terminalOutput G := by
  classical
  have htest := scan_accept_iff h hresult
  have hsets := scan_exact_minimumSinks h hresult
  by_cases hsize : result.size = Fintype.card Q
  · have hconn := htest.mp hsize
    simp [finish, ListOutput.view, Main.terminalOutput, hsize, hconn]
  · have hconn : ¬ ∀ x y : Q, Path G x y := fun hc => hsize (htest.mpr hc)
    simp [finish, ListOutput.view, Main.terminalOutput, hsize, hconn, hsets]

/-- A literal list computation realizes the mathematical final output and
uses at most two state visits plus constant final-test work per state. -/
theorem terminal_realizes {G : Graph Q} {lists : List (List Q)}
    (h : SinkLists G lists) :
    (terminal (Fintype.card Q) lists).view = Main.terminalOutput G ∧
      (scan lists none).2 + 1 ≤ 2 * Fintype.card Q + 1 := by
  obtain ⟨result, hr, _, hw⟩ := select_sink_lists h
  refine ⟨?_, by omega⟩
  simpa only [terminal, hr] using finish_view_eq h hr

theorem terminal_entries_le {G : Graph Q} {lists : List (List Q)}
    (h : SinkLists G lists) :
    (terminal (Fintype.card Q) lists).complements.flatten.length ≤ Fintype.card Q := by
  obtain ⟨result, hr, _, _⟩ := select_sink_lists h
  have hentries : result.kept.flatten.length ≤ Fintype.card Q := by
    simpa only [hr, keptLists] using h.returned_entries_le
  simp only [terminal, hr, finish]
  split
  · simp
  · exact hentries

variable [Fintype Alphabet] [DecidableEq Alphabet]

omit [Fintype Alphabet] [DecidableEq Alphabet] in
theorem terminal_correct (A : Automaton Q Alphabet) {G : Graph Q}
    {lists : List (List Q)} (h : SinkLists G lists)
    (hdecision : CompletelyReachable A ↔ ∀ x y, Path G x y)
    (hcert : ∀ W : Finset Q,
      MaxUnreachable A W ↔ W.Nonempty ∧ MinimumSink G Wᶜ) :
    Main.CorrectOutput A (terminal (Fintype.card Q) lists).view := by
  rw [(terminal_realizes h).1]
  exact Main.terminal_output_correct A G hdecision hcert

end CompleteReachability.ComponentOutput
