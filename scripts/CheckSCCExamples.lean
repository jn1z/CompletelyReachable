import CompleteReachability.SCCBackend

/-!
Executable checks for the indexed, direct-list SCC backend.  These exercise
the computed output and wrapper, independently of the general correctness
proofs.  Component order and the vertex order within a component are ignored.

Run with `lake env lean scripts/CheckSCCExamples.lean`.
-/

open CompleteReachability

namespace SCCExamples

#guard (SCCBackend.indexedParts ([] : List (Fin 0 × Fin 0))).isEmpty

def isolated : List (List (Fin 3)) :=
  SCCBackend.indexedParts []

#guard isolated.length == 3
#guard isolated.flatten.length == 3
#guard isolated.all (fun xs => xs.length == 1)

def loopParts : List (List (Fin 1)) :=
  SCCBackend.indexedParts [(0, 0), (0, 0)]

#guard loopParts == [[0]]
#guard (SCCBackend.succs [(0, 0), (0, 0)] (0 : Fin 1)).size == 2

/-- A nonsink two-vertex SCC points into a sink two-vertex SCC.  There is
also a one-vertex loop component and an isolated vertex. -/
def edges : List (Fin 6 × Fin 6) :=
  [(0, 0), (0, 1), (0, 1), (1, 0), (1, 2), (2, 2), (2, 3), (3, 2), (4, 4)]

def components : List (List (Fin 6)) := SCCBackend.indexedParts edges

def result : SCCIntegration.Result (Fin 6) := SCCIntegration.finish edges components

#guard components.length == 4
#guard components.flatten.length == 6
#guard result.owner 0 == result.owner 1
#guard result.owner 2 == result.owner 3
#guard result.owner 0 != result.owner 2
#guard result.owner 4 != result.owner 5
#guard !(result.sink 0) && !(result.sink 1)
#guard result.sink 2 && result.sink 3 && result.sink 4 && result.sink 5
#guard result.lists.length == 3
#guard result.lists.flatten.length == 4
#guard result.lists.flatten.all (fun q => q.val >= 2)

end SCCExamples
