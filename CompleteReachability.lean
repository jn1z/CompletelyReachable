import CompleteReachability.WorklistTermination
import CompleteReachability.DraftV30
import CompleteReachability.OrbitCount
import CompleteReachability.OrbitStructure
import CompleteReachability.GraphBounds
import CompleteReachability.V30Run
import CompleteReachability.PermutationFold
import CompleteReachability.PartitionDoubling
import CompleteReachability.ActionStructure
import CompleteReachability.SparseAccounting
import CompleteReachability.Complexity
import CompleteReachability.LowerBound
import CompleteReachability.VerificationSCC
import CompleteReachability.VerificationComplete
import CompleteReachability.PreprocessingOrbit
import CompleteReachability.ComponentAccess
import CompleteReachability.ComponentMarkReset
import CompleteReachability.ComponentKStorage
import CompleteReachability.ComponentOutputMain
import CompleteReachability.ClosureImplementationSearchedRun
import CompleteReachability.ClosureImplementationSearchParent
import CompleteReachability.WitnessBlocks

/-!
# Recognizing Completely Reachable Automata in Linear Time

The project contains the mathematical criterion, sparse implementation, closure search,
parent forest, scheduler, preprocessing, and compact output realization.
The combined theorem verifies termination, exact output, and linear time and
word-space charges in the documented RAM model using a proved Tarjan SCC
routine. It requires no caller-supplied SCC correctness or resource contract.
The adaptive transition-query lower bound and mandatory
array allocation establish the matching worst-case lower bounds.

Run `lake env lean scripts/CheckAxioms.lean` for the dependency audit.
-/
