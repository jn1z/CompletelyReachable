import CompleteReachability
import Lean

/-!
# Audit the foundations used by the project

Every public, private, and generated declaration in the project and vendored
Lasso namespaces is checked. This includes unused custom axioms and definitions containing unfinished
proofs, as well as theorems. The permitted dependencies are Lean's standard
propositional extensionality, classical choice, and quotient soundness axioms.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut declarations : Nat := 0
  let mut theorems : Nat := 0
  let mut vendorDeclarations : Nat := 0
  let mut vendorTheorems : Nat := 0
  let mut failures : Array (Name × Array Name) := #[]
  for (name, info) in env.constants do
    let project := (`CompleteReachability).isPrefixOf name ||
      name.toString.startsWith "_private.CompleteReachability."
    let vendor := (`Lasso).isPrefixOf name ||
      name.toString.startsWith "_private.Lasso."
    if project || vendor then
      if project then
        declarations := declarations + 1
        if info.isTheorem then
          theorems := theorems + 1
      else
        vendorDeclarations := vendorDeclarations + 1
        if info.isTheorem then
          vendorTheorems := vendorTheorems + 1
      let axioms ← collectAxioms name
      let unexpected := axioms.filter fun a =>
        !#[`propext, `Classical.choice, `Quot.sound].contains a
      unless unexpected.isEmpty do
        failures := failures.push (name, unexpected)
  unless failures.isEmpty do
    throwError "Unexpected axiom dependencies: {failures}"
  if theorems == 0 then
    throwError "No project theorems were found."
  logInfo m!"Audited {declarations} project declarations, including {theorems} theorem declarations: only standard Lean foundations."
  logInfo m!"Audited {vendorDeclarations} vendored Lasso declarations, including {vendorTheorems} theorem declarations: only standard Lean foundations."
