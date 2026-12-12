import Lean
import SphereTasks.Part1TamAngles
import SphereTasks.Part1TamCases
import SphereTasks.Part1TamLocal
import SphereProofs.M185

open Sphere.Tasks

example : M158 → M177 → M185 := @Sphere.Proofs.verifiedM185
#print axioms Sphere.Proofs.verifiedM185
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM185 | throwError "not a theorem Sphere.Proofs.verifiedM185"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M158"
    unless d.isConstOf `Sphere.Tasks.M158 do throwError "wrong parameter M158"
    let .forallE _ d t .default := t | throwError "expected explicit binder M177"
    unless d.isConstOf `Sphere.Tasks.M177 do throwError "wrong parameter M177"
    unless t.isConstOf `Sphere.Tasks.M185 do throwError "wrong final target M185"
