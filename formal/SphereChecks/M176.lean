import Lean
import SphereTasks.Part1TamAngles
import SphereProofs.M176

open Sphere.Tasks

example : M175 → M176 := @Sphere.Proofs.verifiedM176
#print axioms Sphere.Proofs.verifiedM176
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM176 | throwError "not a theorem Sphere.Proofs.verifiedM176"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M175"
    unless d.isConstOf `Sphere.Tasks.M175 do throwError "wrong parameter M175"
    unless t.isConstOf `Sphere.Tasks.M176 do throwError "wrong final target M176"
