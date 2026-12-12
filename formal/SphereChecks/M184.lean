import Lean
import SphereTasks.Part1TamAngles
import SphereTasks.Part1TamCases
import SphereProofs.M184

open Sphere.Tasks

example : M170 → M172 → M184 := @Sphere.Proofs.verifiedM184
#print axioms Sphere.Proofs.verifiedM184
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM184 | throwError "not a theorem Sphere.Proofs.verifiedM184"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M170"
    unless d.isConstOf `Sphere.Tasks.M170 do throwError "wrong parameter M170"
    let .forallE _ d t .default := t | throwError "expected explicit binder M172"
    unless d.isConstOf `Sphere.Tasks.M172 do throwError "wrong parameter M172"
    unless t.isConstOf `Sphere.Tasks.M184 do throwError "wrong final target M184"
