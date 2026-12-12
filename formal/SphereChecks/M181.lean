import Lean
import SphereTasks.Part1TamAngles
import SphereTasks.Part1TamCases
import SphereProofs.M181

open Sphere.Tasks

example : M170 → M181 := @Sphere.Proofs.verifiedM181
#print axioms Sphere.Proofs.verifiedM181
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM181 | throwError "not a theorem Sphere.Proofs.verifiedM181"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M170"
    unless d.isConstOf `Sphere.Tasks.M170 do throwError "wrong parameter M170"
    unless t.isConstOf `Sphere.Tasks.M181 do throwError "wrong final target M181"
