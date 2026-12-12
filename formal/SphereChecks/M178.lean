import Lean
import SphereTasks.Part1TamAngles
import SphereProofs.M178

open Sphere.Tasks

example : M170 → M178 := @Sphere.Proofs.verifiedM178
#print axioms Sphere.Proofs.verifiedM178
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM178 | throwError "not a theorem Sphere.Proofs.verifiedM178"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M170"
    unless d.isConstOf `Sphere.Tasks.M170 do throwError "wrong parameter M170"
    unless t.isConstOf `Sphere.Tasks.M178 do throwError "wrong final target M178"
