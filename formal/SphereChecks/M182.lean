import Lean
import SphereTasks.Part1TamAngles
import SphereTasks.Part1TamCases
import SphereProofs.M182

open Sphere.Tasks

example : M170 → M182 := @Sphere.Proofs.verifiedM182
#print axioms Sphere.Proofs.verifiedM182
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM182 | throwError "not a theorem Sphere.Proofs.verifiedM182"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M170"
    unless d.isConstOf `Sphere.Tasks.M170 do throwError "wrong parameter M170"
    unless t.isConstOf `Sphere.Tasks.M182 do throwError "wrong final target M182"
