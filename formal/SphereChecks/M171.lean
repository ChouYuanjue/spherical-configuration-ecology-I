import Lean
import SphereTasks.Part1TamAngles
import SphereProofs.M171

open Sphere.Tasks

example : M170 → M178 → M171 := @Sphere.Proofs.verifiedM171
#print axioms Sphere.Proofs.verifiedM171
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM171 | throwError "not a theorem Sphere.Proofs.verifiedM171"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M170"
    unless d.isConstOf `Sphere.Tasks.M170 do throwError "wrong parameter M170"
    let .forallE _ d t .default := t | throwError "expected explicit binder M178"
    unless d.isConstOf `Sphere.Tasks.M178 do throwError "wrong parameter M178"
    unless t.isConstOf `Sphere.Tasks.M171 do throwError "wrong final target M171"
