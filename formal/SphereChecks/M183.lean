import Lean
import SphereTasks.Part1TamAngles
import SphereTasks.Part1TamCases
import SphereProofs.M183

open Sphere.Tasks

example : M170 → M178 → M183 := @Sphere.Proofs.verifiedM183
#print axioms Sphere.Proofs.verifiedM183
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM183 | throwError "not a theorem Sphere.Proofs.verifiedM183"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M170"
    unless d.isConstOf `Sphere.Tasks.M170 do throwError "wrong parameter M170"
    let .forallE _ d t .default := t | throwError "expected explicit binder M178"
    unless d.isConstOf `Sphere.Tasks.M178 do throwError "wrong parameter M178"
    unless t.isConstOf `Sphere.Tasks.M183 do throwError "wrong final target M183"
