import Lean
import SphereTasks.Part2
import SphereProofs.M216

open Sphere.Tasks

example : M203 → M216 := @Sphere.Proofs.verifiedM216
#print axioms Sphere.Proofs.verifiedM216
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM216 | throwError "not a theorem Sphere.Proofs.verifiedM216"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M203"
    unless d.isConstOf `Sphere.Tasks.M203 do throwError "wrong parameter M203"
    unless t.isConstOf `Sphere.Tasks.M216 do throwError "wrong final target M216"
