import Lean
import SphereTasks.Part4
import SphereProofs.M431

open Sphere.Tasks

example : M405 → M431 := @Sphere.Proofs.verifiedM431
#print axioms Sphere.Proofs.verifiedM431
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM431 | throwError "not a theorem Sphere.Proofs.verifiedM431"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M405"
    unless d.isConstOf `Sphere.Tasks.M405 do throwError "wrong parameter M405"
    unless t.isConstOf `Sphere.Tasks.M431 do throwError "wrong final target M431"
