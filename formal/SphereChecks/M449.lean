import Lean
import SphereTasks.Part4
import SphereProofs.M449

open Sphere.Tasks

example : M401 → M449 := @Sphere.Proofs.verifiedM449
#print axioms Sphere.Proofs.verifiedM449
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM449 | throwError "not a theorem Sphere.Proofs.verifiedM449"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M401"
    unless d.isConstOf `Sphere.Tasks.M401 do throwError "wrong parameter M401"
    unless t.isConstOf `Sphere.Tasks.M449 do throwError "wrong final target M449"
