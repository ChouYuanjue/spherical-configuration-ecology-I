import Lean
import SphereTasks.Part4
import SphereProofs.M433

open Sphere.Tasks

example : M407 → M433 := @Sphere.Proofs.verifiedM433
#print axioms Sphere.Proofs.verifiedM433
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM433 | throwError "not a theorem Sphere.Proofs.verifiedM433"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M407"
    unless d.isConstOf `Sphere.Tasks.M407 do throwError "wrong parameter M407"
    unless t.isConstOf `Sphere.Tasks.M433 do throwError "wrong final target M433"
