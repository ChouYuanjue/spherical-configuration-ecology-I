import Lean
import SphereTasks.Part3
import SphereProofs.M354

open Sphere.Tasks

example : M353 → M354 := @Sphere.Proofs.verifiedM354
#print axioms Sphere.Proofs.verifiedM354
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM354 | throwError "not a theorem Sphere.Proofs.verifiedM354"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M353"
    unless d.isConstOf `Sphere.Tasks.M353 do throwError "wrong parameter M353"
    unless t.isConstOf `Sphere.Tasks.M354 do throwError "wrong final target M354"
