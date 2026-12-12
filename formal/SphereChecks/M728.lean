import Lean
import SphereTasks.Part4
import SphereTasks.Part7
import SphereProofs.M728

open Sphere.Tasks

example : M427 → M728 := @Sphere.Proofs.verifiedM728
#print axioms Sphere.Proofs.verifiedM728
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM728 | throwError "not a theorem Sphere.Proofs.verifiedM728"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M427"
    unless d.isConstOf `Sphere.Tasks.M427 do throwError "wrong parameter M427"
    unless t.isConstOf `Sphere.Tasks.M728 do throwError "wrong final target M728"
