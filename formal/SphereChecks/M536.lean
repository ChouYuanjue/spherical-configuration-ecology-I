import Lean
import SphereTasks.Part5
import SphereProofs.M536

open Sphere.Tasks

example : M535 → M536 := @Sphere.Proofs.verifiedM536
#print axioms Sphere.Proofs.verifiedM536
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM536 | throwError "not a theorem Sphere.Proofs.verifiedM536"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M535"
    unless d.isConstOf `Sphere.Tasks.M535 do throwError "wrong parameter M535"
    unless t.isConstOf `Sphere.Tasks.M536 do throwError "wrong final target M536"
