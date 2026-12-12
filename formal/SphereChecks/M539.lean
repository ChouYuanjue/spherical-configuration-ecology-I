import Lean
import SphereTasks.Part5
import SphereProofs.M539

open Sphere.Tasks

example : M535 → M536 → M537 → M538 → M539 := @Sphere.Proofs.verifiedM539
#print axioms Sphere.Proofs.verifiedM539
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM539 | throwError "not a theorem Sphere.Proofs.verifiedM539"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M535"
    unless d.isConstOf `Sphere.Tasks.M535 do throwError "wrong parameter M535"
    let .forallE _ d t .default := t | throwError "expected explicit binder M536"
    unless d.isConstOf `Sphere.Tasks.M536 do throwError "wrong parameter M536"
    let .forallE _ d t .default := t | throwError "expected explicit binder M537"
    unless d.isConstOf `Sphere.Tasks.M537 do throwError "wrong parameter M537"
    let .forallE _ d t .default := t | throwError "expected explicit binder M538"
    unless d.isConstOf `Sphere.Tasks.M538 do throwError "wrong parameter M538"
    unless t.isConstOf `Sphere.Tasks.M539 do throwError "wrong final target M539"
