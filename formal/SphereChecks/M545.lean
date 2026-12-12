import Lean
import SphereTasks.Part5
import SphereProofs.M545

open Sphere.Tasks

example : M507 → M534 → M535 → M537 → M545 := @Sphere.Proofs.verifiedM545
#print axioms Sphere.Proofs.verifiedM545
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM545 | throwError "not a theorem Sphere.Proofs.verifiedM545"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M507"
    unless d.isConstOf `Sphere.Tasks.M507 do throwError "wrong parameter M507"
    let .forallE _ d t .default := t | throwError "expected explicit binder M534"
    unless d.isConstOf `Sphere.Tasks.M534 do throwError "wrong parameter M534"
    let .forallE _ d t .default := t | throwError "expected explicit binder M535"
    unless d.isConstOf `Sphere.Tasks.M535 do throwError "wrong parameter M535"
    let .forallE _ d t .default := t | throwError "expected explicit binder M537"
    unless d.isConstOf `Sphere.Tasks.M537 do throwError "wrong parameter M537"
    unless t.isConstOf `Sphere.Tasks.M545 do throwError "wrong final target M545"
