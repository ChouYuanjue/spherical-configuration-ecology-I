import Lean
import SphereTasks.Part5
import SphereProofs.M542

open Sphere.Tasks

example : M534 → M535 → M539 → M541 → M542 := @Sphere.Proofs.verifiedM542
#print axioms Sphere.Proofs.verifiedM542
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM542 | throwError "not a theorem Sphere.Proofs.verifiedM542"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M534"
    unless d.isConstOf `Sphere.Tasks.M534 do throwError "wrong parameter M534"
    let .forallE _ d t .default := t | throwError "expected explicit binder M535"
    unless d.isConstOf `Sphere.Tasks.M535 do throwError "wrong parameter M535"
    let .forallE _ d t .default := t | throwError "expected explicit binder M539"
    unless d.isConstOf `Sphere.Tasks.M539 do throwError "wrong parameter M539"
    let .forallE _ d t .default := t | throwError "expected explicit binder M541"
    unless d.isConstOf `Sphere.Tasks.M541 do throwError "wrong parameter M541"
    unless t.isConstOf `Sphere.Tasks.M542 do throwError "wrong final target M542"
