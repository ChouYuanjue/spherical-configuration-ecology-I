import Lean
import SphereTasks.Part5
import SphereProofs.M537

open Sphere.Tasks

example : M519 → M534 → M535 → M537 := @Sphere.Proofs.verifiedM537
#print axioms Sphere.Proofs.verifiedM537
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM537 | throwError "not a theorem Sphere.Proofs.verifiedM537"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M519"
    unless d.isConstOf `Sphere.Tasks.M519 do throwError "wrong parameter M519"
    let .forallE _ d t .default := t | throwError "expected explicit binder M534"
    unless d.isConstOf `Sphere.Tasks.M534 do throwError "wrong parameter M534"
    let .forallE _ d t .default := t | throwError "expected explicit binder M535"
    unless d.isConstOf `Sphere.Tasks.M535 do throwError "wrong parameter M535"
    unless t.isConstOf `Sphere.Tasks.M537 do throwError "wrong final target M537"
