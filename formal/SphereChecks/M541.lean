import Lean
import SphereTasks.Part5
import SphereProofs.M541

open Sphere.Tasks

example : M519 → M534 → M535 → M537 → M538 → M539 → M540 → M541 := @Sphere.Proofs.verifiedM541
#print axioms Sphere.Proofs.verifiedM541
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM541 | throwError "not a theorem Sphere.Proofs.verifiedM541"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M519"
    unless d.isConstOf `Sphere.Tasks.M519 do throwError "wrong parameter M519"
    let .forallE _ d t .default := t | throwError "expected explicit binder M534"
    unless d.isConstOf `Sphere.Tasks.M534 do throwError "wrong parameter M534"
    let .forallE _ d t .default := t | throwError "expected explicit binder M535"
    unless d.isConstOf `Sphere.Tasks.M535 do throwError "wrong parameter M535"
    let .forallE _ d t .default := t | throwError "expected explicit binder M537"
    unless d.isConstOf `Sphere.Tasks.M537 do throwError "wrong parameter M537"
    let .forallE _ d t .default := t | throwError "expected explicit binder M538"
    unless d.isConstOf `Sphere.Tasks.M538 do throwError "wrong parameter M538"
    let .forallE _ d t .default := t | throwError "expected explicit binder M539"
    unless d.isConstOf `Sphere.Tasks.M539 do throwError "wrong parameter M539"
    let .forallE _ d t .default := t | throwError "expected explicit binder M540"
    unless d.isConstOf `Sphere.Tasks.M540 do throwError "wrong parameter M540"
    unless t.isConstOf `Sphere.Tasks.M541 do throwError "wrong final target M541"
