import Lean
import SphereTasks.Part5
import SphereProofs.M549

open Sphere.Tasks

example : M507 → M509 → M512 → M519 → M534 → M535 → M536 → M537 → M546 → M547 → M548 → M549 := @Sphere.Proofs.verifiedM549
#print axioms Sphere.Proofs.verifiedM549
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM549 | throwError "not a theorem Sphere.Proofs.verifiedM549"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M507"
    unless d.isConstOf `Sphere.Tasks.M507 do throwError "wrong parameter M507"
    let .forallE _ d t .default := t | throwError "expected explicit binder M509"
    unless d.isConstOf `Sphere.Tasks.M509 do throwError "wrong parameter M509"
    let .forallE _ d t .default := t | throwError "expected explicit binder M512"
    unless d.isConstOf `Sphere.Tasks.M512 do throwError "wrong parameter M512"
    let .forallE _ d t .default := t | throwError "expected explicit binder M519"
    unless d.isConstOf `Sphere.Tasks.M519 do throwError "wrong parameter M519"
    let .forallE _ d t .default := t | throwError "expected explicit binder M534"
    unless d.isConstOf `Sphere.Tasks.M534 do throwError "wrong parameter M534"
    let .forallE _ d t .default := t | throwError "expected explicit binder M535"
    unless d.isConstOf `Sphere.Tasks.M535 do throwError "wrong parameter M535"
    let .forallE _ d t .default := t | throwError "expected explicit binder M536"
    unless d.isConstOf `Sphere.Tasks.M536 do throwError "wrong parameter M536"
    let .forallE _ d t .default := t | throwError "expected explicit binder M537"
    unless d.isConstOf `Sphere.Tasks.M537 do throwError "wrong parameter M537"
    let .forallE _ d t .default := t | throwError "expected explicit binder M546"
    unless d.isConstOf `Sphere.Tasks.M546 do throwError "wrong parameter M546"
    let .forallE _ d t .default := t | throwError "expected explicit binder M547"
    unless d.isConstOf `Sphere.Tasks.M547 do throwError "wrong parameter M547"
    let .forallE _ d t .default := t | throwError "expected explicit binder M548"
    unless d.isConstOf `Sphere.Tasks.M548 do throwError "wrong parameter M548"
    unless t.isConstOf `Sphere.Tasks.M549 do throwError "wrong final target M549"
