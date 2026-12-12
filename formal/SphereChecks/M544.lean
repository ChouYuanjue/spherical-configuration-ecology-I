import Lean
import SphereTasks.Part5
import SphereProofs.M544

open Sphere.Tasks

example : M501 → M507 → M509 → M512 → M534 → M538 → M541 → M542 → M544 := @Sphere.Proofs.verifiedM544
#print axioms Sphere.Proofs.verifiedM544
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM544 | throwError "not a theorem Sphere.Proofs.verifiedM544"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M501"
    unless d.isConstOf `Sphere.Tasks.M501 do throwError "wrong parameter M501"
    let .forallE _ d t .default := t | throwError "expected explicit binder M507"
    unless d.isConstOf `Sphere.Tasks.M507 do throwError "wrong parameter M507"
    let .forallE _ d t .default := t | throwError "expected explicit binder M509"
    unless d.isConstOf `Sphere.Tasks.M509 do throwError "wrong parameter M509"
    let .forallE _ d t .default := t | throwError "expected explicit binder M512"
    unless d.isConstOf `Sphere.Tasks.M512 do throwError "wrong parameter M512"
    let .forallE _ d t .default := t | throwError "expected explicit binder M534"
    unless d.isConstOf `Sphere.Tasks.M534 do throwError "wrong parameter M534"
    let .forallE _ d t .default := t | throwError "expected explicit binder M538"
    unless d.isConstOf `Sphere.Tasks.M538 do throwError "wrong parameter M538"
    let .forallE _ d t .default := t | throwError "expected explicit binder M541"
    unless d.isConstOf `Sphere.Tasks.M541 do throwError "wrong parameter M541"
    let .forallE _ d t .default := t | throwError "expected explicit binder M542"
    unless d.isConstOf `Sphere.Tasks.M542 do throwError "wrong parameter M542"
    unless t.isConstOf `Sphere.Tasks.M544 do throwError "wrong final target M544"
