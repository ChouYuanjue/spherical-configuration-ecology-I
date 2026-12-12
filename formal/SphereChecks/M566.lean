import Lean
import SphereTasks.Part3
import SphereTasks.Part5
import SphereProofs.M566

open Sphere.Tasks

example : M310 → M320 → M322 → M325 → M507 → M509 → M512 → M566 := @Sphere.Proofs.verifiedM566
#print axioms Sphere.Proofs.verifiedM566
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM566 | throwError "not a theorem Sphere.Proofs.verifiedM566"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M310"
    unless d.isConstOf `Sphere.Tasks.M310 do throwError "wrong parameter M310"
    let .forallE _ d t .default := t | throwError "expected explicit binder M320"
    unless d.isConstOf `Sphere.Tasks.M320 do throwError "wrong parameter M320"
    let .forallE _ d t .default := t | throwError "expected explicit binder M322"
    unless d.isConstOf `Sphere.Tasks.M322 do throwError "wrong parameter M322"
    let .forallE _ d t .default := t | throwError "expected explicit binder M325"
    unless d.isConstOf `Sphere.Tasks.M325 do throwError "wrong parameter M325"
    let .forallE _ d t .default := t | throwError "expected explicit binder M507"
    unless d.isConstOf `Sphere.Tasks.M507 do throwError "wrong parameter M507"
    let .forallE _ d t .default := t | throwError "expected explicit binder M509"
    unless d.isConstOf `Sphere.Tasks.M509 do throwError "wrong parameter M509"
    let .forallE _ d t .default := t | throwError "expected explicit binder M512"
    unless d.isConstOf `Sphere.Tasks.M512 do throwError "wrong parameter M512"
    unless t.isConstOf `Sphere.Tasks.M566 do throwError "wrong final target M566"
