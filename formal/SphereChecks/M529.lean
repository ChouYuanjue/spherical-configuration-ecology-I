import Lean
import SphereTasks.Part5
import SphereProofs.M529

open Sphere.Tasks

example : M501 → M507 → M509 → M512 → M521 → M523 → M524 → M526 → M527 → M529 := @Sphere.Proofs.verifiedM529
#print axioms Sphere.Proofs.verifiedM529
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM529 | throwError "not a theorem Sphere.Proofs.verifiedM529"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M501"
    unless d.isConstOf `Sphere.Tasks.M501 do throwError "wrong parameter M501"
    let .forallE _ d t .default := t | throwError "expected explicit binder M507"
    unless d.isConstOf `Sphere.Tasks.M507 do throwError "wrong parameter M507"
    let .forallE _ d t .default := t | throwError "expected explicit binder M509"
    unless d.isConstOf `Sphere.Tasks.M509 do throwError "wrong parameter M509"
    let .forallE _ d t .default := t | throwError "expected explicit binder M512"
    unless d.isConstOf `Sphere.Tasks.M512 do throwError "wrong parameter M512"
    let .forallE _ d t .default := t | throwError "expected explicit binder M521"
    unless d.isConstOf `Sphere.Tasks.M521 do throwError "wrong parameter M521"
    let .forallE _ d t .default := t | throwError "expected explicit binder M523"
    unless d.isConstOf `Sphere.Tasks.M523 do throwError "wrong parameter M523"
    let .forallE _ d t .default := t | throwError "expected explicit binder M524"
    unless d.isConstOf `Sphere.Tasks.M524 do throwError "wrong parameter M524"
    let .forallE _ d t .default := t | throwError "expected explicit binder M526"
    unless d.isConstOf `Sphere.Tasks.M526 do throwError "wrong parameter M526"
    let .forallE _ d t .default := t | throwError "expected explicit binder M527"
    unless d.isConstOf `Sphere.Tasks.M527 do throwError "wrong parameter M527"
    unless t.isConstOf `Sphere.Tasks.M529 do throwError "wrong final target M529"
