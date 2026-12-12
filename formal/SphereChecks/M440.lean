import Lean
import SphereTasks.Part4
import SphereProofs.M440

open Sphere.Tasks

example : M438 → M439 → M427 → M437 → M411 → M402 → M405 → M440 := @Sphere.Proofs.verifiedM440
#print axioms Sphere.Proofs.verifiedM440
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM440 | throwError "not a theorem Sphere.Proofs.verifiedM440"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M438"
    unless d.isConstOf `Sphere.Tasks.M438 do throwError "wrong parameter M438"
    let .forallE _ d t .default := t | throwError "expected explicit binder M439"
    unless d.isConstOf `Sphere.Tasks.M439 do throwError "wrong parameter M439"
    let .forallE _ d t .default := t | throwError "expected explicit binder M427"
    unless d.isConstOf `Sphere.Tasks.M427 do throwError "wrong parameter M427"
    let .forallE _ d t .default := t | throwError "expected explicit binder M437"
    unless d.isConstOf `Sphere.Tasks.M437 do throwError "wrong parameter M437"
    let .forallE _ d t .default := t | throwError "expected explicit binder M411"
    unless d.isConstOf `Sphere.Tasks.M411 do throwError "wrong parameter M411"
    let .forallE _ d t .default := t | throwError "expected explicit binder M402"
    unless d.isConstOf `Sphere.Tasks.M402 do throwError "wrong parameter M402"
    let .forallE _ d t .default := t | throwError "expected explicit binder M405"
    unless d.isConstOf `Sphere.Tasks.M405 do throwError "wrong parameter M405"
    unless t.isConstOf `Sphere.Tasks.M440 do throwError "wrong final target M440"
