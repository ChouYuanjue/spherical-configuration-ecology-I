import Lean
import SphereTasks.Part4
import SphereProofs.M452

open Sphere.Tasks

example : M443 → M444 → M448 → M449 → M450 → M451 → M402 → M401 → M442 → M452 := @Sphere.Proofs.verifiedM452
#print axioms Sphere.Proofs.verifiedM452
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM452 | throwError "not a theorem Sphere.Proofs.verifiedM452"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M443"
    unless d.isConstOf `Sphere.Tasks.M443 do throwError "wrong parameter M443"
    let .forallE _ d t .default := t | throwError "expected explicit binder M444"
    unless d.isConstOf `Sphere.Tasks.M444 do throwError "wrong parameter M444"
    let .forallE _ d t .default := t | throwError "expected explicit binder M448"
    unless d.isConstOf `Sphere.Tasks.M448 do throwError "wrong parameter M448"
    let .forallE _ d t .default := t | throwError "expected explicit binder M449"
    unless d.isConstOf `Sphere.Tasks.M449 do throwError "wrong parameter M449"
    let .forallE _ d t .default := t | throwError "expected explicit binder M450"
    unless d.isConstOf `Sphere.Tasks.M450 do throwError "wrong parameter M450"
    let .forallE _ d t .default := t | throwError "expected explicit binder M451"
    unless d.isConstOf `Sphere.Tasks.M451 do throwError "wrong parameter M451"
    let .forallE _ d t .default := t | throwError "expected explicit binder M402"
    unless d.isConstOf `Sphere.Tasks.M402 do throwError "wrong parameter M402"
    let .forallE _ d t .default := t | throwError "expected explicit binder M401"
    unless d.isConstOf `Sphere.Tasks.M401 do throwError "wrong parameter M401"
    let .forallE _ d t .default := t | throwError "expected explicit binder M442"
    unless d.isConstOf `Sphere.Tasks.M442 do throwError "wrong parameter M442"
    unless t.isConstOf `Sphere.Tasks.M452 do throwError "wrong final target M452"
