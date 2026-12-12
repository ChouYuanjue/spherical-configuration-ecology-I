import Lean
import SphereTasks.Part1B
import SphereTasks.Part3
import SphereTasks.Part5
import SphereProofs.M567

open Sphere.Tasks

example : M122 → M124 → M309 → M320 → M501 → M514 → M566 → M567 := @Sphere.Proofs.verifiedM567
#print axioms Sphere.Proofs.verifiedM567
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM567 | throwError "not a theorem Sphere.Proofs.verifiedM567"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M122"
    unless d.isConstOf `Sphere.Tasks.M122 do throwError "wrong parameter M122"
    let .forallE _ d t .default := t | throwError "expected explicit binder M124"
    unless d.isConstOf `Sphere.Tasks.M124 do throwError "wrong parameter M124"
    let .forallE _ d t .default := t | throwError "expected explicit binder M309"
    unless d.isConstOf `Sphere.Tasks.M309 do throwError "wrong parameter M309"
    let .forallE _ d t .default := t | throwError "expected explicit binder M320"
    unless d.isConstOf `Sphere.Tasks.M320 do throwError "wrong parameter M320"
    let .forallE _ d t .default := t | throwError "expected explicit binder M501"
    unless d.isConstOf `Sphere.Tasks.M501 do throwError "wrong parameter M501"
    let .forallE _ d t .default := t | throwError "expected explicit binder M514"
    unless d.isConstOf `Sphere.Tasks.M514 do throwError "wrong parameter M514"
    let .forallE _ d t .default := t | throwError "expected explicit binder M566"
    unless d.isConstOf `Sphere.Tasks.M566 do throwError "wrong parameter M566"
    unless t.isConstOf `Sphere.Tasks.M567 do throwError "wrong final target M567"
