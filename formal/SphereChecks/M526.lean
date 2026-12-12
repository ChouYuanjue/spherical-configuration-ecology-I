import Lean
import SphereTasks.Part5
import SphereProofs.M526

open Sphere.Tasks

example : M522 → M523 → M524 → M525 → M526 := @Sphere.Proofs.verifiedM526
#print axioms Sphere.Proofs.verifiedM526
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM526 | throwError "not a theorem Sphere.Proofs.verifiedM526"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M522"
    unless d.isConstOf `Sphere.Tasks.M522 do throwError "wrong parameter M522"
    let .forallE _ d t .default := t | throwError "expected explicit binder M523"
    unless d.isConstOf `Sphere.Tasks.M523 do throwError "wrong parameter M523"
    let .forallE _ d t .default := t | throwError "expected explicit binder M524"
    unless d.isConstOf `Sphere.Tasks.M524 do throwError "wrong parameter M524"
    let .forallE _ d t .default := t | throwError "expected explicit binder M525"
    unless d.isConstOf `Sphere.Tasks.M525 do throwError "wrong parameter M525"
    unless t.isConstOf `Sphere.Tasks.M526 do throwError "wrong final target M526"
