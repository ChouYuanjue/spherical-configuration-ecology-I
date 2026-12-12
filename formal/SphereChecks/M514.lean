import Lean
import SphereTasks.Part5
import SphereProofs.M514

open Sphere.Tasks

example : M508 → M513 → M514 := @Sphere.Proofs.verifiedM514
#print axioms Sphere.Proofs.verifiedM514
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM514 | throwError "not a theorem Sphere.Proofs.verifiedM514"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M508"
    unless d.isConstOf `Sphere.Tasks.M508 do throwError "wrong parameter M508"
    let .forallE _ d t .default := t | throwError "expected explicit binder M513"
    unless d.isConstOf `Sphere.Tasks.M513 do throwError "wrong parameter M513"
    unless t.isConstOf `Sphere.Tasks.M514 do throwError "wrong final target M514"
