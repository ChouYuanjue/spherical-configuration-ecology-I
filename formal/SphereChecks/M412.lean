import Lean
import SphereTasks.Part1B
import SphereTasks.Part4
import SphereProofs.M412

open Sphere.Tasks

example : M408 → M405 → M121 → M122 → M412 := @Sphere.Proofs.verifiedM412
#print axioms Sphere.Proofs.verifiedM412
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM412 | throwError "not a theorem Sphere.Proofs.verifiedM412"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M408"
    unless d.isConstOf `Sphere.Tasks.M408 do throwError "wrong parameter M408"
    let .forallE _ d t .default := t | throwError "expected explicit binder M405"
    unless d.isConstOf `Sphere.Tasks.M405 do throwError "wrong parameter M405"
    let .forallE _ d t .default := t | throwError "expected explicit binder M121"
    unless d.isConstOf `Sphere.Tasks.M121 do throwError "wrong parameter M121"
    let .forallE _ d t .default := t | throwError "expected explicit binder M122"
    unless d.isConstOf `Sphere.Tasks.M122 do throwError "wrong parameter M122"
    unless t.isConstOf `Sphere.Tasks.M412 do throwError "wrong final target M412"
