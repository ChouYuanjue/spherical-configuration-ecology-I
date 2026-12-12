import Lean
import SphereTasks.Part1B
import SphereTasks.Part4
import SphereProofs.M408

open Sphere.Tasks

example : M121 → M122 → M408 := @Sphere.Proofs.verifiedM408
#print axioms Sphere.Proofs.verifiedM408
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM408 | throwError "not a theorem Sphere.Proofs.verifiedM408"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M121"
    unless d.isConstOf `Sphere.Tasks.M121 do throwError "wrong parameter M121"
    let .forallE _ d t .default := t | throwError "expected explicit binder M122"
    unless d.isConstOf `Sphere.Tasks.M122 do throwError "wrong parameter M122"
    unless t.isConstOf `Sphere.Tasks.M408 do throwError "wrong final target M408"
