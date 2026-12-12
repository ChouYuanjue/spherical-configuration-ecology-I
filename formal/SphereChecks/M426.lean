import Lean
import SphereTasks.Part3
import SphereTasks.Part4
import SphereProofs.M426

open Sphere.Tasks

example : M348 → M402 → M405 → M416 → M423 → M426 := @Sphere.Proofs.verifiedM426
#print axioms Sphere.Proofs.verifiedM426
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM426 | throwError "not a theorem Sphere.Proofs.verifiedM426"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M348"
    unless d.isConstOf `Sphere.Tasks.M348 do throwError "wrong parameter M348"
    let .forallE _ d t .default := t | throwError "expected explicit binder M402"
    unless d.isConstOf `Sphere.Tasks.M402 do throwError "wrong parameter M402"
    let .forallE _ d t .default := t | throwError "expected explicit binder M405"
    unless d.isConstOf `Sphere.Tasks.M405 do throwError "wrong parameter M405"
    let .forallE _ d t .default := t | throwError "expected explicit binder M416"
    unless d.isConstOf `Sphere.Tasks.M416 do throwError "wrong parameter M416"
    let .forallE _ d t .default := t | throwError "expected explicit binder M423"
    unless d.isConstOf `Sphere.Tasks.M423 do throwError "wrong parameter M423"
    unless t.isConstOf `Sphere.Tasks.M426 do throwError "wrong final target M426"
