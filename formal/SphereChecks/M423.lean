import Lean
import SphereTasks.Part1B
import SphereTasks.Part4
import SphereProofs.M423

open Sphere.Tasks

example : M405 → M416 → M421 → M422 → M121 → M122 → M423 := @Sphere.Proofs.verifiedM423
#print axioms Sphere.Proofs.verifiedM423
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM423 | throwError "not a theorem Sphere.Proofs.verifiedM423"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M405"
    unless d.isConstOf `Sphere.Tasks.M405 do throwError "wrong parameter M405"
    let .forallE _ d t .default := t | throwError "expected explicit binder M416"
    unless d.isConstOf `Sphere.Tasks.M416 do throwError "wrong parameter M416"
    let .forallE _ d t .default := t | throwError "expected explicit binder M421"
    unless d.isConstOf `Sphere.Tasks.M421 do throwError "wrong parameter M421"
    let .forallE _ d t .default := t | throwError "expected explicit binder M422"
    unless d.isConstOf `Sphere.Tasks.M422 do throwError "wrong parameter M422"
    let .forallE _ d t .default := t | throwError "expected explicit binder M121"
    unless d.isConstOf `Sphere.Tasks.M121 do throwError "wrong parameter M121"
    let .forallE _ d t .default := t | throwError "expected explicit binder M122"
    unless d.isConstOf `Sphere.Tasks.M122 do throwError "wrong parameter M122"
    unless t.isConstOf `Sphere.Tasks.M423 do throwError "wrong final target M423"
