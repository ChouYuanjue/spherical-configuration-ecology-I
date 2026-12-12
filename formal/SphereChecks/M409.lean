import Lean
import SphereTasks.Part1B
import SphereTasks.Part4
import SphereProofs.M409

open Sphere.Tasks

example : M405 → M407 → M408 → M121 → M122 → M409 := @Sphere.Proofs.verifiedM409
#print axioms Sphere.Proofs.verifiedM409
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM409 | throwError "not a theorem Sphere.Proofs.verifiedM409"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M405"
    unless d.isConstOf `Sphere.Tasks.M405 do throwError "wrong parameter M405"
    let .forallE _ d t .default := t | throwError "expected explicit binder M407"
    unless d.isConstOf `Sphere.Tasks.M407 do throwError "wrong parameter M407"
    let .forallE _ d t .default := t | throwError "expected explicit binder M408"
    unless d.isConstOf `Sphere.Tasks.M408 do throwError "wrong parameter M408"
    let .forallE _ d t .default := t | throwError "expected explicit binder M121"
    unless d.isConstOf `Sphere.Tasks.M121 do throwError "wrong parameter M121"
    let .forallE _ d t .default := t | throwError "expected explicit binder M122"
    unless d.isConstOf `Sphere.Tasks.M122 do throwError "wrong parameter M122"
    unless t.isConstOf `Sphere.Tasks.M409 do throwError "wrong final target M409"
