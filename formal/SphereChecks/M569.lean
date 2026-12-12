import Lean
import SphereTasks.Part1B
import SphereTasks.Part3
import SphereTasks.Part5
import SphereProofs.M569

open Sphere.Tasks

example : M121 → M122 → M124 → M347 → M351 → M569 := @Sphere.Proofs.verifiedM569
#print axioms Sphere.Proofs.verifiedM569
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM569 | throwError "not a theorem Sphere.Proofs.verifiedM569"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M121"
    unless d.isConstOf `Sphere.Tasks.M121 do throwError "wrong parameter M121"
    let .forallE _ d t .default := t | throwError "expected explicit binder M122"
    unless d.isConstOf `Sphere.Tasks.M122 do throwError "wrong parameter M122"
    let .forallE _ d t .default := t | throwError "expected explicit binder M124"
    unless d.isConstOf `Sphere.Tasks.M124 do throwError "wrong parameter M124"
    let .forallE _ d t .default := t | throwError "expected explicit binder M347"
    unless d.isConstOf `Sphere.Tasks.M347 do throwError "wrong parameter M347"
    let .forallE _ d t .default := t | throwError "expected explicit binder M351"
    unless d.isConstOf `Sphere.Tasks.M351 do throwError "wrong parameter M351"
    unless t.isConstOf `Sphere.Tasks.M569 do throwError "wrong final target M569"
