import Lean
import SphereTasks.Part3
import SphereProofs.M346

open Sphere.Tasks

example : M336 → M338 → M307 → M346 := @Sphere.Proofs.verifiedM346
#print axioms Sphere.Proofs.verifiedM346
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM346 | throwError "not a theorem Sphere.Proofs.verifiedM346"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M336"
    unless d.isConstOf `Sphere.Tasks.M336 do throwError "wrong parameter M336"
    let .forallE _ d t .default := t | throwError "expected explicit binder M338"
    unless d.isConstOf `Sphere.Tasks.M338 do throwError "wrong parameter M338"
    let .forallE _ d t .default := t | throwError "expected explicit binder M307"
    unless d.isConstOf `Sphere.Tasks.M307 do throwError "wrong parameter M307"
    unless t.isConstOf `Sphere.Tasks.M346 do throwError "wrong final target M346"
