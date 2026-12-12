import Lean
import SphereTasks.Part4
import SphereTasks.Part7
import SphereProofs.M734

open Sphere.Tasks

example : M416 → M423 → M426 → M428 → M734 := @Sphere.Proofs.verifiedM734
#print axioms Sphere.Proofs.verifiedM734
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM734 | throwError "not a theorem Sphere.Proofs.verifiedM734"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M416"
    unless d.isConstOf `Sphere.Tasks.M416 do throwError "wrong parameter M416"
    let .forallE _ d t .default := t | throwError "expected explicit binder M423"
    unless d.isConstOf `Sphere.Tasks.M423 do throwError "wrong parameter M423"
    let .forallE _ d t .default := t | throwError "expected explicit binder M426"
    unless d.isConstOf `Sphere.Tasks.M426 do throwError "wrong parameter M426"
    let .forallE _ d t .default := t | throwError "expected explicit binder M428"
    unless d.isConstOf `Sphere.Tasks.M428 do throwError "wrong parameter M428"
    unless t.isConstOf `Sphere.Tasks.M734 do throwError "wrong final target M734"
