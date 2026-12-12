import Lean
import SphereTasks.Part4
import SphereTasks.Part7
import SphereProofs.M729

open Sphere.Tasks

example : M428 → M429 → M430 → M431 → M432 → M729 := @Sphere.Proofs.verifiedM729
#print axioms Sphere.Proofs.verifiedM729
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM729 | throwError "not a theorem Sphere.Proofs.verifiedM729"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M428"
    unless d.isConstOf `Sphere.Tasks.M428 do throwError "wrong parameter M428"
    let .forallE _ d t .default := t | throwError "expected explicit binder M429"
    unless d.isConstOf `Sphere.Tasks.M429 do throwError "wrong parameter M429"
    let .forallE _ d t .default := t | throwError "expected explicit binder M430"
    unless d.isConstOf `Sphere.Tasks.M430 do throwError "wrong parameter M430"
    let .forallE _ d t .default := t | throwError "expected explicit binder M431"
    unless d.isConstOf `Sphere.Tasks.M431 do throwError "wrong parameter M431"
    let .forallE _ d t .default := t | throwError "expected explicit binder M432"
    unless d.isConstOf `Sphere.Tasks.M432 do throwError "wrong parameter M432"
    unless t.isConstOf `Sphere.Tasks.M729 do throwError "wrong final target M729"
