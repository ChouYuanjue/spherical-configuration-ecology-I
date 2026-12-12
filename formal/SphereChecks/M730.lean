import Lean
import SphereTasks.Part4
import SphereTasks.Part7
import SphereProofs.M730

open Sphere.Tasks

example : M428 → M429 → M430 → M431 → M730 := @Sphere.Proofs.verifiedM730
#print axioms Sphere.Proofs.verifiedM730
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM730 | throwError "not a theorem Sphere.Proofs.verifiedM730"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M428"
    unless d.isConstOf `Sphere.Tasks.M428 do throwError "wrong parameter M428"
    let .forallE _ d t .default := t | throwError "expected explicit binder M429"
    unless d.isConstOf `Sphere.Tasks.M429 do throwError "wrong parameter M429"
    let .forallE _ d t .default := t | throwError "expected explicit binder M430"
    unless d.isConstOf `Sphere.Tasks.M430 do throwError "wrong parameter M430"
    let .forallE _ d t .default := t | throwError "expected explicit binder M431"
    unless d.isConstOf `Sphere.Tasks.M431 do throwError "wrong parameter M431"
    unless t.isConstOf `Sphere.Tasks.M730 do throwError "wrong final target M730"
