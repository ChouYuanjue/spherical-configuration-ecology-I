import Lean
import SphereTasks.Part4
import SphereProofs.M465

open Sphere.Tasks

example : M458 → M437 → M465 := @Sphere.Proofs.verifiedM465
#print axioms Sphere.Proofs.verifiedM465
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM465 | throwError "not a theorem Sphere.Proofs.verifiedM465"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M458"
    unless d.isConstOf `Sphere.Tasks.M458 do throwError "wrong parameter M458"
    let .forallE _ d t .default := t | throwError "expected explicit binder M437"
    unless d.isConstOf `Sphere.Tasks.M437 do throwError "wrong parameter M437"
    unless t.isConstOf `Sphere.Tasks.M465 do throwError "wrong final target M465"
