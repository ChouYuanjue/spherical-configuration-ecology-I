import Lean
import SphereTasks.Part6
import SphereProofs.M604

open Sphere.Tasks

example : M601 → M604 := @Sphere.Proofs.verifiedM604
#print axioms Sphere.Proofs.verifiedM604
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM604 | throwError "not a theorem Sphere.Proofs.verifiedM604"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M601"
    unless d.isConstOf `Sphere.Tasks.M601 do throwError "wrong parameter M601"
    unless t.isConstOf `Sphere.Tasks.M604 do throwError "wrong final target M604"
