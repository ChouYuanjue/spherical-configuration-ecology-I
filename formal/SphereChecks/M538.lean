import Lean
import SphereTasks.Part5
import SphereProofs.M538

open Sphere.Tasks

example : M537 → M538 := @Sphere.Proofs.verifiedM538
#print axioms Sphere.Proofs.verifiedM538
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM538 | throwError "not a theorem Sphere.Proofs.verifiedM538"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M537"
    unless d.isConstOf `Sphere.Tasks.M537 do throwError "wrong parameter M537"
    unless t.isConstOf `Sphere.Tasks.M538 do throwError "wrong final target M538"
