import Lean
import SphereTasks.Part2
import SphereProofs.M213

open Sphere.Tasks

example : M203 → M210 → M213 := @Sphere.Proofs.verifiedM213
#print axioms Sphere.Proofs.verifiedM213
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM213 | throwError "not a theorem Sphere.Proofs.verifiedM213"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M203"
    unless d.isConstOf `Sphere.Tasks.M203 do throwError "wrong parameter M203"
    let .forallE _ d t .default := t | throwError "expected explicit binder M210"
    unless d.isConstOf `Sphere.Tasks.M210 do throwError "wrong parameter M210"
    unless t.isConstOf `Sphere.Tasks.M213 do throwError "wrong final target M213"
