import Lean
import SphereTasks.Part2
import SphereTasks.Part4
import SphereProofs.M459

open Sphere.Tasks

example : M406 → M205 → M459 := @Sphere.Proofs.verifiedM459
#print axioms Sphere.Proofs.verifiedM459
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM459 | throwError "not a theorem Sphere.Proofs.verifiedM459"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M406"
    unless d.isConstOf `Sphere.Tasks.M406 do throwError "wrong parameter M406"
    let .forallE _ d t .default := t | throwError "expected explicit binder M205"
    unless d.isConstOf `Sphere.Tasks.M205 do throwError "wrong parameter M205"
    unless t.isConstOf `Sphere.Tasks.M459 do throwError "wrong final target M459"
