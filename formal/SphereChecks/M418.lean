import Lean
import SphereTasks.Part1B
import SphereTasks.Part4
import SphereProofs.M418

open Sphere.Tasks

example : M121 → M418 := @Sphere.Proofs.verifiedM418
#print axioms Sphere.Proofs.verifiedM418
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM418 | throwError "not a theorem Sphere.Proofs.verifiedM418"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M121"
    unless d.isConstOf `Sphere.Tasks.M121 do throwError "wrong parameter M121"
    unless t.isConstOf `Sphere.Tasks.M418 do throwError "wrong final target M418"
