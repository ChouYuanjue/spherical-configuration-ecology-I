import Lean
import SphereTasks.Part2
import SphereTasks.Part4
import SphereProofs.M450

open Sphere.Tasks

example : M202 → M201 → M450 := @Sphere.Proofs.verifiedM450
#print axioms Sphere.Proofs.verifiedM450
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM450 | throwError "not a theorem Sphere.Proofs.verifiedM450"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M202"
    unless d.isConstOf `Sphere.Tasks.M202 do throwError "wrong parameter M202"
    let .forallE _ d t .default := t | throwError "expected explicit binder M201"
    unless d.isConstOf `Sphere.Tasks.M201 do throwError "wrong parameter M201"
    unless t.isConstOf `Sphere.Tasks.M450 do throwError "wrong final target M450"
