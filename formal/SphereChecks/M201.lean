import Lean
import SphereTasks.Part2
import SphereProofs.M201

open Sphere.Tasks

example : M200 → M202 → M201 := @Sphere.Proofs.verifiedM201
#print axioms Sphere.Proofs.verifiedM201
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM201 | throwError "not a theorem Sphere.Proofs.verifiedM201"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M200"
    unless d.isConstOf `Sphere.Tasks.M200 do throwError "wrong parameter M200"
    let .forallE _ d t .default := t | throwError "expected explicit binder M202"
    unless d.isConstOf `Sphere.Tasks.M202 do throwError "wrong parameter M202"
    unless t.isConstOf `Sphere.Tasks.M201 do throwError "wrong final target M201"
