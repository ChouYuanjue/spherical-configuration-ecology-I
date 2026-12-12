import Lean
import SphereTasks.Part3
import SphereTasks.Part5
import SphereProofs.M583

open Sphere.Tasks

example : M351 → M501 → M583 := @Sphere.Proofs.verifiedM583
#print axioms Sphere.Proofs.verifiedM583
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM583 | throwError "not a theorem Sphere.Proofs.verifiedM583"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M351"
    unless d.isConstOf `Sphere.Tasks.M351 do throwError "wrong parameter M351"
    let .forallE _ d t .default := t | throwError "expected explicit binder M501"
    unless d.isConstOf `Sphere.Tasks.M501 do throwError "wrong parameter M501"
    unless t.isConstOf `Sphere.Tasks.M583 do throwError "wrong final target M583"
