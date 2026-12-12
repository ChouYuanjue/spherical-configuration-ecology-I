import Lean
import SphereTasks.Part3
import SphereProofs.M317

open Sphere.Tasks

example : M303 → M317 := @Sphere.Proofs.verifiedM317
#print axioms Sphere.Proofs.verifiedM317
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM317 | throwError "not a theorem Sphere.Proofs.verifiedM317"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M303"
    unless d.isConstOf `Sphere.Tasks.M303 do throwError "wrong parameter M303"
    unless t.isConstOf `Sphere.Tasks.M317 do throwError "wrong final target M317"
