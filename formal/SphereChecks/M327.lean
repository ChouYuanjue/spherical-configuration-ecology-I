import Lean
import SphereTasks.Part3
import SphereProofs.M327

open Sphere.Tasks

example : M306 → M327 := @Sphere.Proofs.verifiedM327
#print axioms Sphere.Proofs.verifiedM327
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM327 | throwError "not a theorem Sphere.Proofs.verifiedM327"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M306"
    unless d.isConstOf `Sphere.Tasks.M306 do throwError "wrong parameter M306"
    unless t.isConstOf `Sphere.Tasks.M327 do throwError "wrong final target M327"
