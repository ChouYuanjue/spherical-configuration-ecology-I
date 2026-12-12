import Lean
import SphereTasks.Part8AB
import SphereProofs.M813

open Sphere.Tasks

example : M811 → M813 := @Sphere.Proofs.verifiedM813
#print axioms Sphere.Proofs.verifiedM813
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM813 | throwError "not a theorem Sphere.Proofs.verifiedM813"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M811"
    unless d.isConstOf `Sphere.Tasks.M811 do throwError "wrong parameter M811"
    unless t.isConstOf `Sphere.Tasks.M813 do throwError "wrong final target M813"
