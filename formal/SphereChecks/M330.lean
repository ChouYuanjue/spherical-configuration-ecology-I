import Lean
import SphereTasks.Part3
import SphereProofs.M330

open Sphere.Tasks

example : M329 → M330 := @Sphere.Proofs.verifiedM330
#print axioms Sphere.Proofs.verifiedM330
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM330 | throwError "not a theorem Sphere.Proofs.verifiedM330"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M329"
    unless d.isConstOf `Sphere.Tasks.M329 do throwError "wrong parameter M329"
    unless t.isConstOf `Sphere.Tasks.M330 do throwError "wrong final target M330"
