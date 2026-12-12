import Lean
import SphereTasks.Part3
import SphereProofs.M316

open Sphere.Tasks

example : M303 → M316 := @Sphere.Proofs.verifiedM316
#print axioms Sphere.Proofs.verifiedM316
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM316 | throwError "not a theorem Sphere.Proofs.verifiedM316"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M303"
    unless d.isConstOf `Sphere.Tasks.M303 do throwError "wrong parameter M303"
    unless t.isConstOf `Sphere.Tasks.M316 do throwError "wrong final target M316"
