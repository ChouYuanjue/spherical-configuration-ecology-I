import Lean
import SphereTasks.Part3
import SphereProofs.M309

open Sphere.Tasks

example : M303 → M308 → M309 := @Sphere.Proofs.verifiedM309
#print axioms Sphere.Proofs.verifiedM309
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM309 | throwError "not a theorem Sphere.Proofs.verifiedM309"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M303"
    unless d.isConstOf `Sphere.Tasks.M303 do throwError "wrong parameter M303"
    let .forallE _ d t .default := t | throwError "expected explicit binder M308"
    unless d.isConstOf `Sphere.Tasks.M308 do throwError "wrong parameter M308"
    unless t.isConstOf `Sphere.Tasks.M309 do throwError "wrong final target M309"
