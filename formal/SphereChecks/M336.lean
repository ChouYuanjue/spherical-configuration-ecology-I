import Lean
import SphereTasks.Part3
import SphereProofs.M336

open Sphere.Tasks

example : M307 → M335 → M336 := @Sphere.Proofs.verifiedM336
#print axioms Sphere.Proofs.verifiedM336
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM336 | throwError "not a theorem Sphere.Proofs.verifiedM336"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M307"
    unless d.isConstOf `Sphere.Tasks.M307 do throwError "wrong parameter M307"
    let .forallE _ d t .default := t | throwError "expected explicit binder M335"
    unless d.isConstOf `Sphere.Tasks.M335 do throwError "wrong parameter M335"
    unless t.isConstOf `Sphere.Tasks.M336 do throwError "wrong final target M336"
