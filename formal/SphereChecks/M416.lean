import Lean
import SphereTasks.Part4
import SphereProofs.M416

open Sphere.Tasks

example : M405 → M416 := @Sphere.Proofs.verifiedM416
#print axioms Sphere.Proofs.verifiedM416
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM416 | throwError "not a theorem Sphere.Proofs.verifiedM416"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M405"
    unless d.isConstOf `Sphere.Tasks.M405 do throwError "wrong parameter M405"
    unless t.isConstOf `Sphere.Tasks.M416 do throwError "wrong final target M416"
