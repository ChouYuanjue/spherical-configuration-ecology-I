import Lean
import SphereTasks.Part3
import SphereProofs.M334

open Sphere.Tasks

example : M301 → M334 := @Sphere.Proofs.verifiedM334
#print axioms Sphere.Proofs.verifiedM334
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM334 | throwError "not a theorem Sphere.Proofs.verifiedM334"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M301"
    unless d.isConstOf `Sphere.Tasks.M301 do throwError "wrong parameter M301"
    unless t.isConstOf `Sphere.Tasks.M334 do throwError "wrong final target M334"
