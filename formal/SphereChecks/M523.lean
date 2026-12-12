import Lean
import SphereTasks.Part5
import SphereProofs.M523

open Sphere.Tasks

example : M517 → M523 := @Sphere.Proofs.verifiedM523
#print axioms Sphere.Proofs.verifiedM523
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM523 | throwError "not a theorem Sphere.Proofs.verifiedM523"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M517"
    unless d.isConstOf `Sphere.Tasks.M517 do throwError "wrong parameter M517"
    unless t.isConstOf `Sphere.Tasks.M523 do throwError "wrong final target M523"
