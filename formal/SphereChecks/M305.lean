import Lean
import SphereTasks.Part3
import SphereProofs.M305

open Sphere.Tasks

example : M304 → M305 := @Sphere.Proofs.verifiedM305
#print axioms Sphere.Proofs.verifiedM305
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM305 | throwError "not a theorem Sphere.Proofs.verifiedM305"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M304"
    unless d.isConstOf `Sphere.Tasks.M304 do throwError "wrong parameter M304"
    unless t.isConstOf `Sphere.Tasks.M305 do throwError "wrong final target M305"
