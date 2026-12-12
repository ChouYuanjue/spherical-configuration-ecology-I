import Lean
import SphereTasks.Part6
import SphereProofs.M605

open Sphere.Tasks

example : M601 → M605 := @Sphere.Proofs.verifiedM605
#print axioms Sphere.Proofs.verifiedM605
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM605 | throwError "not a theorem Sphere.Proofs.verifiedM605"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M601"
    unless d.isConstOf `Sphere.Tasks.M601 do throwError "wrong parameter M601"
    unless t.isConstOf `Sphere.Tasks.M605 do throwError "wrong final target M605"
