import Lean
import SphereTasks.Part1B
import SphereProofs.M148

open Sphere.Tasks

example : M133 → M148 := @Sphere.Proofs.verifiedM148
#print axioms Sphere.Proofs.verifiedM148
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM148 | throwError "not a theorem Sphere.Proofs.verifiedM148"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M133"
    unless d.isConstOf `Sphere.Tasks.M133 do throwError "wrong parameter M133"
    unless t.isConstOf `Sphere.Tasks.M148 do throwError "wrong final target M148"
