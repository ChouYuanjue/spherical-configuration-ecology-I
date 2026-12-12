import Lean
import SphereTasks.Part4
import SphereProofs.M456

open Sphere.Tasks

example : M455 → M456 := @Sphere.Proofs.verifiedM456
#print axioms Sphere.Proofs.verifiedM456
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM456 | throwError "not a theorem Sphere.Proofs.verifiedM456"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M455"
    unless d.isConstOf `Sphere.Tasks.M455 do throwError "wrong parameter M455"
    unless t.isConstOf `Sphere.Tasks.M456 do throwError "wrong final target M456"
