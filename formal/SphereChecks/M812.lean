import Lean
import SphereTasks.Part8AB
import SphereProofs.M812

open Sphere.Tasks

example : M811 → M812 := @Sphere.Proofs.verifiedM812
#print axioms Sphere.Proofs.verifiedM812
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM812 | throwError "not a theorem Sphere.Proofs.verifiedM812"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M811"
    unless d.isConstOf `Sphere.Tasks.M811 do throwError "wrong parameter M811"
    unless t.isConstOf `Sphere.Tasks.M812 do throwError "wrong final target M812"
