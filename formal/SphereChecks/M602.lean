import Lean
import SphereTasks.Part6
import SphereProofs.M602

open Sphere.Tasks

example : M601 → M602 := @Sphere.Proofs.verifiedM602
#print axioms Sphere.Proofs.verifiedM602
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM602 | throwError "not a theorem Sphere.Proofs.verifiedM602"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M601"
    unless d.isConstOf `Sphere.Tasks.M601 do throwError "wrong parameter M601"
    unless t.isConstOf `Sphere.Tasks.M602 do throwError "wrong final target M602"
