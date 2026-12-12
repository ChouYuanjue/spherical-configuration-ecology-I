import Lean
import SphereTasks.Part6
import SphereProofs.M633

open Sphere.Tasks

example : M602 → M633 := @Sphere.Proofs.verifiedM633
#print axioms Sphere.Proofs.verifiedM633
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM633 | throwError "not a theorem Sphere.Proofs.verifiedM633"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M602"
    unless d.isConstOf `Sphere.Tasks.M602 do throwError "wrong parameter M602"
    unless t.isConstOf `Sphere.Tasks.M633 do throwError "wrong final target M633"
