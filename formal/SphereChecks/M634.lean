import Lean
import SphereTasks.Part6
import SphereProofs.M634

open Sphere.Tasks

example : M633 → M634 := @Sphere.Proofs.verifiedM634
#print axioms Sphere.Proofs.verifiedM634
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM634 | throwError "not a theorem Sphere.Proofs.verifiedM634"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M633"
    unless d.isConstOf `Sphere.Tasks.M633 do throwError "wrong parameter M633"
    unless t.isConstOf `Sphere.Tasks.M634 do throwError "wrong final target M634"
