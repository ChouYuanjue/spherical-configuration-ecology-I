import Lean
import SphereTasks.Part8D
import SphereProofs.M885

open Sphere.Tasks

example : M884 → M885 := @Sphere.Proofs.verifiedM885
#print axioms Sphere.Proofs.verifiedM885
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM885 | throwError "not a theorem Sphere.Proofs.verifiedM885"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M884"
    unless d.isConstOf `Sphere.Tasks.M884 do throwError "wrong parameter M884"
    unless t.isConstOf `Sphere.Tasks.M885 do throwError "wrong final target M885"
