import Lean
import SphereTasks.Part4
import SphereProofs.M427

open Sphere.Tasks

example : M405 → M427 := @Sphere.Proofs.verifiedM427
#print axioms Sphere.Proofs.verifiedM427
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM427 | throwError "not a theorem Sphere.Proofs.verifiedM427"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M405"
    unless d.isConstOf `Sphere.Tasks.M405 do throwError "wrong parameter M405"
    unless t.isConstOf `Sphere.Tasks.M427 do throwError "wrong final target M427"
