import Lean
import SphereTasks.Part3
import SphereProofs.M355

open Sphere.Tasks

example : M307 → M355 := @Sphere.Proofs.verifiedM355
#print axioms Sphere.Proofs.verifiedM355
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM355 | throwError "not a theorem Sphere.Proofs.verifiedM355"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M307"
    unless d.isConstOf `Sphere.Tasks.M307 do throwError "wrong parameter M307"
    unless t.isConstOf `Sphere.Tasks.M355 do throwError "wrong final target M355"
