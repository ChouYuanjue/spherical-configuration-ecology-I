import Lean
import SphereTasks.Part4
import SphereProofs.M420

open Sphere.Tasks

example : M418 → M419 → M420 := @Sphere.Proofs.verifiedM420
#print axioms Sphere.Proofs.verifiedM420
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM420 | throwError "not a theorem Sphere.Proofs.verifiedM420"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M418"
    unless d.isConstOf `Sphere.Tasks.M418 do throwError "wrong parameter M418"
    let .forallE _ d t .default := t | throwError "expected explicit binder M419"
    unless d.isConstOf `Sphere.Tasks.M419 do throwError "wrong parameter M419"
    unless t.isConstOf `Sphere.Tasks.M420 do throwError "wrong final target M420"
