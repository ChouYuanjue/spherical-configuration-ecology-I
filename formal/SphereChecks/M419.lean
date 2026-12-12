import Lean
import SphereTasks.Part4
import SphereProofs.M419

open Sphere.Tasks

example : M417 → M418 → M419 := @Sphere.Proofs.verifiedM419
#print axioms Sphere.Proofs.verifiedM419
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM419 | throwError "not a theorem Sphere.Proofs.verifiedM419"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M417"
    unless d.isConstOf `Sphere.Tasks.M417 do throwError "wrong parameter M417"
    let .forallE _ d t .default := t | throwError "expected explicit binder M418"
    unless d.isConstOf `Sphere.Tasks.M418 do throwError "wrong parameter M418"
    unless t.isConstOf `Sphere.Tasks.M419 do throwError "wrong final target M419"
