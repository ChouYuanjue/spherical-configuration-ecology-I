import Lean
import SphereTasks.Part5
import SphereProofs.M531

open Sphere.Tasks

example : M527 → M529 → M531 := @Sphere.Proofs.verifiedM531
#print axioms Sphere.Proofs.verifiedM531
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM531 | throwError "not a theorem Sphere.Proofs.verifiedM531"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M527"
    unless d.isConstOf `Sphere.Tasks.M527 do throwError "wrong parameter M527"
    let .forallE _ d t .default := t | throwError "expected explicit binder M529"
    unless d.isConstOf `Sphere.Tasks.M529 do throwError "wrong parameter M529"
    unless t.isConstOf `Sphere.Tasks.M531 do throwError "wrong final target M531"
