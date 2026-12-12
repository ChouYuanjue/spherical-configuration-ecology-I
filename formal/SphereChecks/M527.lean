import Lean
import SphereTasks.Part5
import SphereProofs.M527

open Sphere.Tasks

example : M522 → M523 → M525 → M527 := @Sphere.Proofs.verifiedM527
#print axioms Sphere.Proofs.verifiedM527
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM527 | throwError "not a theorem Sphere.Proofs.verifiedM527"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M522"
    unless d.isConstOf `Sphere.Tasks.M522 do throwError "wrong parameter M522"
    let .forallE _ d t .default := t | throwError "expected explicit binder M523"
    unless d.isConstOf `Sphere.Tasks.M523 do throwError "wrong parameter M523"
    let .forallE _ d t .default := t | throwError "expected explicit binder M525"
    unless d.isConstOf `Sphere.Tasks.M525 do throwError "wrong parameter M525"
    unless t.isConstOf `Sphere.Tasks.M527 do throwError "wrong final target M527"
