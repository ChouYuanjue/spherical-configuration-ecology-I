import Lean
import SphereTasks.Part4
import SphereProofs.M464

open Sphere.Tasks

example : M434 → M437 → M440 → M464 := @Sphere.Proofs.verifiedM464
#print axioms Sphere.Proofs.verifiedM464
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM464 | throwError "not a theorem Sphere.Proofs.verifiedM464"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M434"
    unless d.isConstOf `Sphere.Tasks.M434 do throwError "wrong parameter M434"
    let .forallE _ d t .default := t | throwError "expected explicit binder M437"
    unless d.isConstOf `Sphere.Tasks.M437 do throwError "wrong parameter M437"
    let .forallE _ d t .default := t | throwError "expected explicit binder M440"
    unless d.isConstOf `Sphere.Tasks.M440 do throwError "wrong parameter M440"
    unless t.isConstOf `Sphere.Tasks.M464 do throwError "wrong final target M464"
