import Lean
import SphereTasks.Part4
import SphereTasks.Part7
import SphereProofs.M707

open Sphere.Tasks

example : M701 → M705 → M401 → M707 := @Sphere.Proofs.verifiedM707
#print axioms Sphere.Proofs.verifiedM707
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM707 | throwError "not a theorem Sphere.Proofs.verifiedM707"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M701"
    unless d.isConstOf `Sphere.Tasks.M701 do throwError "wrong parameter M701"
    let .forallE _ d t .default := t | throwError "expected explicit binder M705"
    unless d.isConstOf `Sphere.Tasks.M705 do throwError "wrong parameter M705"
    let .forallE _ d t .default := t | throwError "expected explicit binder M401"
    unless d.isConstOf `Sphere.Tasks.M401 do throwError "wrong parameter M401"
    unless t.isConstOf `Sphere.Tasks.M707 do throwError "wrong final target M707"
