import Lean
import SphereTasks.Part3
import SphereTasks.Part4
import SphereTasks.Part7
import SphereProofs.M712

open Sphere.Tasks

example : M320 → M711 → M430 → M432 → M712 := @Sphere.Proofs.verifiedM712
#print axioms Sphere.Proofs.verifiedM712
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM712 | throwError "not a theorem Sphere.Proofs.verifiedM712"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M320"
    unless d.isConstOf `Sphere.Tasks.M320 do throwError "wrong parameter M320"
    let .forallE _ d t .default := t | throwError "expected explicit binder M711"
    unless d.isConstOf `Sphere.Tasks.M711 do throwError "wrong parameter M711"
    let .forallE _ d t .default := t | throwError "expected explicit binder M430"
    unless d.isConstOf `Sphere.Tasks.M430 do throwError "wrong parameter M430"
    let .forallE _ d t .default := t | throwError "expected explicit binder M432"
    unless d.isConstOf `Sphere.Tasks.M432 do throwError "wrong parameter M432"
    unless t.isConstOf `Sphere.Tasks.M712 do throwError "wrong final target M712"
