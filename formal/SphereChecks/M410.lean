import Lean
import SphereTasks.Part4
import SphereProofs.M410

open Sphere.Tasks

example : M401 → M402 → M405 → M409 → M410 := @Sphere.Proofs.verifiedM410
#print axioms Sphere.Proofs.verifiedM410
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM410 | throwError "not a theorem Sphere.Proofs.verifiedM410"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M401"
    unless d.isConstOf `Sphere.Tasks.M401 do throwError "wrong parameter M401"
    let .forallE _ d t .default := t | throwError "expected explicit binder M402"
    unless d.isConstOf `Sphere.Tasks.M402 do throwError "wrong parameter M402"
    let .forallE _ d t .default := t | throwError "expected explicit binder M405"
    unless d.isConstOf `Sphere.Tasks.M405 do throwError "wrong parameter M405"
    let .forallE _ d t .default := t | throwError "expected explicit binder M409"
    unless d.isConstOf `Sphere.Tasks.M409 do throwError "wrong parameter M409"
    unless t.isConstOf `Sphere.Tasks.M410 do throwError "wrong final target M410"
