import Lean
import SphereTasks.Part2
import SphereTasks.Part4
import SphereProofs.M204

open Sphere.Tasks

example : M201 → M203 → M410 → M401 → M204 := @Sphere.Proofs.verifiedM204
#print axioms Sphere.Proofs.verifiedM204
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM204 | throwError "not a theorem Sphere.Proofs.verifiedM204"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M201"
    unless d.isConstOf `Sphere.Tasks.M201 do throwError "wrong parameter M201"
    let .forallE _ d t .default := t | throwError "expected explicit binder M203"
    unless d.isConstOf `Sphere.Tasks.M203 do throwError "wrong parameter M203"
    let .forallE _ d t .default := t | throwError "expected explicit binder M410"
    unless d.isConstOf `Sphere.Tasks.M410 do throwError "wrong parameter M410"
    let .forallE _ d t .default := t | throwError "expected explicit binder M401"
    unless d.isConstOf `Sphere.Tasks.M401 do throwError "wrong parameter M401"
    unless t.isConstOf `Sphere.Tasks.M204 do throwError "wrong final target M204"
