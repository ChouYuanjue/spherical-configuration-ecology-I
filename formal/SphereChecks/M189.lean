import Lean
import SphereTasks.Part1TamCases
import SphereTasks.Part5
import SphereProofs.M189

open Sphere.Tasks

example : M517 → M186 → M187 → M189 := @Sphere.Proofs.verifiedM189
#print axioms Sphere.Proofs.verifiedM189
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM189 | throwError "not a theorem Sphere.Proofs.verifiedM189"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M517"
    unless d.isConstOf `Sphere.Tasks.M517 do throwError "wrong parameter M517"
    let .forallE _ d t .default := t | throwError "expected explicit binder M186"
    unless d.isConstOf `Sphere.Tasks.M186 do throwError "wrong parameter M186"
    let .forallE _ d t .default := t | throwError "expected explicit binder M187"
    unless d.isConstOf `Sphere.Tasks.M187 do throwError "wrong parameter M187"
    unless t.isConstOf `Sphere.Tasks.M189 do throwError "wrong final target M189"
