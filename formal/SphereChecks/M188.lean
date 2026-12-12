import Lean
import SphereTasks.Part1TamBase
import SphereTasks.Part1TamCases
import SphereProofs.M188

open Sphere.Tasks

example : M150 → M186 → M187 → M188 := @Sphere.Proofs.verifiedM188
#print axioms Sphere.Proofs.verifiedM188
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM188 | throwError "not a theorem Sphere.Proofs.verifiedM188"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M150"
    unless d.isConstOf `Sphere.Tasks.M150 do throwError "wrong parameter M150"
    let .forallE _ d t .default := t | throwError "expected explicit binder M186"
    unless d.isConstOf `Sphere.Tasks.M186 do throwError "wrong parameter M186"
    let .forallE _ d t .default := t | throwError "expected explicit binder M187"
    unless d.isConstOf `Sphere.Tasks.M187 do throwError "wrong parameter M187"
    unless t.isConstOf `Sphere.Tasks.M188 do throwError "wrong final target M188"
