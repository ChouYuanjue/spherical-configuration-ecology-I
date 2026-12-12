import Lean
import SphereTasks.Part1TamBase
import SphereTasks.Part1TamCases
import SphereTasks.Part5
import SphereProofs.M191

open Sphere.Tasks

example : M517 → M153 → M191 := @Sphere.Proofs.verifiedM191
#print axioms Sphere.Proofs.verifiedM191
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM191 | throwError "not a theorem Sphere.Proofs.verifiedM191"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M517"
    unless d.isConstOf `Sphere.Tasks.M517 do throwError "wrong parameter M517"
    let .forallE _ d t .default := t | throwError "expected explicit binder M153"
    unless d.isConstOf `Sphere.Tasks.M153 do throwError "wrong parameter M153"
    unless t.isConstOf `Sphere.Tasks.M191 do throwError "wrong final target M191"
