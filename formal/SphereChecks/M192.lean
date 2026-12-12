import Lean
import SphereTasks.Part1TamBase
import SphereTasks.Part1TamCases
import SphereProofs.M192

open Sphere.Tasks

example : M153 → M192 := @Sphere.Proofs.verifiedM192
#print axioms Sphere.Proofs.verifiedM192
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM192 | throwError "not a theorem Sphere.Proofs.verifiedM192"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M153"
    unless d.isConstOf `Sphere.Tasks.M153 do throwError "wrong parameter M153"
    unless t.isConstOf `Sphere.Tasks.M192 do throwError "wrong final target M192"
