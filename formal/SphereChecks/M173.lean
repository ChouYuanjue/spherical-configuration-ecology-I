import Lean
import SphereTasks.Part1TamAngles
import SphereTasks.Part1TamBase
import SphereProofs.M173

open Sphere.Tasks

example : M170 → M153 → M173 := @Sphere.Proofs.verifiedM173
#print axioms Sphere.Proofs.verifiedM173
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM173 | throwError "not a theorem Sphere.Proofs.verifiedM173"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M170"
    unless d.isConstOf `Sphere.Tasks.M170 do throwError "wrong parameter M170"
    let .forallE _ d t .default := t | throwError "expected explicit binder M153"
    unless d.isConstOf `Sphere.Tasks.M153 do throwError "wrong parameter M153"
    unless t.isConstOf `Sphere.Tasks.M173 do throwError "wrong final target M173"
