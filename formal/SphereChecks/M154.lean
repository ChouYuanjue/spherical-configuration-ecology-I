import Lean
import SphereTasks.Part1TamAngles
import SphereTasks.Part1TamLocal
import SphereProofs.M154

open Sphere.Tasks

example : M149 → M170 → M154 := @Sphere.Proofs.verifiedM154
#print axioms Sphere.Proofs.verifiedM154
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM154 | throwError "not a theorem Sphere.Proofs.verifiedM154"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M149"
    unless d.isConstOf `Sphere.Tasks.M149 do throwError "wrong parameter M149"
    let .forallE _ d t .default := t | throwError "expected explicit binder M170"
    unless d.isConstOf `Sphere.Tasks.M170 do throwError "wrong parameter M170"
    unless t.isConstOf `Sphere.Tasks.M154 do throwError "wrong final target M154"
