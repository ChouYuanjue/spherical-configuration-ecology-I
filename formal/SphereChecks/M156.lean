import Lean
import SphereTasks.Part1TamAngles
import SphereTasks.Part1TamBase
import SphereTasks.Part1TamLocal
import SphereProofs.M156

open Sphere.Tasks

example : M153 → M154 → M155 → M170 → M156 := @Sphere.Proofs.verifiedM156
#print axioms Sphere.Proofs.verifiedM156
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM156 | throwError "not a theorem Sphere.Proofs.verifiedM156"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M153"
    unless d.isConstOf `Sphere.Tasks.M153 do throwError "wrong parameter M153"
    let .forallE _ d t .default := t | throwError "expected explicit binder M154"
    unless d.isConstOf `Sphere.Tasks.M154 do throwError "wrong parameter M154"
    let .forallE _ d t .default := t | throwError "expected explicit binder M155"
    unless d.isConstOf `Sphere.Tasks.M155 do throwError "wrong parameter M155"
    let .forallE _ d t .default := t | throwError "expected explicit binder M170"
    unless d.isConstOf `Sphere.Tasks.M170 do throwError "wrong parameter M170"
    unless t.isConstOf `Sphere.Tasks.M156 do throwError "wrong final target M156"
