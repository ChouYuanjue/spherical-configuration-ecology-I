import Lean
import SphereTasks.Part1TamBase
import SphereTasks.Part1TamLocal
import SphereProofs.M158

open Sphere.Tasks

example : M153 → M154 → M155 → M158 := @Sphere.Proofs.verifiedM158
#print axioms Sphere.Proofs.verifiedM158
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM158 | throwError "not a theorem Sphere.Proofs.verifiedM158"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M153"
    unless d.isConstOf `Sphere.Tasks.M153 do throwError "wrong parameter M153"
    let .forallE _ d t .default := t | throwError "expected explicit binder M154"
    unless d.isConstOf `Sphere.Tasks.M154 do throwError "wrong parameter M154"
    let .forallE _ d t .default := t | throwError "expected explicit binder M155"
    unless d.isConstOf `Sphere.Tasks.M155 do throwError "wrong parameter M155"
    unless t.isConstOf `Sphere.Tasks.M158 do throwError "wrong final target M158"
