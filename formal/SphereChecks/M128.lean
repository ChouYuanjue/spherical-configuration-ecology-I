import Lean
import SphereTasks.Part1B
import SphereTasks.Part2
import SphereProofs.M128

open Sphere.Tasks

example : M127 → M201 → M202 → M128 := @Sphere.Proofs.verifiedM128
#print axioms Sphere.Proofs.verifiedM128
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM128 | throwError "not a theorem Sphere.Proofs.verifiedM128"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M127"
    unless d.isConstOf `Sphere.Tasks.M127 do throwError "wrong parameter M127"
    let .forallE _ d t .default := t | throwError "expected explicit binder M201"
    unless d.isConstOf `Sphere.Tasks.M201 do throwError "wrong parameter M201"
    let .forallE _ d t .default := t | throwError "expected explicit binder M202"
    unless d.isConstOf `Sphere.Tasks.M202 do throwError "wrong parameter M202"
    unless t.isConstOf `Sphere.Tasks.M128 do throwError "wrong final target M128"
