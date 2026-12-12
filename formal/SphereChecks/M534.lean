import Lean
import SphereTasks.Part1B
import SphereTasks.Part5
import SphereProofs.M534

open Sphere.Tasks

example : M130 → M146 → M519 → M534 := @Sphere.Proofs.verifiedM534
#print axioms Sphere.Proofs.verifiedM534
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM534 | throwError "not a theorem Sphere.Proofs.verifiedM534"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M130"
    unless d.isConstOf `Sphere.Tasks.M130 do throwError "wrong parameter M130"
    let .forallE _ d t .default := t | throwError "expected explicit binder M146"
    unless d.isConstOf `Sphere.Tasks.M146 do throwError "wrong parameter M146"
    let .forallE _ d t .default := t | throwError "expected explicit binder M519"
    unless d.isConstOf `Sphere.Tasks.M519 do throwError "wrong parameter M519"
    unless t.isConstOf `Sphere.Tasks.M534 do throwError "wrong final target M534"
