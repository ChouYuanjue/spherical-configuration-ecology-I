import Lean
import SphereTasks.Part1B
import SphereTasks.Part5
import SphereProofs.M520

open Sphere.Tasks

example : M517 → M130 → M146 → M520 := @Sphere.Proofs.verifiedM520
#print axioms Sphere.Proofs.verifiedM520
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM520 | throwError "not a theorem Sphere.Proofs.verifiedM520"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M517"
    unless d.isConstOf `Sphere.Tasks.M517 do throwError "wrong parameter M517"
    let .forallE _ d t .default := t | throwError "expected explicit binder M130"
    unless d.isConstOf `Sphere.Tasks.M130 do throwError "wrong parameter M130"
    let .forallE _ d t .default := t | throwError "expected explicit binder M146"
    unless d.isConstOf `Sphere.Tasks.M146 do throwError "wrong parameter M146"
    unless t.isConstOf `Sphere.Tasks.M520 do throwError "wrong final target M520"
