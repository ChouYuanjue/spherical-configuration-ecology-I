import Lean
import SphereTasks.Part1B
import SphereTasks.Part4
import SphereTasks.Part7
import SphereProofs.M704

open Sphere.Tasks

example : M702 → M703 → M121 → M122 → M402 → M416 → M704 := @Sphere.Proofs.verifiedM704
#print axioms Sphere.Proofs.verifiedM704
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM704 | throwError "not a theorem Sphere.Proofs.verifiedM704"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M702"
    unless d.isConstOf `Sphere.Tasks.M702 do throwError "wrong parameter M702"
    let .forallE _ d t .default := t | throwError "expected explicit binder M703"
    unless d.isConstOf `Sphere.Tasks.M703 do throwError "wrong parameter M703"
    let .forallE _ d t .default := t | throwError "expected explicit binder M121"
    unless d.isConstOf `Sphere.Tasks.M121 do throwError "wrong parameter M121"
    let .forallE _ d t .default := t | throwError "expected explicit binder M122"
    unless d.isConstOf `Sphere.Tasks.M122 do throwError "wrong parameter M122"
    let .forallE _ d t .default := t | throwError "expected explicit binder M402"
    unless d.isConstOf `Sphere.Tasks.M402 do throwError "wrong parameter M402"
    let .forallE _ d t .default := t | throwError "expected explicit binder M416"
    unless d.isConstOf `Sphere.Tasks.M416 do throwError "wrong parameter M416"
    unless t.isConstOf `Sphere.Tasks.M704 do throwError "wrong final target M704"
