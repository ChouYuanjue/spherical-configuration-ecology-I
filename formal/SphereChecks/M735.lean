import Lean
import SphereTasks.Part4
import SphereTasks.Part7
import SphereProofs.M735

open Sphere.Tasks

example : M719 → M727 → M728 → M729 → M730 → M731 → M732 → M733 → M734 → M402 → M428 → M735 := @Sphere.Proofs.verifiedM735
#print axioms Sphere.Proofs.verifiedM735
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM735 | throwError "not a theorem Sphere.Proofs.verifiedM735"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M719"
    unless d.isConstOf `Sphere.Tasks.M719 do throwError "wrong parameter M719"
    let .forallE _ d t .default := t | throwError "expected explicit binder M727"
    unless d.isConstOf `Sphere.Tasks.M727 do throwError "wrong parameter M727"
    let .forallE _ d t .default := t | throwError "expected explicit binder M728"
    unless d.isConstOf `Sphere.Tasks.M728 do throwError "wrong parameter M728"
    let .forallE _ d t .default := t | throwError "expected explicit binder M729"
    unless d.isConstOf `Sphere.Tasks.M729 do throwError "wrong parameter M729"
    let .forallE _ d t .default := t | throwError "expected explicit binder M730"
    unless d.isConstOf `Sphere.Tasks.M730 do throwError "wrong parameter M730"
    let .forallE _ d t .default := t | throwError "expected explicit binder M731"
    unless d.isConstOf `Sphere.Tasks.M731 do throwError "wrong parameter M731"
    let .forallE _ d t .default := t | throwError "expected explicit binder M732"
    unless d.isConstOf `Sphere.Tasks.M732 do throwError "wrong parameter M732"
    let .forallE _ d t .default := t | throwError "expected explicit binder M733"
    unless d.isConstOf `Sphere.Tasks.M733 do throwError "wrong parameter M733"
    let .forallE _ d t .default := t | throwError "expected explicit binder M734"
    unless d.isConstOf `Sphere.Tasks.M734 do throwError "wrong parameter M734"
    let .forallE _ d t .default := t | throwError "expected explicit binder M402"
    unless d.isConstOf `Sphere.Tasks.M402 do throwError "wrong parameter M402"
    let .forallE _ d t .default := t | throwError "expected explicit binder M428"
    unless d.isConstOf `Sphere.Tasks.M428 do throwError "wrong parameter M428"
    unless t.isConstOf `Sphere.Tasks.M735 do throwError "wrong final target M735"
