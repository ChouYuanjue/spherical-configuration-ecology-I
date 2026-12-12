import Lean
import SphereTasks.Part5
import SphereProofs.M558

open Sphere.Tasks

example : M519 → M557 → M558 := @Sphere.Proofs.verifiedM558
#print axioms Sphere.Proofs.verifiedM558
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM558 | throwError "not a theorem Sphere.Proofs.verifiedM558"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M519"
    unless d.isConstOf `Sphere.Tasks.M519 do throwError "wrong parameter M519"
    let .forallE _ d t .default := t | throwError "expected explicit binder M557"
    unless d.isConstOf `Sphere.Tasks.M557 do throwError "wrong parameter M557"
    unless t.isConstOf `Sphere.Tasks.M558 do throwError "wrong final target M558"
