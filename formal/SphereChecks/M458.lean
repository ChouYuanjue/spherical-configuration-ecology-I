import Lean
import SphereTasks.Part2
import SphereTasks.Part4
import SphereProofs.M458

open Sphere.Tasks

example : M437 → M201 → M202 → M458 := @Sphere.Proofs.verifiedM458
#print axioms Sphere.Proofs.verifiedM458
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM458 | throwError "not a theorem Sphere.Proofs.verifiedM458"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M437"
    unless d.isConstOf `Sphere.Tasks.M437 do throwError "wrong parameter M437"
    let .forallE _ d t .default := t | throwError "expected explicit binder M201"
    unless d.isConstOf `Sphere.Tasks.M201 do throwError "wrong parameter M201"
    let .forallE _ d t .default := t | throwError "expected explicit binder M202"
    unless d.isConstOf `Sphere.Tasks.M202 do throwError "wrong parameter M202"
    unless t.isConstOf `Sphere.Tasks.M458 do throwError "wrong final target M458"
