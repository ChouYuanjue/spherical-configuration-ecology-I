import Lean
import SphereTasks.Part2
import SphereTasks.Part4
import SphereProofs.M460

open Sphere.Tasks

example : M458 → M459 → M444 → M446 → M201 → M460 := @Sphere.Proofs.verifiedM460
#print axioms Sphere.Proofs.verifiedM460
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM460 | throwError "not a theorem Sphere.Proofs.verifiedM460"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M458"
    unless d.isConstOf `Sphere.Tasks.M458 do throwError "wrong parameter M458"
    let .forallE _ d t .default := t | throwError "expected explicit binder M459"
    unless d.isConstOf `Sphere.Tasks.M459 do throwError "wrong parameter M459"
    let .forallE _ d t .default := t | throwError "expected explicit binder M444"
    unless d.isConstOf `Sphere.Tasks.M444 do throwError "wrong parameter M444"
    let .forallE _ d t .default := t | throwError "expected explicit binder M446"
    unless d.isConstOf `Sphere.Tasks.M446 do throwError "wrong parameter M446"
    let .forallE _ d t .default := t | throwError "expected explicit binder M201"
    unless d.isConstOf `Sphere.Tasks.M201 do throwError "wrong parameter M201"
    unless t.isConstOf `Sphere.Tasks.M460 do throwError "wrong final target M460"
