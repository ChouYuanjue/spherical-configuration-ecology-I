import Lean
import SphereTasks.Part2
import SphereTasks.Part4
import SphereProofs.M446

open Sphere.Tasks

example : M405 → M406 → M201 → M202 → M446 := @Sphere.Proofs.verifiedM446
#print axioms Sphere.Proofs.verifiedM446
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM446 | throwError "not a theorem Sphere.Proofs.verifiedM446"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M405"
    unless d.isConstOf `Sphere.Tasks.M405 do throwError "wrong parameter M405"
    let .forallE _ d t .default := t | throwError "expected explicit binder M406"
    unless d.isConstOf `Sphere.Tasks.M406 do throwError "wrong parameter M406"
    let .forallE _ d t .default := t | throwError "expected explicit binder M201"
    unless d.isConstOf `Sphere.Tasks.M201 do throwError "wrong parameter M201"
    let .forallE _ d t .default := t | throwError "expected explicit binder M202"
    unless d.isConstOf `Sphere.Tasks.M202 do throwError "wrong parameter M202"
    unless t.isConstOf `Sphere.Tasks.M446 do throwError "wrong final target M446"
