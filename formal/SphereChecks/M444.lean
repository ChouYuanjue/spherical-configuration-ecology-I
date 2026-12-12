import Lean
import SphereTasks.Part2
import SphereTasks.Part4
import SphereProofs.M444

open Sphere.Tasks

example : M406 → M201 → M202 → M444 := @Sphere.Proofs.verifiedM444
#print axioms Sphere.Proofs.verifiedM444
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM444 | throwError "not a theorem Sphere.Proofs.verifiedM444"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M406"
    unless d.isConstOf `Sphere.Tasks.M406 do throwError "wrong parameter M406"
    let .forallE _ d t .default := t | throwError "expected explicit binder M201"
    unless d.isConstOf `Sphere.Tasks.M201 do throwError "wrong parameter M201"
    let .forallE _ d t .default := t | throwError "expected explicit binder M202"
    unless d.isConstOf `Sphere.Tasks.M202 do throwError "wrong parameter M202"
    unless t.isConstOf `Sphere.Tasks.M444 do throwError "wrong final target M444"
