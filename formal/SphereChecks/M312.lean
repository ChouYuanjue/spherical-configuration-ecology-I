import Lean
import SphereTasks.Part1B
import SphereTasks.Part3
import SphereProofs.M312

open Sphere.Tasks

example : M303 → M305 → M306 → M311 → M121 → M312 := @Sphere.Proofs.verifiedM312
#print axioms Sphere.Proofs.verifiedM312
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM312 | throwError "not a theorem Sphere.Proofs.verifiedM312"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M303"
    unless d.isConstOf `Sphere.Tasks.M303 do throwError "wrong parameter M303"
    let .forallE _ d t .default := t | throwError "expected explicit binder M305"
    unless d.isConstOf `Sphere.Tasks.M305 do throwError "wrong parameter M305"
    let .forallE _ d t .default := t | throwError "expected explicit binder M306"
    unless d.isConstOf `Sphere.Tasks.M306 do throwError "wrong parameter M306"
    let .forallE _ d t .default := t | throwError "expected explicit binder M311"
    unless d.isConstOf `Sphere.Tasks.M311 do throwError "wrong parameter M311"
    let .forallE _ d t .default := t | throwError "expected explicit binder M121"
    unless d.isConstOf `Sphere.Tasks.M121 do throwError "wrong parameter M121"
    unless t.isConstOf `Sphere.Tasks.M312 do throwError "wrong final target M312"
