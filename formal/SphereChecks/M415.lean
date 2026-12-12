import Lean
import SphereTasks.Part1B
import SphereTasks.Part2
import SphereTasks.Part4
import SphereProofs.M415

open Sphere.Tasks

example : M412 → M413 → M414 → M201 → M122 → M405 → M415 := @Sphere.Proofs.verifiedM415
#print axioms Sphere.Proofs.verifiedM415
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM415 | throwError "not a theorem Sphere.Proofs.verifiedM415"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M412"
    unless d.isConstOf `Sphere.Tasks.M412 do throwError "wrong parameter M412"
    let .forallE _ d t .default := t | throwError "expected explicit binder M413"
    unless d.isConstOf `Sphere.Tasks.M413 do throwError "wrong parameter M413"
    let .forallE _ d t .default := t | throwError "expected explicit binder M414"
    unless d.isConstOf `Sphere.Tasks.M414 do throwError "wrong parameter M414"
    let .forallE _ d t .default := t | throwError "expected explicit binder M201"
    unless d.isConstOf `Sphere.Tasks.M201 do throwError "wrong parameter M201"
    let .forallE _ d t .default := t | throwError "expected explicit binder M122"
    unless d.isConstOf `Sphere.Tasks.M122 do throwError "wrong parameter M122"
    let .forallE _ d t .default := t | throwError "expected explicit binder M405"
    unless d.isConstOf `Sphere.Tasks.M405 do throwError "wrong parameter M405"
    unless t.isConstOf `Sphere.Tasks.M415 do throwError "wrong final target M415"
