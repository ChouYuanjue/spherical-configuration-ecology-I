import Lean
import SphereTasks.Part1B
import SphereTasks.Part2
import SphereTasks.Part5
import SphereProofs.M505

open Sphere.Tasks

example : M501 → M504 → M128 → M129 → M201 → M505 := @Sphere.Proofs.verifiedM505
#print axioms Sphere.Proofs.verifiedM505
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM505 | throwError "not a theorem Sphere.Proofs.verifiedM505"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M501"
    unless d.isConstOf `Sphere.Tasks.M501 do throwError "wrong parameter M501"
    let .forallE _ d t .default := t | throwError "expected explicit binder M504"
    unless d.isConstOf `Sphere.Tasks.M504 do throwError "wrong parameter M504"
    let .forallE _ d t .default := t | throwError "expected explicit binder M128"
    unless d.isConstOf `Sphere.Tasks.M128 do throwError "wrong parameter M128"
    let .forallE _ d t .default := t | throwError "expected explicit binder M129"
    unless d.isConstOf `Sphere.Tasks.M129 do throwError "wrong parameter M129"
    let .forallE _ d t .default := t | throwError "expected explicit binder M201"
    unless d.isConstOf `Sphere.Tasks.M201 do throwError "wrong parameter M201"
    unless t.isConstOf `Sphere.Tasks.M505 do throwError "wrong final target M505"
