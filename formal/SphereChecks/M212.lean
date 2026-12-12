import Lean
import SphereTasks.Part1A
import SphereTasks.Part1B
import SphereTasks.Part2
import SphereProofs.M212

open Sphere.Tasks

example : M209 → M203 → M126 → M129 → M101 → M201 → M202 → M212 := @Sphere.Proofs.verifiedM212
#print axioms Sphere.Proofs.verifiedM212
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM212 | throwError "not a theorem Sphere.Proofs.verifiedM212"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M209"
    unless d.isConstOf `Sphere.Tasks.M209 do throwError "wrong parameter M209"
    let .forallE _ d t .default := t | throwError "expected explicit binder M203"
    unless d.isConstOf `Sphere.Tasks.M203 do throwError "wrong parameter M203"
    let .forallE _ d t .default := t | throwError "expected explicit binder M126"
    unless d.isConstOf `Sphere.Tasks.M126 do throwError "wrong parameter M126"
    let .forallE _ d t .default := t | throwError "expected explicit binder M129"
    unless d.isConstOf `Sphere.Tasks.M129 do throwError "wrong parameter M129"
    let .forallE _ d t .default := t | throwError "expected explicit binder M101"
    unless d.isConstOf `Sphere.Tasks.M101 do throwError "wrong parameter M101"
    let .forallE _ d t .default := t | throwError "expected explicit binder M201"
    unless d.isConstOf `Sphere.Tasks.M201 do throwError "wrong parameter M201"
    let .forallE _ d t .default := t | throwError "expected explicit binder M202"
    unless d.isConstOf `Sphere.Tasks.M202 do throwError "wrong parameter M202"
    unless t.isConstOf `Sphere.Tasks.M212 do throwError "wrong final target M212"
