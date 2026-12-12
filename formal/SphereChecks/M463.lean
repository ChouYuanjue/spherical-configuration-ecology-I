import Lean
import SphereTasks.Part1B
import SphereTasks.Part2
import SphereTasks.Part4
import SphereProofs.M463

open Sphere.Tasks

example : M457 → M126 → M202 → M437 → M201 → M463 := @Sphere.Proofs.verifiedM463
#print axioms Sphere.Proofs.verifiedM463
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM463 | throwError "not a theorem Sphere.Proofs.verifiedM463"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M457"
    unless d.isConstOf `Sphere.Tasks.M457 do throwError "wrong parameter M457"
    let .forallE _ d t .default := t | throwError "expected explicit binder M126"
    unless d.isConstOf `Sphere.Tasks.M126 do throwError "wrong parameter M126"
    let .forallE _ d t .default := t | throwError "expected explicit binder M202"
    unless d.isConstOf `Sphere.Tasks.M202 do throwError "wrong parameter M202"
    let .forallE _ d t .default := t | throwError "expected explicit binder M437"
    unless d.isConstOf `Sphere.Tasks.M437 do throwError "wrong parameter M437"
    let .forallE _ d t .default := t | throwError "expected explicit binder M201"
    unless d.isConstOf `Sphere.Tasks.M201 do throwError "wrong parameter M201"
    unless t.isConstOf `Sphere.Tasks.M463 do throwError "wrong final target M463"
