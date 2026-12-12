import Lean
import SphereTasks.Part1B
import SphereTasks.Part2
import SphereTasks.Part4
import SphereTasks.Part8AB
import SphereProofs.M818

open Sphere.Tasks

example : M125 → M446 → M201 → M202 → M818 := @Sphere.Proofs.verifiedM818
#print axioms Sphere.Proofs.verifiedM818
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM818 | throwError "not a theorem Sphere.Proofs.verifiedM818"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M125"
    unless d.isConstOf `Sphere.Tasks.M125 do throwError "wrong parameter M125"
    let .forallE _ d t .default := t | throwError "expected explicit binder M446"
    unless d.isConstOf `Sphere.Tasks.M446 do throwError "wrong parameter M446"
    let .forallE _ d t .default := t | throwError "expected explicit binder M201"
    unless d.isConstOf `Sphere.Tasks.M201 do throwError "wrong parameter M201"
    let .forallE _ d t .default := t | throwError "expected explicit binder M202"
    unless d.isConstOf `Sphere.Tasks.M202 do throwError "wrong parameter M202"
    unless t.isConstOf `Sphere.Tasks.M818 do throwError "wrong final target M818"
