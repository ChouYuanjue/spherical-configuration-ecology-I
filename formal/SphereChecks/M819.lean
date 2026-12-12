import Lean
import SphereTasks.Part1B
import SphereTasks.Part2
import SphereTasks.Part4
import SphereTasks.Part8AB
import SphereProofs.M819

open Sphere.Tasks

example : M818 → M130 → M446 → M201 → M819 := @Sphere.Proofs.verifiedM819
#print axioms Sphere.Proofs.verifiedM819
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM819 | throwError "not a theorem Sphere.Proofs.verifiedM819"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M818"
    unless d.isConstOf `Sphere.Tasks.M818 do throwError "wrong parameter M818"
    let .forallE _ d t .default := t | throwError "expected explicit binder M130"
    unless d.isConstOf `Sphere.Tasks.M130 do throwError "wrong parameter M130"
    let .forallE _ d t .default := t | throwError "expected explicit binder M446"
    unless d.isConstOf `Sphere.Tasks.M446 do throwError "wrong parameter M446"
    let .forallE _ d t .default := t | throwError "expected explicit binder M201"
    unless d.isConstOf `Sphere.Tasks.M201 do throwError "wrong parameter M201"
    unless t.isConstOf `Sphere.Tasks.M819 do throwError "wrong final target M819"
