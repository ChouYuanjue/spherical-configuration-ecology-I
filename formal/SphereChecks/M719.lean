import Lean
import SphereTasks.Part1B
import SphereTasks.Part2
import SphereTasks.Part4
import SphereTasks.Part7
import SphereProofs.M719

open Sphere.Tasks

example : M126 → M415 → M426 → M211 → M719 := @Sphere.Proofs.verifiedM719
#print axioms Sphere.Proofs.verifiedM719
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM719 | throwError "not a theorem Sphere.Proofs.verifiedM719"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M126"
    unless d.isConstOf `Sphere.Tasks.M126 do throwError "wrong parameter M126"
    let .forallE _ d t .default := t | throwError "expected explicit binder M415"
    unless d.isConstOf `Sphere.Tasks.M415 do throwError "wrong parameter M415"
    let .forallE _ d t .default := t | throwError "expected explicit binder M426"
    unless d.isConstOf `Sphere.Tasks.M426 do throwError "wrong parameter M426"
    let .forallE _ d t .default := t | throwError "expected explicit binder M211"
    unless d.isConstOf `Sphere.Tasks.M211 do throwError "wrong parameter M211"
    unless t.isConstOf `Sphere.Tasks.M719 do throwError "wrong final target M719"
