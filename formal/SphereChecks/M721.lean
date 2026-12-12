import Lean
import SphereTasks.Part2
import SphereTasks.Part4
import SphereTasks.Part7
import SphereProofs.M721

open Sphere.Tasks

example : M202 → M401 → M201 → M721 := @Sphere.Proofs.verifiedM721
#print axioms Sphere.Proofs.verifiedM721
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM721 | throwError "not a theorem Sphere.Proofs.verifiedM721"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M202"
    unless d.isConstOf `Sphere.Tasks.M202 do throwError "wrong parameter M202"
    let .forallE _ d t .default := t | throwError "expected explicit binder M401"
    unless d.isConstOf `Sphere.Tasks.M401 do throwError "wrong parameter M401"
    let .forallE _ d t .default := t | throwError "expected explicit binder M201"
    unless d.isConstOf `Sphere.Tasks.M201 do throwError "wrong parameter M201"
    unless t.isConstOf `Sphere.Tasks.M721 do throwError "wrong final target M721"
