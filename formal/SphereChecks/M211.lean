import Lean
import SphereTasks.Part2
import SphereProofs.M211

open Sphere.Tasks

example : M201 → M203 → M210 → M211 := @Sphere.Proofs.verifiedM211
#print axioms Sphere.Proofs.verifiedM211
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM211 | throwError "not a theorem Sphere.Proofs.verifiedM211"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M201"
    unless d.isConstOf `Sphere.Tasks.M201 do throwError "wrong parameter M201"
    let .forallE _ d t .default := t | throwError "expected explicit binder M203"
    unless d.isConstOf `Sphere.Tasks.M203 do throwError "wrong parameter M203"
    let .forallE _ d t .default := t | throwError "expected explicit binder M210"
    unless d.isConstOf `Sphere.Tasks.M210 do throwError "wrong parameter M210"
    unless t.isConstOf `Sphere.Tasks.M211 do throwError "wrong final target M211"
