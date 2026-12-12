import Lean
import SphereTasks.Part1B
import SphereTasks.Part2
import SphereProofs.M215

open Sphere.Tasks

example : M213 → M214 → M126 → M129 → M128 → M201 → M215 := @Sphere.Proofs.verifiedM215
#print axioms Sphere.Proofs.verifiedM215
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM215 | throwError "not a theorem Sphere.Proofs.verifiedM215"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M213"
    unless d.isConstOf `Sphere.Tasks.M213 do throwError "wrong parameter M213"
    let .forallE _ d t .default := t | throwError "expected explicit binder M214"
    unless d.isConstOf `Sphere.Tasks.M214 do throwError "wrong parameter M214"
    let .forallE _ d t .default := t | throwError "expected explicit binder M126"
    unless d.isConstOf `Sphere.Tasks.M126 do throwError "wrong parameter M126"
    let .forallE _ d t .default := t | throwError "expected explicit binder M129"
    unless d.isConstOf `Sphere.Tasks.M129 do throwError "wrong parameter M129"
    let .forallE _ d t .default := t | throwError "expected explicit binder M128"
    unless d.isConstOf `Sphere.Tasks.M128 do throwError "wrong parameter M128"
    let .forallE _ d t .default := t | throwError "expected explicit binder M201"
    unless d.isConstOf `Sphere.Tasks.M201 do throwError "wrong parameter M201"
    unless t.isConstOf `Sphere.Tasks.M215 do throwError "wrong final target M215"
