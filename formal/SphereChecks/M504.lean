import Lean
import SphereTasks.Part1B
import SphereTasks.Part2
import SphereTasks.Part5
import SphereProofs.M504

open Sphere.Tasks

example : M501 → M502 → M126 → M204 → M203 → M128 → M504 := @Sphere.Proofs.verifiedM504
#print axioms Sphere.Proofs.verifiedM504
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM504 | throwError "not a theorem Sphere.Proofs.verifiedM504"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M501"
    unless d.isConstOf `Sphere.Tasks.M501 do throwError "wrong parameter M501"
    let .forallE _ d t .default := t | throwError "expected explicit binder M502"
    unless d.isConstOf `Sphere.Tasks.M502 do throwError "wrong parameter M502"
    let .forallE _ d t .default := t | throwError "expected explicit binder M126"
    unless d.isConstOf `Sphere.Tasks.M126 do throwError "wrong parameter M126"
    let .forallE _ d t .default := t | throwError "expected explicit binder M204"
    unless d.isConstOf `Sphere.Tasks.M204 do throwError "wrong parameter M204"
    let .forallE _ d t .default := t | throwError "expected explicit binder M203"
    unless d.isConstOf `Sphere.Tasks.M203 do throwError "wrong parameter M203"
    let .forallE _ d t .default := t | throwError "expected explicit binder M128"
    unless d.isConstOf `Sphere.Tasks.M128 do throwError "wrong parameter M128"
    unless t.isConstOf `Sphere.Tasks.M504 do throwError "wrong final target M504"
