import Lean
import SphereTasks.Part1B
import SphereTasks.Part2
import SphereTasks.Part5
import SphereProofs.M506

open Sphere.Tasks

example : M501 → M502 → M125 → M129 → M204 → M203 → M128 → M506 := @Sphere.Proofs.verifiedM506
#print axioms Sphere.Proofs.verifiedM506
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM506 | throwError "not a theorem Sphere.Proofs.verifiedM506"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M501"
    unless d.isConstOf `Sphere.Tasks.M501 do throwError "wrong parameter M501"
    let .forallE _ d t .default := t | throwError "expected explicit binder M502"
    unless d.isConstOf `Sphere.Tasks.M502 do throwError "wrong parameter M502"
    let .forallE _ d t .default := t | throwError "expected explicit binder M125"
    unless d.isConstOf `Sphere.Tasks.M125 do throwError "wrong parameter M125"
    let .forallE _ d t .default := t | throwError "expected explicit binder M129"
    unless d.isConstOf `Sphere.Tasks.M129 do throwError "wrong parameter M129"
    let .forallE _ d t .default := t | throwError "expected explicit binder M204"
    unless d.isConstOf `Sphere.Tasks.M204 do throwError "wrong parameter M204"
    let .forallE _ d t .default := t | throwError "expected explicit binder M203"
    unless d.isConstOf `Sphere.Tasks.M203 do throwError "wrong parameter M203"
    let .forallE _ d t .default := t | throwError "expected explicit binder M128"
    unless d.isConstOf `Sphere.Tasks.M128 do throwError "wrong parameter M128"
    unless t.isConstOf `Sphere.Tasks.M506 do throwError "wrong final target M506"
