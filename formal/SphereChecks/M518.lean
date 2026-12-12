import Lean
import SphereTasks.Part1A
import SphereTasks.Part5
import SphereTasks.Part5B
import SphereProofs.M518

open Sphere.Tasks

example : M101 → M517 → M586 → M587 → M588 → M518 := @Sphere.Proofs.verifiedM518
#print axioms Sphere.Proofs.verifiedM518
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM518 | throwError "not a theorem Sphere.Proofs.verifiedM518"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M101"
    unless d.isConstOf `Sphere.Tasks.M101 do throwError "wrong parameter M101"
    let .forallE _ d t .default := t | throwError "expected explicit binder M517"
    unless d.isConstOf `Sphere.Tasks.M517 do throwError "wrong parameter M517"
    let .forallE _ d t .default := t | throwError "expected explicit binder M586"
    unless d.isConstOf `Sphere.Tasks.M586 do throwError "wrong parameter M586"
    let .forallE _ d t .default := t | throwError "expected explicit binder M587"
    unless d.isConstOf `Sphere.Tasks.M587 do throwError "wrong parameter M587"
    let .forallE _ d t .default := t | throwError "expected explicit binder M588"
    unless d.isConstOf `Sphere.Tasks.M588 do throwError "wrong parameter M588"
    unless t.isConstOf `Sphere.Tasks.M518 do throwError "wrong final target M518"
