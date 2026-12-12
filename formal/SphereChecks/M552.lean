import Lean
import SphereTasks.Part1A
import SphereTasks.Part5
import SphereProofs.M552

open Sphere.Tasks

example : M109 → M505 → M507 → M536 → M539 → M543 → M551 → M552 := @Sphere.Proofs.verifiedM552
#print axioms Sphere.Proofs.verifiedM552
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM552 | throwError "not a theorem Sphere.Proofs.verifiedM552"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M109"
    unless d.isConstOf `Sphere.Tasks.M109 do throwError "wrong parameter M109"
    let .forallE _ d t .default := t | throwError "expected explicit binder M505"
    unless d.isConstOf `Sphere.Tasks.M505 do throwError "wrong parameter M505"
    let .forallE _ d t .default := t | throwError "expected explicit binder M507"
    unless d.isConstOf `Sphere.Tasks.M507 do throwError "wrong parameter M507"
    let .forallE _ d t .default := t | throwError "expected explicit binder M536"
    unless d.isConstOf `Sphere.Tasks.M536 do throwError "wrong parameter M536"
    let .forallE _ d t .default := t | throwError "expected explicit binder M539"
    unless d.isConstOf `Sphere.Tasks.M539 do throwError "wrong parameter M539"
    let .forallE _ d t .default := t | throwError "expected explicit binder M543"
    unless d.isConstOf `Sphere.Tasks.M543 do throwError "wrong parameter M543"
    let .forallE _ d t .default := t | throwError "expected explicit binder M551"
    unless d.isConstOf `Sphere.Tasks.M551 do throwError "wrong parameter M551"
    unless t.isConstOf `Sphere.Tasks.M552 do throwError "wrong final target M552"
