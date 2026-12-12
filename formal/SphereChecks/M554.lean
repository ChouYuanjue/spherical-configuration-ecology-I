import Lean
import SphereTasks.Part1A
import SphereTasks.Part5
import SphereProofs.M554

open Sphere.Tasks

example : M108 → M505 → M507 → M536 → M539 → M543 → M550 → M554 := @Sphere.Proofs.verifiedM554
#print axioms Sphere.Proofs.verifiedM554
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM554 | throwError "not a theorem Sphere.Proofs.verifiedM554"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M108"
    unless d.isConstOf `Sphere.Tasks.M108 do throwError "wrong parameter M108"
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
    let .forallE _ d t .default := t | throwError "expected explicit binder M550"
    unless d.isConstOf `Sphere.Tasks.M550 do throwError "wrong parameter M550"
    unless t.isConstOf `Sphere.Tasks.M554 do throwError "wrong final target M554"
