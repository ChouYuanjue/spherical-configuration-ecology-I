import Lean
import SphereTasks.Part1A
import SphereTasks.Part5
import SphereProofs.M555

open Sphere.Tasks

example : M107 → M505 → M507 → M541 → M544 → M550 → M555 := @Sphere.Proofs.verifiedM555
#print axioms Sphere.Proofs.verifiedM555
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM555 | throwError "not a theorem Sphere.Proofs.verifiedM555"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M107"
    unless d.isConstOf `Sphere.Tasks.M107 do throwError "wrong parameter M107"
    let .forallE _ d t .default := t | throwError "expected explicit binder M505"
    unless d.isConstOf `Sphere.Tasks.M505 do throwError "wrong parameter M505"
    let .forallE _ d t .default := t | throwError "expected explicit binder M507"
    unless d.isConstOf `Sphere.Tasks.M507 do throwError "wrong parameter M507"
    let .forallE _ d t .default := t | throwError "expected explicit binder M541"
    unless d.isConstOf `Sphere.Tasks.M541 do throwError "wrong parameter M541"
    let .forallE _ d t .default := t | throwError "expected explicit binder M544"
    unless d.isConstOf `Sphere.Tasks.M544 do throwError "wrong parameter M544"
    let .forallE _ d t .default := t | throwError "expected explicit binder M550"
    unless d.isConstOf `Sphere.Tasks.M550 do throwError "wrong parameter M550"
    unless t.isConstOf `Sphere.Tasks.M555 do throwError "wrong final target M555"
