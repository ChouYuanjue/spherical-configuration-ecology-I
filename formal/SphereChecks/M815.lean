import Lean
import SphereTasks.Part1A
import SphereTasks.Part2
import SphereTasks.Part3
import SphereTasks.Part5
import SphereTasks.Part8AB
import SphereProofs.M815

open Sphere.Tasks

example : M320 → M811 → M814 → M513 → M514 → M110 → M201 → M202 → M815 := @Sphere.Proofs.verifiedM815
#print axioms Sphere.Proofs.verifiedM815
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM815 | throwError "not a theorem Sphere.Proofs.verifiedM815"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M320"
    unless d.isConstOf `Sphere.Tasks.M320 do throwError "wrong parameter M320"
    let .forallE _ d t .default := t | throwError "expected explicit binder M811"
    unless d.isConstOf `Sphere.Tasks.M811 do throwError "wrong parameter M811"
    let .forallE _ d t .default := t | throwError "expected explicit binder M814"
    unless d.isConstOf `Sphere.Tasks.M814 do throwError "wrong parameter M814"
    let .forallE _ d t .default := t | throwError "expected explicit binder M513"
    unless d.isConstOf `Sphere.Tasks.M513 do throwError "wrong parameter M513"
    let .forallE _ d t .default := t | throwError "expected explicit binder M514"
    unless d.isConstOf `Sphere.Tasks.M514 do throwError "wrong parameter M514"
    let .forallE _ d t .default := t | throwError "expected explicit binder M110"
    unless d.isConstOf `Sphere.Tasks.M110 do throwError "wrong parameter M110"
    let .forallE _ d t .default := t | throwError "expected explicit binder M201"
    unless d.isConstOf `Sphere.Tasks.M201 do throwError "wrong parameter M201"
    let .forallE _ d t .default := t | throwError "expected explicit binder M202"
    unless d.isConstOf `Sphere.Tasks.M202 do throwError "wrong parameter M202"
    unless t.isConstOf `Sphere.Tasks.M815 do throwError "wrong final target M815"
