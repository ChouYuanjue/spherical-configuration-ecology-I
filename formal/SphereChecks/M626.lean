import Lean
import SphereTasks.Part1B
import SphereTasks.Part2
import SphereTasks.Part5
import SphereTasks.Part6
import SphereProofs.M626

open Sphere.Tasks

example : M625 → M212 → M503 → M128 → M203 → M201 → M211 → M626 := @Sphere.Proofs.verifiedM626
#print axioms Sphere.Proofs.verifiedM626
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM626 | throwError "not a theorem Sphere.Proofs.verifiedM626"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M625"
    unless d.isConstOf `Sphere.Tasks.M625 do throwError "wrong parameter M625"
    let .forallE _ d t .default := t | throwError "expected explicit binder M212"
    unless d.isConstOf `Sphere.Tasks.M212 do throwError "wrong parameter M212"
    let .forallE _ d t .default := t | throwError "expected explicit binder M503"
    unless d.isConstOf `Sphere.Tasks.M503 do throwError "wrong parameter M503"
    let .forallE _ d t .default := t | throwError "expected explicit binder M128"
    unless d.isConstOf `Sphere.Tasks.M128 do throwError "wrong parameter M128"
    let .forallE _ d t .default := t | throwError "expected explicit binder M203"
    unless d.isConstOf `Sphere.Tasks.M203 do throwError "wrong parameter M203"
    let .forallE _ d t .default := t | throwError "expected explicit binder M201"
    unless d.isConstOf `Sphere.Tasks.M201 do throwError "wrong parameter M201"
    let .forallE _ d t .default := t | throwError "expected explicit binder M211"
    unless d.isConstOf `Sphere.Tasks.M211 do throwError "wrong parameter M211"
    unless t.isConstOf `Sphere.Tasks.M626 do throwError "wrong final target M626"
