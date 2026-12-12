import Lean
import SphereTasks.Part1B
import SphereTasks.Part2
import SphereTasks.Part6
import SphereProofs.M619

open Sphere.Tasks

example : M617 → M618 → M212 → M128 → M203 → M201 → M211 → M619 := @Sphere.Proofs.verifiedM619
#print axioms Sphere.Proofs.verifiedM619
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM619 | throwError "not a theorem Sphere.Proofs.verifiedM619"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M617"
    unless d.isConstOf `Sphere.Tasks.M617 do throwError "wrong parameter M617"
    let .forallE _ d t .default := t | throwError "expected explicit binder M618"
    unless d.isConstOf `Sphere.Tasks.M618 do throwError "wrong parameter M618"
    let .forallE _ d t .default := t | throwError "expected explicit binder M212"
    unless d.isConstOf `Sphere.Tasks.M212 do throwError "wrong parameter M212"
    let .forallE _ d t .default := t | throwError "expected explicit binder M128"
    unless d.isConstOf `Sphere.Tasks.M128 do throwError "wrong parameter M128"
    let .forallE _ d t .default := t | throwError "expected explicit binder M203"
    unless d.isConstOf `Sphere.Tasks.M203 do throwError "wrong parameter M203"
    let .forallE _ d t .default := t | throwError "expected explicit binder M201"
    unless d.isConstOf `Sphere.Tasks.M201 do throwError "wrong parameter M201"
    let .forallE _ d t .default := t | throwError "expected explicit binder M211"
    unless d.isConstOf `Sphere.Tasks.M211 do throwError "wrong parameter M211"
    unless t.isConstOf `Sphere.Tasks.M619 do throwError "wrong final target M619"
