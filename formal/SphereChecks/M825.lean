import Lean
import SphereTasks.Part2
import SphereTasks.Part4
import SphereTasks.Part7
import SphereTasks.Part8AB
import SphereProofs.M825

open Sphere.Tasks

example : M821 → M822 → M823 → M202 → M201 → M701 → M403 → M825 := @Sphere.Proofs.verifiedM825
#print axioms Sphere.Proofs.verifiedM825
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM825 | throwError "not a theorem Sphere.Proofs.verifiedM825"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M821"
    unless d.isConstOf `Sphere.Tasks.M821 do throwError "wrong parameter M821"
    let .forallE _ d t .default := t | throwError "expected explicit binder M822"
    unless d.isConstOf `Sphere.Tasks.M822 do throwError "wrong parameter M822"
    let .forallE _ d t .default := t | throwError "expected explicit binder M823"
    unless d.isConstOf `Sphere.Tasks.M823 do throwError "wrong parameter M823"
    let .forallE _ d t .default := t | throwError "expected explicit binder M202"
    unless d.isConstOf `Sphere.Tasks.M202 do throwError "wrong parameter M202"
    let .forallE _ d t .default := t | throwError "expected explicit binder M201"
    unless d.isConstOf `Sphere.Tasks.M201 do throwError "wrong parameter M201"
    let .forallE _ d t .default := t | throwError "expected explicit binder M701"
    unless d.isConstOf `Sphere.Tasks.M701 do throwError "wrong parameter M701"
    let .forallE _ d t .default := t | throwError "expected explicit binder M403"
    unless d.isConstOf `Sphere.Tasks.M403 do throwError "wrong parameter M403"
    unless t.isConstOf `Sphere.Tasks.M825 do throwError "wrong final target M825"
