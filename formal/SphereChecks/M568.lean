import Lean
import SphereTasks.Part1A
import SphereTasks.Part5
import SphereProofs.M568

open Sphere.Tasks

example : M108 → M505 → M567 → M568 := @Sphere.Proofs.verifiedM568
#print axioms Sphere.Proofs.verifiedM568
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM568 | throwError "not a theorem Sphere.Proofs.verifiedM568"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M108"
    unless d.isConstOf `Sphere.Tasks.M108 do throwError "wrong parameter M108"
    let .forallE _ d t .default := t | throwError "expected explicit binder M505"
    unless d.isConstOf `Sphere.Tasks.M505 do throwError "wrong parameter M505"
    let .forallE _ d t .default := t | throwError "expected explicit binder M567"
    unless d.isConstOf `Sphere.Tasks.M567 do throwError "wrong parameter M567"
    unless t.isConstOf `Sphere.Tasks.M568 do throwError "wrong final target M568"
