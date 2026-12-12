import Lean
import SphereTasks.Part1A
import SphereTasks.Part5
import SphereProofs.M533

open Sphere.Tasks

example : M107 → M505 → M523 → M531 → M533 := @Sphere.Proofs.verifiedM533
#print axioms Sphere.Proofs.verifiedM533
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM533 | throwError "not a theorem Sphere.Proofs.verifiedM533"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M107"
    unless d.isConstOf `Sphere.Tasks.M107 do throwError "wrong parameter M107"
    let .forallE _ d t .default := t | throwError "expected explicit binder M505"
    unless d.isConstOf `Sphere.Tasks.M505 do throwError "wrong parameter M505"
    let .forallE _ d t .default := t | throwError "expected explicit binder M523"
    unless d.isConstOf `Sphere.Tasks.M523 do throwError "wrong parameter M523"
    let .forallE _ d t .default := t | throwError "expected explicit binder M531"
    unless d.isConstOf `Sphere.Tasks.M531 do throwError "wrong parameter M531"
    unless t.isConstOf `Sphere.Tasks.M533 do throwError "wrong final target M533"
