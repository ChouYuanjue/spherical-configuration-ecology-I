import Lean
import SphereTasks.Part1A
import SphereTasks.Part5
import SphereProofs.M585

open Sphere.Tasks

example : M108 → M505 → M584 → M585 := @Sphere.Proofs.verifiedM585
#print axioms Sphere.Proofs.verifiedM585
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM585 | throwError "not a theorem Sphere.Proofs.verifiedM585"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M108"
    unless d.isConstOf `Sphere.Tasks.M108 do throwError "wrong parameter M108"
    let .forallE _ d t .default := t | throwError "expected explicit binder M505"
    unless d.isConstOf `Sphere.Tasks.M505 do throwError "wrong parameter M505"
    let .forallE _ d t .default := t | throwError "expected explicit binder M584"
    unless d.isConstOf `Sphere.Tasks.M584 do throwError "wrong parameter M584"
    unless t.isConstOf `Sphere.Tasks.M585 do throwError "wrong final target M585"
