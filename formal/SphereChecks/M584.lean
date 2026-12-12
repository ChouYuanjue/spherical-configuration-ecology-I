import Lean
import SphereTasks.Part1B
import SphereTasks.Part5
import SphereProofs.M584

open Sphere.Tasks

example : M122 → M124 → M501 → M514 → M582 → M583 → M584 := @Sphere.Proofs.verifiedM584
#print axioms Sphere.Proofs.verifiedM584
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM584 | throwError "not a theorem Sphere.Proofs.verifiedM584"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M122"
    unless d.isConstOf `Sphere.Tasks.M122 do throwError "wrong parameter M122"
    let .forallE _ d t .default := t | throwError "expected explicit binder M124"
    unless d.isConstOf `Sphere.Tasks.M124 do throwError "wrong parameter M124"
    let .forallE _ d t .default := t | throwError "expected explicit binder M501"
    unless d.isConstOf `Sphere.Tasks.M501 do throwError "wrong parameter M501"
    let .forallE _ d t .default := t | throwError "expected explicit binder M514"
    unless d.isConstOf `Sphere.Tasks.M514 do throwError "wrong parameter M514"
    let .forallE _ d t .default := t | throwError "expected explicit binder M582"
    unless d.isConstOf `Sphere.Tasks.M582 do throwError "wrong parameter M582"
    let .forallE _ d t .default := t | throwError "expected explicit binder M583"
    unless d.isConstOf `Sphere.Tasks.M583 do throwError "wrong parameter M583"
    unless t.isConstOf `Sphere.Tasks.M584 do throwError "wrong final target M584"
