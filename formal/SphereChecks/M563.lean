import Lean
import SphereTasks.Part1B
import SphereTasks.Part3
import SphereTasks.Part4
import SphereTasks.Part5
import SphereProofs.M563

open Sphere.Tasks

example : M121 → M122 → M333 → M422 → M561 → M563 := @Sphere.Proofs.verifiedM563
#print axioms Sphere.Proofs.verifiedM563
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM563 | throwError "not a theorem Sphere.Proofs.verifiedM563"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M121"
    unless d.isConstOf `Sphere.Tasks.M121 do throwError "wrong parameter M121"
    let .forallE _ d t .default := t | throwError "expected explicit binder M122"
    unless d.isConstOf `Sphere.Tasks.M122 do throwError "wrong parameter M122"
    let .forallE _ d t .default := t | throwError "expected explicit binder M333"
    unless d.isConstOf `Sphere.Tasks.M333 do throwError "wrong parameter M333"
    let .forallE _ d t .default := t | throwError "expected explicit binder M422"
    unless d.isConstOf `Sphere.Tasks.M422 do throwError "wrong parameter M422"
    let .forallE _ d t .default := t | throwError "expected explicit binder M561"
    unless d.isConstOf `Sphere.Tasks.M561 do throwError "wrong parameter M561"
    unless t.isConstOf `Sphere.Tasks.M563 do throwError "wrong final target M563"
