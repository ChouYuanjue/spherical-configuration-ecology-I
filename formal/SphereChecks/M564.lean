import Lean
import SphereTasks.Part2
import SphereTasks.Part3
import SphereTasks.Part4
import SphereTasks.Part5
import SphereProofs.M564

open Sphere.Tasks

example : M332 → M422 → M204 → M501 → M514 → M561 → M562 → M563 → M201 → M564 := @Sphere.Proofs.verifiedM564
#print axioms Sphere.Proofs.verifiedM564
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM564 | throwError "not a theorem Sphere.Proofs.verifiedM564"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M332"
    unless d.isConstOf `Sphere.Tasks.M332 do throwError "wrong parameter M332"
    let .forallE _ d t .default := t | throwError "expected explicit binder M422"
    unless d.isConstOf `Sphere.Tasks.M422 do throwError "wrong parameter M422"
    let .forallE _ d t .default := t | throwError "expected explicit binder M204"
    unless d.isConstOf `Sphere.Tasks.M204 do throwError "wrong parameter M204"
    let .forallE _ d t .default := t | throwError "expected explicit binder M501"
    unless d.isConstOf `Sphere.Tasks.M501 do throwError "wrong parameter M501"
    let .forallE _ d t .default := t | throwError "expected explicit binder M514"
    unless d.isConstOf `Sphere.Tasks.M514 do throwError "wrong parameter M514"
    let .forallE _ d t .default := t | throwError "expected explicit binder M561"
    unless d.isConstOf `Sphere.Tasks.M561 do throwError "wrong parameter M561"
    let .forallE _ d t .default := t | throwError "expected explicit binder M562"
    unless d.isConstOf `Sphere.Tasks.M562 do throwError "wrong parameter M562"
    let .forallE _ d t .default := t | throwError "expected explicit binder M563"
    unless d.isConstOf `Sphere.Tasks.M563 do throwError "wrong parameter M563"
    let .forallE _ d t .default := t | throwError "expected explicit binder M201"
    unless d.isConstOf `Sphere.Tasks.M201 do throwError "wrong parameter M201"
    unless t.isConstOf `Sphere.Tasks.M564 do throwError "wrong final target M564"
