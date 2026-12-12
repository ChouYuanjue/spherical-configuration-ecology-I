import Lean
import SphereTasks.Part5
import SphereProofs.M582

open Sphere.Tasks

example : M501 → M507 → M512 → M578 → M580 → M581 → M583 → M582 := @Sphere.Proofs.verifiedM582
#print axioms Sphere.Proofs.verifiedM582
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM582 | throwError "not a theorem Sphere.Proofs.verifiedM582"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M501"
    unless d.isConstOf `Sphere.Tasks.M501 do throwError "wrong parameter M501"
    let .forallE _ d t .default := t | throwError "expected explicit binder M507"
    unless d.isConstOf `Sphere.Tasks.M507 do throwError "wrong parameter M507"
    let .forallE _ d t .default := t | throwError "expected explicit binder M512"
    unless d.isConstOf `Sphere.Tasks.M512 do throwError "wrong parameter M512"
    let .forallE _ d t .default := t | throwError "expected explicit binder M578"
    unless d.isConstOf `Sphere.Tasks.M578 do throwError "wrong parameter M578"
    let .forallE _ d t .default := t | throwError "expected explicit binder M580"
    unless d.isConstOf `Sphere.Tasks.M580 do throwError "wrong parameter M580"
    let .forallE _ d t .default := t | throwError "expected explicit binder M581"
    unless d.isConstOf `Sphere.Tasks.M581 do throwError "wrong parameter M581"
    let .forallE _ d t .default := t | throwError "expected explicit binder M583"
    unless d.isConstOf `Sphere.Tasks.M583 do throwError "wrong parameter M583"
    unless t.isConstOf `Sphere.Tasks.M582 do throwError "wrong final target M582"
