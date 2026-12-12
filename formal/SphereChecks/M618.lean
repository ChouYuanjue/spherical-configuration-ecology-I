import Lean
import SphereTasks.Part5
import SphereTasks.Part6
import SphereProofs.M618

open Sphere.Tasks

example : M615 → M617 → M503 → M606 → M612 → M610 → M618 := @Sphere.Proofs.verifiedM618
#print axioms Sphere.Proofs.verifiedM618
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM618 | throwError "not a theorem Sphere.Proofs.verifiedM618"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M615"
    unless d.isConstOf `Sphere.Tasks.M615 do throwError "wrong parameter M615"
    let .forallE _ d t .default := t | throwError "expected explicit binder M617"
    unless d.isConstOf `Sphere.Tasks.M617 do throwError "wrong parameter M617"
    let .forallE _ d t .default := t | throwError "expected explicit binder M503"
    unless d.isConstOf `Sphere.Tasks.M503 do throwError "wrong parameter M503"
    let .forallE _ d t .default := t | throwError "expected explicit binder M606"
    unless d.isConstOf `Sphere.Tasks.M606 do throwError "wrong parameter M606"
    let .forallE _ d t .default := t | throwError "expected explicit binder M612"
    unless d.isConstOf `Sphere.Tasks.M612 do throwError "wrong parameter M612"
    let .forallE _ d t .default := t | throwError "expected explicit binder M610"
    unless d.isConstOf `Sphere.Tasks.M610 do throwError "wrong parameter M610"
    unless t.isConstOf `Sphere.Tasks.M618 do throwError "wrong final target M618"
