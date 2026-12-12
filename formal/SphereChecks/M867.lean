import Lean
import SphereTasks.Part8C
import SphereProofs.M867

open Sphere.Tasks

example : M851 → M852 → M854 → M857 → M866 → M867 := @Sphere.Proofs.verifiedM867
#print axioms Sphere.Proofs.verifiedM867
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM867 | throwError "not a theorem Sphere.Proofs.verifiedM867"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M851"
    unless d.isConstOf `Sphere.Tasks.M851 do throwError "wrong parameter M851"
    let .forallE _ d t .default := t | throwError "expected explicit binder M852"
    unless d.isConstOf `Sphere.Tasks.M852 do throwError "wrong parameter M852"
    let .forallE _ d t .default := t | throwError "expected explicit binder M854"
    unless d.isConstOf `Sphere.Tasks.M854 do throwError "wrong parameter M854"
    let .forallE _ d t .default := t | throwError "expected explicit binder M857"
    unless d.isConstOf `Sphere.Tasks.M857 do throwError "wrong parameter M857"
    let .forallE _ d t .default := t | throwError "expected explicit binder M866"
    unless d.isConstOf `Sphere.Tasks.M866 do throwError "wrong parameter M866"
    unless t.isConstOf `Sphere.Tasks.M867 do throwError "wrong final target M867"
