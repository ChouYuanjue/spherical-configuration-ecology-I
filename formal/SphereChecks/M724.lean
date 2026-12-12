import Lean
import SphereTasks.Part7
import SphereProofs.M724

open Sphere.Tasks

example : M719 → M720 → M721 → M722 → M723 → M724 := @Sphere.Proofs.verifiedM724
#print axioms Sphere.Proofs.verifiedM724
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM724 | throwError "not a theorem Sphere.Proofs.verifiedM724"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M719"
    unless d.isConstOf `Sphere.Tasks.M719 do throwError "wrong parameter M719"
    let .forallE _ d t .default := t | throwError "expected explicit binder M720"
    unless d.isConstOf `Sphere.Tasks.M720 do throwError "wrong parameter M720"
    let .forallE _ d t .default := t | throwError "expected explicit binder M721"
    unless d.isConstOf `Sphere.Tasks.M721 do throwError "wrong parameter M721"
    let .forallE _ d t .default := t | throwError "expected explicit binder M722"
    unless d.isConstOf `Sphere.Tasks.M722 do throwError "wrong parameter M722"
    let .forallE _ d t .default := t | throwError "expected explicit binder M723"
    unless d.isConstOf `Sphere.Tasks.M723 do throwError "wrong parameter M723"
    unless t.isConstOf `Sphere.Tasks.M724 do throwError "wrong final target M724"
