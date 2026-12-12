import Lean
import SphereTasks.Part6
import SphereProofs.M632

open Sphere.Tasks

example : M628 → M629 → M630 → M631 → M632 := @Sphere.Proofs.verifiedM632
#print axioms Sphere.Proofs.verifiedM632
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM632 | throwError "not a theorem Sphere.Proofs.verifiedM632"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M628"
    unless d.isConstOf `Sphere.Tasks.M628 do throwError "wrong parameter M628"
    let .forallE _ d t .default := t | throwError "expected explicit binder M629"
    unless d.isConstOf `Sphere.Tasks.M629 do throwError "wrong parameter M629"
    let .forallE _ d t .default := t | throwError "expected explicit binder M630"
    unless d.isConstOf `Sphere.Tasks.M630 do throwError "wrong parameter M630"
    let .forallE _ d t .default := t | throwError "expected explicit binder M631"
    unless d.isConstOf `Sphere.Tasks.M631 do throwError "wrong parameter M631"
    unless t.isConstOf `Sphere.Tasks.M632 do throwError "wrong final target M632"
