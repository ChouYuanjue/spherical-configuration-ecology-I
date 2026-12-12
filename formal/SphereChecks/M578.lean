import Lean
import SphereTasks.Part3
import SphereTasks.Part5
import SphereProofs.M578

open Sphere.Tasks

example : M351 → M356 → M569 → M576 → M577 → M578 := @Sphere.Proofs.verifiedM578
#print axioms Sphere.Proofs.verifiedM578
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM578 | throwError "not a theorem Sphere.Proofs.verifiedM578"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M351"
    unless d.isConstOf `Sphere.Tasks.M351 do throwError "wrong parameter M351"
    let .forallE _ d t .default := t | throwError "expected explicit binder M356"
    unless d.isConstOf `Sphere.Tasks.M356 do throwError "wrong parameter M356"
    let .forallE _ d t .default := t | throwError "expected explicit binder M569"
    unless d.isConstOf `Sphere.Tasks.M569 do throwError "wrong parameter M569"
    let .forallE _ d t .default := t | throwError "expected explicit binder M576"
    unless d.isConstOf `Sphere.Tasks.M576 do throwError "wrong parameter M576"
    let .forallE _ d t .default := t | throwError "expected explicit binder M577"
    unless d.isConstOf `Sphere.Tasks.M577 do throwError "wrong parameter M577"
    unless t.isConstOf `Sphere.Tasks.M578 do throwError "wrong final target M578"
