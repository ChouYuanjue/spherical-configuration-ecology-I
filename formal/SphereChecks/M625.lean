import Lean
import SphereTasks.Part6
import SphereProofs.M625

open Sphere.Tasks

example : M611 → M615 → M621 → M622 → M623 → M624 → M610 → M612 → M613 → M625 := @Sphere.Proofs.verifiedM625
#print axioms Sphere.Proofs.verifiedM625
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM625 | throwError "not a theorem Sphere.Proofs.verifiedM625"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M611"
    unless d.isConstOf `Sphere.Tasks.M611 do throwError "wrong parameter M611"
    let .forallE _ d t .default := t | throwError "expected explicit binder M615"
    unless d.isConstOf `Sphere.Tasks.M615 do throwError "wrong parameter M615"
    let .forallE _ d t .default := t | throwError "expected explicit binder M621"
    unless d.isConstOf `Sphere.Tasks.M621 do throwError "wrong parameter M621"
    let .forallE _ d t .default := t | throwError "expected explicit binder M622"
    unless d.isConstOf `Sphere.Tasks.M622 do throwError "wrong parameter M622"
    let .forallE _ d t .default := t | throwError "expected explicit binder M623"
    unless d.isConstOf `Sphere.Tasks.M623 do throwError "wrong parameter M623"
    let .forallE _ d t .default := t | throwError "expected explicit binder M624"
    unless d.isConstOf `Sphere.Tasks.M624 do throwError "wrong parameter M624"
    let .forallE _ d t .default := t | throwError "expected explicit binder M610"
    unless d.isConstOf `Sphere.Tasks.M610 do throwError "wrong parameter M610"
    let .forallE _ d t .default := t | throwError "expected explicit binder M612"
    unless d.isConstOf `Sphere.Tasks.M612 do throwError "wrong parameter M612"
    let .forallE _ d t .default := t | throwError "expected explicit binder M613"
    unless d.isConstOf `Sphere.Tasks.M613 do throwError "wrong parameter M613"
    unless t.isConstOf `Sphere.Tasks.M625 do throwError "wrong final target M625"
