import Lean
import SphereTasks.Part6
import SphereProofs.M623

open Sphere.Tasks

example : M610 → M621 → M615 → M622 → M613 → M612 → M623 := @Sphere.Proofs.verifiedM623
#print axioms Sphere.Proofs.verifiedM623
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM623 | throwError "not a theorem Sphere.Proofs.verifiedM623"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M610"
    unless d.isConstOf `Sphere.Tasks.M610 do throwError "wrong parameter M610"
    let .forallE _ d t .default := t | throwError "expected explicit binder M621"
    unless d.isConstOf `Sphere.Tasks.M621 do throwError "wrong parameter M621"
    let .forallE _ d t .default := t | throwError "expected explicit binder M615"
    unless d.isConstOf `Sphere.Tasks.M615 do throwError "wrong parameter M615"
    let .forallE _ d t .default := t | throwError "expected explicit binder M622"
    unless d.isConstOf `Sphere.Tasks.M622 do throwError "wrong parameter M622"
    let .forallE _ d t .default := t | throwError "expected explicit binder M613"
    unless d.isConstOf `Sphere.Tasks.M613 do throwError "wrong parameter M613"
    let .forallE _ d t .default := t | throwError "expected explicit binder M612"
    unless d.isConstOf `Sphere.Tasks.M612 do throwError "wrong parameter M612"
    unless t.isConstOf `Sphere.Tasks.M623 do throwError "wrong final target M623"
