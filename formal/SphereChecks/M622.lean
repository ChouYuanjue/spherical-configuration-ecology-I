import Lean
import SphereTasks.Part6
import SphereProofs.M622

open Sphere.Tasks

example : M610 → M612 → M614 → M615 → M621 → M622 := @Sphere.Proofs.verifiedM622
#print axioms Sphere.Proofs.verifiedM622
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM622 | throwError "not a theorem Sphere.Proofs.verifiedM622"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M610"
    unless d.isConstOf `Sphere.Tasks.M610 do throwError "wrong parameter M610"
    let .forallE _ d t .default := t | throwError "expected explicit binder M612"
    unless d.isConstOf `Sphere.Tasks.M612 do throwError "wrong parameter M612"
    let .forallE _ d t .default := t | throwError "expected explicit binder M614"
    unless d.isConstOf `Sphere.Tasks.M614 do throwError "wrong parameter M614"
    let .forallE _ d t .default := t | throwError "expected explicit binder M615"
    unless d.isConstOf `Sphere.Tasks.M615 do throwError "wrong parameter M615"
    let .forallE _ d t .default := t | throwError "expected explicit binder M621"
    unless d.isConstOf `Sphere.Tasks.M621 do throwError "wrong parameter M621"
    unless t.isConstOf `Sphere.Tasks.M622 do throwError "wrong final target M622"
