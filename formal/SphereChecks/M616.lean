import Lean
import SphereTasks.Part6
import SphereProofs.M616

open Sphere.Tasks

example : M606 → M610 → M612 → M613 → M616 := @Sphere.Proofs.verifiedM616
#print axioms Sphere.Proofs.verifiedM616
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM616 | throwError "not a theorem Sphere.Proofs.verifiedM616"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M606"
    unless d.isConstOf `Sphere.Tasks.M606 do throwError "wrong parameter M606"
    let .forallE _ d t .default := t | throwError "expected explicit binder M610"
    unless d.isConstOf `Sphere.Tasks.M610 do throwError "wrong parameter M610"
    let .forallE _ d t .default := t | throwError "expected explicit binder M612"
    unless d.isConstOf `Sphere.Tasks.M612 do throwError "wrong parameter M612"
    let .forallE _ d t .default := t | throwError "expected explicit binder M613"
    unless d.isConstOf `Sphere.Tasks.M613 do throwError "wrong parameter M613"
    unless t.isConstOf `Sphere.Tasks.M616 do throwError "wrong final target M616"
