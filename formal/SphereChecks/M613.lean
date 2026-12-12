import Lean
import SphereTasks.Part6
import SphereProofs.M613

open Sphere.Tasks

example : M610 → M612 → M613 := @Sphere.Proofs.verifiedM613
#print axioms Sphere.Proofs.verifiedM613
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM613 | throwError "not a theorem Sphere.Proofs.verifiedM613"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M610"
    unless d.isConstOf `Sphere.Tasks.M610 do throwError "wrong parameter M610"
    let .forallE _ d t .default := t | throwError "expected explicit binder M612"
    unless d.isConstOf `Sphere.Tasks.M612 do throwError "wrong parameter M612"
    unless t.isConstOf `Sphere.Tasks.M613 do throwError "wrong final target M613"
