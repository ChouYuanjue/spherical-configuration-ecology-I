import Lean
import SphereTasks.Part1B
import SphereTasks.Part6
import SphereProofs.M612

open Sphere.Tasks

example : M610 → M611 → M130 → M612 := @Sphere.Proofs.verifiedM612
#print axioms Sphere.Proofs.verifiedM612
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM612 | throwError "not a theorem Sphere.Proofs.verifiedM612"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M610"
    unless d.isConstOf `Sphere.Tasks.M610 do throwError "wrong parameter M610"
    let .forallE _ d t .default := t | throwError "expected explicit binder M611"
    unless d.isConstOf `Sphere.Tasks.M611 do throwError "wrong parameter M611"
    let .forallE _ d t .default := t | throwError "expected explicit binder M130"
    unless d.isConstOf `Sphere.Tasks.M130 do throwError "wrong parameter M130"
    unless t.isConstOf `Sphere.Tasks.M612 do throwError "wrong final target M612"
