import Lean
import SphereTasks.Part1B
import SphereTasks.Part6
import SphereProofs.M610

open Sphere.Tasks

example : M125 → M129 → M130 → M610 := @Sphere.Proofs.verifiedM610
#print axioms Sphere.Proofs.verifiedM610
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM610 | throwError "not a theorem Sphere.Proofs.verifiedM610"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M125"
    unless d.isConstOf `Sphere.Tasks.M125 do throwError "wrong parameter M125"
    let .forallE _ d t .default := t | throwError "expected explicit binder M129"
    unless d.isConstOf `Sphere.Tasks.M129 do throwError "wrong parameter M129"
    let .forallE _ d t .default := t | throwError "expected explicit binder M130"
    unless d.isConstOf `Sphere.Tasks.M130 do throwError "wrong parameter M130"
    unless t.isConstOf `Sphere.Tasks.M610 do throwError "wrong final target M610"
