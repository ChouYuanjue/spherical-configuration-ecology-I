import Lean
import SphereTasks.Part1B
import SphereTasks.Part5
import SphereProofs.M521

open Sphere.Tasks

example : M517 → M125 → M521 := @Sphere.Proofs.verifiedM521
#print axioms Sphere.Proofs.verifiedM521
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM521 | throwError "not a theorem Sphere.Proofs.verifiedM521"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M517"
    unless d.isConstOf `Sphere.Tasks.M517 do throwError "wrong parameter M517"
    let .forallE _ d t .default := t | throwError "expected explicit binder M125"
    unless d.isConstOf `Sphere.Tasks.M125 do throwError "wrong parameter M125"
    unless t.isConstOf `Sphere.Tasks.M521 do throwError "wrong final target M521"
