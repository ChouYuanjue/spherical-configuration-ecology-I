import Lean
import SphereTasks.Part1B
import SphereTasks.Part8C
import SphereProofs.M852

open Sphere.Tasks

example : M125 → M129 → M130 → M852 := @Sphere.Proofs.verifiedM852
#print axioms Sphere.Proofs.verifiedM852
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM852 | throwError "not a theorem Sphere.Proofs.verifiedM852"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M125"
    unless d.isConstOf `Sphere.Tasks.M125 do throwError "wrong parameter M125"
    let .forallE _ d t .default := t | throwError "expected explicit binder M129"
    unless d.isConstOf `Sphere.Tasks.M129 do throwError "wrong parameter M129"
    let .forallE _ d t .default := t | throwError "expected explicit binder M130"
    unless d.isConstOf `Sphere.Tasks.M130 do throwError "wrong parameter M130"
    unless t.isConstOf `Sphere.Tasks.M852 do throwError "wrong final target M852"
