import Lean
import SphereTasks.Part1B
import SphereTasks.Part5
import SphereProofs.M559

open Sphere.Tasks

example : M125 → M558 → M559 := @Sphere.Proofs.verifiedM559
#print axioms Sphere.Proofs.verifiedM559
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM559 | throwError "not a theorem Sphere.Proofs.verifiedM559"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M125"
    unless d.isConstOf `Sphere.Tasks.M125 do throwError "wrong parameter M125"
    let .forallE _ d t .default := t | throwError "expected explicit binder M558"
    unless d.isConstOf `Sphere.Tasks.M558 do throwError "wrong parameter M558"
    unless t.isConstOf `Sphere.Tasks.M559 do throwError "wrong final target M559"
