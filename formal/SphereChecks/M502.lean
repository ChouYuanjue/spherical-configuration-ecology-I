import Lean
import SphereTasks.Part1B
import SphereTasks.Part5
import SphereProofs.M502

open Sphere.Tasks

example : M125 → M502 := @Sphere.Proofs.verifiedM502
#print axioms Sphere.Proofs.verifiedM502
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM502 | throwError "not a theorem Sphere.Proofs.verifiedM502"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M125"
    unless d.isConstOf `Sphere.Tasks.M125 do throwError "wrong parameter M125"
    unless t.isConstOf `Sphere.Tasks.M502 do throwError "wrong final target M502"
