import Lean
import SphereTasks.Part1B
import SphereTasks.Part5
import SphereProofs.M515

open Sphere.Tasks

example : M125 → M515 := @Sphere.Proofs.verifiedM515
#print axioms Sphere.Proofs.verifiedM515
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM515 | throwError "not a theorem Sphere.Proofs.verifiedM515"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M125"
    unless d.isConstOf `Sphere.Tasks.M125 do throwError "wrong parameter M125"
    unless t.isConstOf `Sphere.Tasks.M515 do throwError "wrong final target M515"
