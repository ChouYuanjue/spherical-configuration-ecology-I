import Lean
import SphereTasks.Part1B
import SphereTasks.Part5
import SphereProofs.M570

open Sphere.Tasks

example : M122 → M570 := @Sphere.Proofs.verifiedM570
#print axioms Sphere.Proofs.verifiedM570
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM570 | throwError "not a theorem Sphere.Proofs.verifiedM570"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M122"
    unless d.isConstOf `Sphere.Tasks.M122 do throwError "wrong parameter M122"
    unless t.isConstOf `Sphere.Tasks.M570 do throwError "wrong final target M570"
