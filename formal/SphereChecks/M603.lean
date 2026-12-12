import Lean
import SphereTasks.Part6
import SphereProofs.M603

open Sphere.Tasks

example : M601 → M603 := @Sphere.Proofs.verifiedM603
#print axioms Sphere.Proofs.verifiedM603
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM603 | throwError "not a theorem Sphere.Proofs.verifiedM603"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M601"
    unless d.isConstOf `Sphere.Tasks.M601 do throwError "wrong parameter M601"
    unless t.isConstOf `Sphere.Tasks.M603 do throwError "wrong final target M603"
