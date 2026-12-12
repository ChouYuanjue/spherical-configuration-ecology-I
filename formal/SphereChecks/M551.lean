import Lean
import SphereTasks.Part5
import SphereProofs.M551

open Sphere.Tasks

example : M534 → M551 := @Sphere.Proofs.verifiedM551
#print axioms Sphere.Proofs.verifiedM551
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM551 | throwError "not a theorem Sphere.Proofs.verifiedM551"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M534"
    unless d.isConstOf `Sphere.Tasks.M534 do throwError "wrong parameter M534"
    unless t.isConstOf `Sphere.Tasks.M551 do throwError "wrong final target M551"
