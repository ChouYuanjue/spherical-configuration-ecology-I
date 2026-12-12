import Lean
import SphereTasks.Part8AB
import SphereTasks.Part8E
import SphereProofs.M830

open Sphere.Tasks

example : M811 → M814 → M830 := @Sphere.Proofs.verifiedM830
#print axioms Sphere.Proofs.verifiedM830
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM830 | throwError "not a theorem Sphere.Proofs.verifiedM830"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M811"
    unless d.isConstOf `Sphere.Tasks.M811 do throwError "wrong parameter M811"
    let .forallE _ d t .default := t | throwError "expected explicit binder M814"
    unless d.isConstOf `Sphere.Tasks.M814 do throwError "wrong parameter M814"
    unless t.isConstOf `Sphere.Tasks.M830 do throwError "wrong final target M830"
