import Lean
import SphereTasks.Part6
import SphereProofs.M606

open Sphere.Tasks

example : M603 → M604 → M605 → M606 := @Sphere.Proofs.verifiedM606
#print axioms Sphere.Proofs.verifiedM606
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM606 | throwError "not a theorem Sphere.Proofs.verifiedM606"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M603"
    unless d.isConstOf `Sphere.Tasks.M603 do throwError "wrong parameter M603"
    let .forallE _ d t .default := t | throwError "expected explicit binder M604"
    unless d.isConstOf `Sphere.Tasks.M604 do throwError "wrong parameter M604"
    let .forallE _ d t .default := t | throwError "expected explicit binder M605"
    unless d.isConstOf `Sphere.Tasks.M605 do throwError "wrong parameter M605"
    unless t.isConstOf `Sphere.Tasks.M606 do throwError "wrong final target M606"
