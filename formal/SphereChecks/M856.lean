import Lean
import SphereTasks.Part8C
import SphereProofs.M856

open Sphere.Tasks

example : M852 → M854 → M855 → M856 := @Sphere.Proofs.verifiedM856
#print axioms Sphere.Proofs.verifiedM856
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM856 | throwError "not a theorem Sphere.Proofs.verifiedM856"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M852"
    unless d.isConstOf `Sphere.Tasks.M852 do throwError "wrong parameter M852"
    let .forallE _ d t .default := t | throwError "expected explicit binder M854"
    unless d.isConstOf `Sphere.Tasks.M854 do throwError "wrong parameter M854"
    let .forallE _ d t .default := t | throwError "expected explicit binder M855"
    unless d.isConstOf `Sphere.Tasks.M855 do throwError "wrong parameter M855"
    unless t.isConstOf `Sphere.Tasks.M856 do throwError "wrong final target M856"
