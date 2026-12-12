import Lean
import SphereTasks.Part8C
import SphereProofs.M858

open Sphere.Tasks

example : M852 → M854 → M855 → M856 → M858 := @Sphere.Proofs.verifiedM858
#print axioms Sphere.Proofs.verifiedM858
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM858 | throwError "not a theorem Sphere.Proofs.verifiedM858"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M852"
    unless d.isConstOf `Sphere.Tasks.M852 do throwError "wrong parameter M852"
    let .forallE _ d t .default := t | throwError "expected explicit binder M854"
    unless d.isConstOf `Sphere.Tasks.M854 do throwError "wrong parameter M854"
    let .forallE _ d t .default := t | throwError "expected explicit binder M855"
    unless d.isConstOf `Sphere.Tasks.M855 do throwError "wrong parameter M855"
    let .forallE _ d t .default := t | throwError "expected explicit binder M856"
    unless d.isConstOf `Sphere.Tasks.M856 do throwError "wrong parameter M856"
    unless t.isConstOf `Sphere.Tasks.M858 do throwError "wrong final target M858"
