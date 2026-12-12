import Lean
import SphereTasks.Part1A
import SphereTasks.Part1B
import SphereTasks.Part5
import SphereProofs.M501

open Sphere.Tasks

example : M101 → M102 → M110 → M130 → M501 := @Sphere.Proofs.verifiedM501
#print axioms Sphere.Proofs.verifiedM501
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM501 | throwError "not a theorem Sphere.Proofs.verifiedM501"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M101"
    unless d.isConstOf `Sphere.Tasks.M101 do throwError "wrong parameter M101"
    let .forallE _ d t .default := t | throwError "expected explicit binder M102"
    unless d.isConstOf `Sphere.Tasks.M102 do throwError "wrong parameter M102"
    let .forallE _ d t .default := t | throwError "expected explicit binder M110"
    unless d.isConstOf `Sphere.Tasks.M110 do throwError "wrong parameter M110"
    let .forallE _ d t .default := t | throwError "expected explicit binder M130"
    unless d.isConstOf `Sphere.Tasks.M130 do throwError "wrong parameter M130"
    unless t.isConstOf `Sphere.Tasks.M501 do throwError "wrong final target M501"
