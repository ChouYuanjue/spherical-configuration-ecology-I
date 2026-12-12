import Lean
import SphereTasks.Part1A
import SphereTasks.Part1C
import SphereProofs.M112

open Sphere.Tasks

example : M101 → M102 → M103 → M108 → M112 := @Sphere.Proofs.verifiedM112
#print axioms Sphere.Proofs.verifiedM112
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM112 | throwError "not a theorem Sphere.Proofs.verifiedM112"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M101"
    unless d.isConstOf `Sphere.Tasks.M101 do throwError "wrong parameter M101"
    let .forallE _ d t .default := t | throwError "expected explicit binder M102"
    unless d.isConstOf `Sphere.Tasks.M102 do throwError "wrong parameter M102"
    let .forallE _ d t .default := t | throwError "expected explicit binder M103"
    unless d.isConstOf `Sphere.Tasks.M103 do throwError "wrong parameter M103"
    let .forallE _ d t .default := t | throwError "expected explicit binder M108"
    unless d.isConstOf `Sphere.Tasks.M108 do throwError "wrong parameter M108"
    unless t.isConstOf `Sphere.Tasks.M112 do throwError "wrong final target M112"
