import Lean
import SphereTasks.Part1B
import SphereTasks.Part2
import SphereTasks.Part8AB
import SphereProofs.M802

open Sphere.Tasks

example : M801 → M126 → M201 → M202 → M802 := @Sphere.Proofs.verifiedM802
#print axioms Sphere.Proofs.verifiedM802
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM802 | throwError "not a theorem Sphere.Proofs.verifiedM802"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M801"
    unless d.isConstOf `Sphere.Tasks.M801 do throwError "wrong parameter M801"
    let .forallE _ d t .default := t | throwError "expected explicit binder M126"
    unless d.isConstOf `Sphere.Tasks.M126 do throwError "wrong parameter M126"
    let .forallE _ d t .default := t | throwError "expected explicit binder M201"
    unless d.isConstOf `Sphere.Tasks.M201 do throwError "wrong parameter M201"
    let .forallE _ d t .default := t | throwError "expected explicit binder M202"
    unless d.isConstOf `Sphere.Tasks.M202 do throwError "wrong parameter M202"
    unless t.isConstOf `Sphere.Tasks.M802 do throwError "wrong final target M802"
