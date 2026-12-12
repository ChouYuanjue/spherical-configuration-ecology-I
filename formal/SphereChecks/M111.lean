import Lean
import SphereTasks.Part1A
import SphereTasks.Part1C
import SphereProofs.M111

open Sphere.Tasks

example : M101 → M102 → M107 → M111 := @Sphere.Proofs.verifiedM111
#print axioms Sphere.Proofs.verifiedM111
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM111 | throwError "not a theorem Sphere.Proofs.verifiedM111"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M101"
    unless d.isConstOf `Sphere.Tasks.M101 do throwError "wrong parameter M101"
    let .forallE _ d t .default := t | throwError "expected explicit binder M102"
    unless d.isConstOf `Sphere.Tasks.M102 do throwError "wrong parameter M102"
    let .forallE _ d t .default := t | throwError "expected explicit binder M107"
    unless d.isConstOf `Sphere.Tasks.M107 do throwError "wrong parameter M107"
    unless t.isConstOf `Sphere.Tasks.M111 do throwError "wrong final target M111"
