import Lean
import SphereTasks.Part1B
import SphereTasks.Part4
import SphereTasks.Part8AB
import SphereProofs.M803

open Sphere.Tasks

example : M121 → M122 → M407 → M803 := @Sphere.Proofs.verifiedM803
#print axioms Sphere.Proofs.verifiedM803
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM803 | throwError "not a theorem Sphere.Proofs.verifiedM803"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M121"
    unless d.isConstOf `Sphere.Tasks.M121 do throwError "wrong parameter M121"
    let .forallE _ d t .default := t | throwError "expected explicit binder M122"
    unless d.isConstOf `Sphere.Tasks.M122 do throwError "wrong parameter M122"
    let .forallE _ d t .default := t | throwError "expected explicit binder M407"
    unless d.isConstOf `Sphere.Tasks.M407 do throwError "wrong parameter M407"
    unless t.isConstOf `Sphere.Tasks.M803 do throwError "wrong final target M803"
