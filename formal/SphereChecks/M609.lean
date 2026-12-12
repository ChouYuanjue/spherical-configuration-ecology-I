import Lean
import SphereTasks.Part1B
import SphereTasks.Part6
import SphereProofs.M609

open Sphere.Tasks

example : M608 → M125 → M130 → M609 := @Sphere.Proofs.verifiedM609
#print axioms Sphere.Proofs.verifiedM609
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM609 | throwError "not a theorem Sphere.Proofs.verifiedM609"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M608"
    unless d.isConstOf `Sphere.Tasks.M608 do throwError "wrong parameter M608"
    let .forallE _ d t .default := t | throwError "expected explicit binder M125"
    unless d.isConstOf `Sphere.Tasks.M125 do throwError "wrong parameter M125"
    let .forallE _ d t .default := t | throwError "expected explicit binder M130"
    unless d.isConstOf `Sphere.Tasks.M130 do throwError "wrong parameter M130"
    unless t.isConstOf `Sphere.Tasks.M609 do throwError "wrong final target M609"
