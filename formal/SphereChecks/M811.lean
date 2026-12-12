import Lean
import SphereTasks.Part1A
import SphereTasks.Part3
import SphereTasks.Part8AB
import SphereProofs.M811

open Sphere.Tasks

example : M101 → M320 → M811 := @Sphere.Proofs.verifiedM811
#print axioms Sphere.Proofs.verifiedM811
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM811 | throwError "not a theorem Sphere.Proofs.verifiedM811"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M101"
    unless d.isConstOf `Sphere.Tasks.M101 do throwError "wrong parameter M101"
    let .forallE _ d t .default := t | throwError "expected explicit binder M320"
    unless d.isConstOf `Sphere.Tasks.M320 do throwError "wrong parameter M320"
    unless t.isConstOf `Sphere.Tasks.M811 do throwError "wrong final target M811"
