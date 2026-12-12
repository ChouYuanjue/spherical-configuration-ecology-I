import Lean
import SphereTasks.Part1A
import SphereTasks.Part5
import SphereTasks.Part6
import SphereProofs.M627

open Sphere.Tasks

example : M626 → M505 → M103 → M627 := @Sphere.Proofs.verifiedM627
#print axioms Sphere.Proofs.verifiedM627
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM627 | throwError "not a theorem Sphere.Proofs.verifiedM627"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M626"
    unless d.isConstOf `Sphere.Tasks.M626 do throwError "wrong parameter M626"
    let .forallE _ d t .default := t | throwError "expected explicit binder M505"
    unless d.isConstOf `Sphere.Tasks.M505 do throwError "wrong parameter M505"
    let .forallE _ d t .default := t | throwError "expected explicit binder M103"
    unless d.isConstOf `Sphere.Tasks.M103 do throwError "wrong parameter M103"
    unless t.isConstOf `Sphere.Tasks.M627 do throwError "wrong final target M627"
