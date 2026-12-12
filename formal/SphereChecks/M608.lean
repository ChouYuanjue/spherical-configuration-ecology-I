import Lean
import SphereTasks.Part6
import SphereTasks.Part6B
import SphereProofs.M608

open Sphere.Tasks

example : M636 → M637 → M638 → M608 := @Sphere.Proofs.verifiedM608
#print axioms Sphere.Proofs.verifiedM608
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM608 | throwError "not a theorem Sphere.Proofs.verifiedM608"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M636"
    unless d.isConstOf `Sphere.Tasks.M636 do throwError "wrong parameter M636"
    let .forallE _ d t .default := t | throwError "expected explicit binder M637"
    unless d.isConstOf `Sphere.Tasks.M637 do throwError "wrong parameter M637"
    let .forallE _ d t .default := t | throwError "expected explicit binder M638"
    unless d.isConstOf `Sphere.Tasks.M638 do throwError "wrong parameter M638"
    unless t.isConstOf `Sphere.Tasks.M608 do throwError "wrong final target M608"
