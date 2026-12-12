import Lean
import SphereTasks.Part1B
import SphereTasks.Part3
import SphereProofs.M311

open Sphere.Tasks

example : M303 → M121 → M311 := @Sphere.Proofs.verifiedM311
#print axioms Sphere.Proofs.verifiedM311
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM311 | throwError "not a theorem Sphere.Proofs.verifiedM311"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M303"
    unless d.isConstOf `Sphere.Tasks.M303 do throwError "wrong parameter M303"
    let .forallE _ d t .default := t | throwError "expected explicit binder M121"
    unless d.isConstOf `Sphere.Tasks.M121 do throwError "wrong parameter M121"
    unless t.isConstOf `Sphere.Tasks.M311 do throwError "wrong final target M311"
