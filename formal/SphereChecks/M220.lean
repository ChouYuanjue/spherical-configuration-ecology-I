import Lean
import SphereTasks.Part2
import SphereProofs.M220

open Sphere.Tasks

example : M201 → M202 → M219 → M220 := @Sphere.Proofs.verifiedM220
#print axioms Sphere.Proofs.verifiedM220
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM220 | throwError "not a theorem Sphere.Proofs.verifiedM220"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M201"
    unless d.isConstOf `Sphere.Tasks.M201 do throwError "wrong parameter M201"
    let .forallE _ d t .default := t | throwError "expected explicit binder M202"
    unless d.isConstOf `Sphere.Tasks.M202 do throwError "wrong parameter M202"
    let .forallE _ d t .default := t | throwError "expected explicit binder M219"
    unless d.isConstOf `Sphere.Tasks.M219 do throwError "wrong parameter M219"
    unless t.isConstOf `Sphere.Tasks.M220 do throwError "wrong final target M220"
