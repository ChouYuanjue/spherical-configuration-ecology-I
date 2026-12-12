import Lean
import SphereTasks.Part2
import SphereProofs.M206

open Sphere.Tasks

example : M205 → M202 → M206 := @Sphere.Proofs.verifiedM206
#print axioms Sphere.Proofs.verifiedM206
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM206 | throwError "not a theorem Sphere.Proofs.verifiedM206"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M205"
    unless d.isConstOf `Sphere.Tasks.M205 do throwError "wrong parameter M205"
    let .forallE _ d t .default := t | throwError "expected explicit binder M202"
    unless d.isConstOf `Sphere.Tasks.M202 do throwError "wrong parameter M202"
    unless t.isConstOf `Sphere.Tasks.M206 do throwError "wrong final target M206"
