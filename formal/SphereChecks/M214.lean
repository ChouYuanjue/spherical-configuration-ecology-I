import Lean
import SphereTasks.Part2
import SphereProofs.M214

open Sphere.Tasks

example : M205 → M206 → M207 → M208 → M214 := @Sphere.Proofs.verifiedM214
#print axioms Sphere.Proofs.verifiedM214
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM214 | throwError "not a theorem Sphere.Proofs.verifiedM214"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M205"
    unless d.isConstOf `Sphere.Tasks.M205 do throwError "wrong parameter M205"
    let .forallE _ d t .default := t | throwError "expected explicit binder M206"
    unless d.isConstOf `Sphere.Tasks.M206 do throwError "wrong parameter M206"
    let .forallE _ d t .default := t | throwError "expected explicit binder M207"
    unless d.isConstOf `Sphere.Tasks.M207 do throwError "wrong parameter M207"
    let .forallE _ d t .default := t | throwError "expected explicit binder M208"
    unless d.isConstOf `Sphere.Tasks.M208 do throwError "wrong parameter M208"
    unless t.isConstOf `Sphere.Tasks.M214 do throwError "wrong final target M214"
