import Lean
import SphereTasks.Part2
import SphereProofs.M209

open Sphere.Tasks

example : M206 → M207 → M208 → M202 → M205 → M209 := @Sphere.Proofs.verifiedM209
#print axioms Sphere.Proofs.verifiedM209
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM209 | throwError "not a theorem Sphere.Proofs.verifiedM209"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M206"
    unless d.isConstOf `Sphere.Tasks.M206 do throwError "wrong parameter M206"
    let .forallE _ d t .default := t | throwError "expected explicit binder M207"
    unless d.isConstOf `Sphere.Tasks.M207 do throwError "wrong parameter M207"
    let .forallE _ d t .default := t | throwError "expected explicit binder M208"
    unless d.isConstOf `Sphere.Tasks.M208 do throwError "wrong parameter M208"
    let .forallE _ d t .default := t | throwError "expected explicit binder M202"
    unless d.isConstOf `Sphere.Tasks.M202 do throwError "wrong parameter M202"
    let .forallE _ d t .default := t | throwError "expected explicit binder M205"
    unless d.isConstOf `Sphere.Tasks.M205 do throwError "wrong parameter M205"
    unless t.isConstOf `Sphere.Tasks.M209 do throwError "wrong final target M209"
