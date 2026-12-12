import Lean
import SphereTasks.Part1B
import SphereTasks.Part4
import SphereProofs.M437

open Sphere.Tasks

example : M435 → M436 → M427 → M405 → M402 → M121 → M122 → M437 := @Sphere.Proofs.verifiedM437
#print axioms Sphere.Proofs.verifiedM437
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM437 | throwError "not a theorem Sphere.Proofs.verifiedM437"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M435"
    unless d.isConstOf `Sphere.Tasks.M435 do throwError "wrong parameter M435"
    let .forallE _ d t .default := t | throwError "expected explicit binder M436"
    unless d.isConstOf `Sphere.Tasks.M436 do throwError "wrong parameter M436"
    let .forallE _ d t .default := t | throwError "expected explicit binder M427"
    unless d.isConstOf `Sphere.Tasks.M427 do throwError "wrong parameter M427"
    let .forallE _ d t .default := t | throwError "expected explicit binder M405"
    unless d.isConstOf `Sphere.Tasks.M405 do throwError "wrong parameter M405"
    let .forallE _ d t .default := t | throwError "expected explicit binder M402"
    unless d.isConstOf `Sphere.Tasks.M402 do throwError "wrong parameter M402"
    let .forallE _ d t .default := t | throwError "expected explicit binder M121"
    unless d.isConstOf `Sphere.Tasks.M121 do throwError "wrong parameter M121"
    let .forallE _ d t .default := t | throwError "expected explicit binder M122"
    unless d.isConstOf `Sphere.Tasks.M122 do throwError "wrong parameter M122"
    unless t.isConstOf `Sphere.Tasks.M437 do throwError "wrong final target M437"
