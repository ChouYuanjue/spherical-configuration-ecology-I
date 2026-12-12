import Lean
import SphereTasks.Part2
import SphereTasks.Part4
import SphereTasks.Part5
import SphereProofs.M556

open Sphere.Tasks

example : M205 → M446 → M556 := @Sphere.Proofs.verifiedM556
#print axioms Sphere.Proofs.verifiedM556
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM556 | throwError "not a theorem Sphere.Proofs.verifiedM556"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M205"
    unless d.isConstOf `Sphere.Tasks.M205 do throwError "wrong parameter M205"
    let .forallE _ d t .default := t | throwError "expected explicit binder M446"
    unless d.isConstOf `Sphere.Tasks.M446 do throwError "wrong parameter M446"
    unless t.isConstOf `Sphere.Tasks.M556 do throwError "wrong final target M556"
