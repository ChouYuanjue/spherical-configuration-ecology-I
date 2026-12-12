import Lean
import SphereTasks.Part1B
import SphereTasks.Part8AB
import SphereProofs.M820

open Sphere.Tasks

example : M121 → M820 := @Sphere.Proofs.verifiedM820
#print axioms Sphere.Proofs.verifiedM820
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM820 | throwError "not a theorem Sphere.Proofs.verifiedM820"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M121"
    unless d.isConstOf `Sphere.Tasks.M121 do throwError "wrong parameter M121"
    unless t.isConstOf `Sphere.Tasks.M820 do throwError "wrong final target M820"
