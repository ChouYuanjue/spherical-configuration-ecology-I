import Lean
import SphereTasks.Part1TamBase
import SphereTasks.Part1TamLocal
import SphereProofs.M155

open Sphere.Tasks

example : M153 → M155 := @Sphere.Proofs.verifiedM155
#print axioms Sphere.Proofs.verifiedM155
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM155 | throwError "not a theorem Sphere.Proofs.verifiedM155"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M153"
    unless d.isConstOf `Sphere.Tasks.M153 do throwError "wrong parameter M153"
    unless t.isConstOf `Sphere.Tasks.M155 do throwError "wrong final target M155"
