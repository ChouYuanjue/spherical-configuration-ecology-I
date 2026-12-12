import Lean
import SphereTasks.Part2
import SphereProofs.M226

open Sphere.Tasks

example : M224 → M225 → M226 := @Sphere.Proofs.verifiedM226
#print axioms Sphere.Proofs.verifiedM226
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM226 | throwError "not a theorem Sphere.Proofs.verifiedM226"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M224"
    unless d.isConstOf `Sphere.Tasks.M224 do throwError "wrong parameter M224"
    let .forallE _ d t .default := t | throwError "expected explicit binder M225"
    unless d.isConstOf `Sphere.Tasks.M225 do throwError "wrong parameter M225"
    unless t.isConstOf `Sphere.Tasks.M226 do throwError "wrong final target M226"
