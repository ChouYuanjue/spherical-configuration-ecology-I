import Lean
import SphereTasks.Part1TamCases
import SphereTasks.Part5
import SphereTasks.Part5B
import SphereProofs.M588

open Sphere.Tasks

example : M517 → M190 → M191 → M588 := @Sphere.Proofs.verifiedM588
#print axioms Sphere.Proofs.verifiedM588
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM588 | throwError "not a theorem Sphere.Proofs.verifiedM588"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M517"
    unless d.isConstOf `Sphere.Tasks.M517 do throwError "wrong parameter M517"
    let .forallE _ d t .default := t | throwError "expected explicit binder M190"
    unless d.isConstOf `Sphere.Tasks.M190 do throwError "wrong parameter M190"
    let .forallE _ d t .default := t | throwError "expected explicit binder M191"
    unless d.isConstOf `Sphere.Tasks.M191 do throwError "wrong parameter M191"
    unless t.isConstOf `Sphere.Tasks.M588 do throwError "wrong final target M588"
