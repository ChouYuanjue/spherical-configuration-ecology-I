import Lean
import SphereTasks.Part1A
import SphereTasks.Part5
import SphereTasks.Part6
import SphereProofs.M620

open Sphere.Tasks

example : M619 → M505 → M107 → M620 := @Sphere.Proofs.verifiedM620
#print axioms Sphere.Proofs.verifiedM620
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM620 | throwError "not a theorem Sphere.Proofs.verifiedM620"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M619"
    unless d.isConstOf `Sphere.Tasks.M619 do throwError "wrong parameter M619"
    let .forallE _ d t .default := t | throwError "expected explicit binder M505"
    unless d.isConstOf `Sphere.Tasks.M505 do throwError "wrong parameter M505"
    let .forallE _ d t .default := t | throwError "expected explicit binder M107"
    unless d.isConstOf `Sphere.Tasks.M107 do throwError "wrong parameter M107"
    unless t.isConstOf `Sphere.Tasks.M620 do throwError "wrong final target M620"
