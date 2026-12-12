import Lean
import SphereTasks.Part7
import SphereProofs.M726

open Sphere.Tasks

example : M724 → M725 → M726 := @Sphere.Proofs.verifiedM726
#print axioms Sphere.Proofs.verifiedM726
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM726 | throwError "not a theorem Sphere.Proofs.verifiedM726"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M724"
    unless d.isConstOf `Sphere.Tasks.M724 do throwError "wrong parameter M724"
    let .forallE _ d t .default := t | throwError "expected explicit binder M725"
    unless d.isConstOf `Sphere.Tasks.M725 do throwError "wrong parameter M725"
    unless t.isConstOf `Sphere.Tasks.M726 do throwError "wrong final target M726"
