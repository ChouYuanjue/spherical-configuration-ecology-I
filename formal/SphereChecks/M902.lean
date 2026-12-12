import Lean
import SphereTasks.Finals
import SphereTasks.Part7
import SphereProofs.M902

open Sphere.Tasks

example : M718 → M726 → M736 → M902 := @Sphere.Proofs.verifiedM902
#print axioms Sphere.Proofs.verifiedM902
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM902 | throwError "not a theorem Sphere.Proofs.verifiedM902"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M718"
    unless d.isConstOf `Sphere.Tasks.M718 do throwError "wrong parameter M718"
    let .forallE _ d t .default := t | throwError "expected explicit binder M726"
    unless d.isConstOf `Sphere.Tasks.M726 do throwError "wrong parameter M726"
    let .forallE _ d t .default := t | throwError "expected explicit binder M736"
    unless d.isConstOf `Sphere.Tasks.M736 do throwError "wrong parameter M736"
    unless t.isConstOf `Sphere.Tasks.M902 do throwError "wrong final target M902"
