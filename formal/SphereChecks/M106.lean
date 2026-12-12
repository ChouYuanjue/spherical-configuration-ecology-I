import Lean
import SphereTasks.Part1A
import SphereProofs.M106

open Sphere.Tasks

example : M102 → M106 := @Sphere.Proofs.verifiedM106
#print axioms Sphere.Proofs.verifiedM106
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM106 | throwError "not a theorem Sphere.Proofs.verifiedM106"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M102"
    unless d.isConstOf `Sphere.Tasks.M102 do throwError "wrong parameter M102"
    unless t.isConstOf `Sphere.Tasks.M106 do throwError "wrong final target M106"
