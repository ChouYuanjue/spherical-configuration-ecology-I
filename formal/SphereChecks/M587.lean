import Lean
import SphereTasks.Part1TamBase
import SphereTasks.Part1TamCases
import SphereTasks.Part5B
import SphereProofs.M587

open Sphere.Tasks

example : M159 → M189 → M587 := @Sphere.Proofs.verifiedM587
#print axioms Sphere.Proofs.verifiedM587
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM587 | throwError "not a theorem Sphere.Proofs.verifiedM587"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M159"
    unless d.isConstOf `Sphere.Tasks.M159 do throwError "wrong parameter M159"
    let .forallE _ d t .default := t | throwError "expected explicit binder M189"
    unless d.isConstOf `Sphere.Tasks.M189 do throwError "wrong parameter M189"
    unless t.isConstOf `Sphere.Tasks.M587 do throwError "wrong final target M587"
