import Lean
import SphereTasks.Part1TamBase
import SphereTasks.Part1TamCases
import SphereTasks.Part5B
import SphereProofs.M586

open Sphere.Tasks

example : M159 → M189 → M586 := @Sphere.Proofs.verifiedM586
#print axioms Sphere.Proofs.verifiedM586
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM586 | throwError "not a theorem Sphere.Proofs.verifiedM586"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M159"
    unless d.isConstOf `Sphere.Tasks.M159 do throwError "wrong parameter M159"
    let .forallE _ d t .default := t | throwError "expected explicit binder M189"
    unless d.isConstOf `Sphere.Tasks.M189 do throwError "wrong parameter M189"
    unless t.isConstOf `Sphere.Tasks.M586 do throwError "wrong final target M586"
