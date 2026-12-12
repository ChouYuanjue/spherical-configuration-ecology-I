import Lean
import SphereTasks.Part1TamBase
import SphereProofs.M159

open Sphere.Tasks

example : M151 → M152 → M159 := @Sphere.Proofs.verifiedM159
#print axioms Sphere.Proofs.verifiedM159
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM159 | throwError "not a theorem Sphere.Proofs.verifiedM159"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M151"
    unless d.isConstOf `Sphere.Tasks.M151 do throwError "wrong parameter M151"
    let .forallE _ d t .default := t | throwError "expected explicit binder M152"
    unless d.isConstOf `Sphere.Tasks.M152 do throwError "wrong parameter M152"
    unless t.isConstOf `Sphere.Tasks.M159 do throwError "wrong final target M159"
