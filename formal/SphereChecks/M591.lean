import Lean
import SphereTasks.Part1TamBase
import SphereTasks.Part1TamCases
import SphereTasks.Part5B
import SphereProofs.M591

open Sphere.Tasks

example : M159 → M188 → M192 → M591 := @Sphere.Proofs.verifiedM591
#print axioms Sphere.Proofs.verifiedM591
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM591 | throwError "not a theorem Sphere.Proofs.verifiedM591"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M159"
    unless d.isConstOf `Sphere.Tasks.M159 do throwError "wrong parameter M159"
    let .forallE _ d t .default := t | throwError "expected explicit binder M188"
    unless d.isConstOf `Sphere.Tasks.M188 do throwError "wrong parameter M188"
    let .forallE _ d t .default := t | throwError "expected explicit binder M192"
    unless d.isConstOf `Sphere.Tasks.M192 do throwError "wrong parameter M192"
    unless t.isConstOf `Sphere.Tasks.M591 do throwError "wrong final target M591"
