import Lean
import SphereTasks.Part1TamBase
import SphereTasks.Part1TamCases
import SphereTasks.Part5B
import SphereProofs.M590

open Sphere.Tasks

example : M159 → M188 → M590 := @Sphere.Proofs.verifiedM590
#print axioms Sphere.Proofs.verifiedM590
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM590 | throwError "not a theorem Sphere.Proofs.verifiedM590"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M159"
    unless d.isConstOf `Sphere.Tasks.M159 do throwError "wrong parameter M159"
    let .forallE _ d t .default := t | throwError "expected explicit binder M188"
    unless d.isConstOf `Sphere.Tasks.M188 do throwError "wrong parameter M188"
    unless t.isConstOf `Sphere.Tasks.M590 do throwError "wrong final target M590"
