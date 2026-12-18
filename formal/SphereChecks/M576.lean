import Lean
import SphereTasks.Part5
import SphereTasks.CubeDeficit
import SphereProofs.M576

open Sphere.Tasks

example : M572 → M575 → M576 := @Sphere.Proofs.verifiedM576
#print axioms Sphere.Proofs.verifiedM576
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM576 | throwError "not a theorem Sphere.Proofs.verifiedM576"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M572"
    unless d.isConstOf `Sphere.Tasks.M572 do throwError "wrong parameter M572"
    let .forallE _ d t .default := t | throwError "expected explicit binder M575"
    unless d.isConstOf `Sphere.Tasks.M575 do throwError "wrong parameter M575"
    unless t.isConstOf `Sphere.Tasks.M576 do throwError "wrong final target M576"
