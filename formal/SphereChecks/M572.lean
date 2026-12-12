import Lean
import SphereTasks.Part1B
import SphereTasks.Part5
import SphereProofs.M572

open Sphere.Tasks

example : M129 → M572 := @Sphere.Proofs.verifiedM572
#print axioms Sphere.Proofs.verifiedM572
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM572 | throwError "not a theorem Sphere.Proofs.verifiedM572"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M129"
    unless d.isConstOf `Sphere.Tasks.M129 do throwError "wrong parameter M129"
    unless t.isConstOf `Sphere.Tasks.M572 do throwError "wrong final target M572"
