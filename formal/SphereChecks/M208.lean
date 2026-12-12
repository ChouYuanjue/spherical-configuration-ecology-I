import Lean
import SphereTasks.Part2
import SphereProofs.M208

open Sphere.Tasks

example : M208 := @Sphere.Proofs.verifiedM208
#print axioms Sphere.Proofs.verifiedM208
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM208 | throwError "not a theorem Sphere.Proofs.verifiedM208"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M208 do throwError "wrong final target M208"
