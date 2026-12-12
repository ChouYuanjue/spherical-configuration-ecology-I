import Lean
import SphereTasks.Part1TamLocal
import SphereProofs.M149

open Sphere.Tasks

example : M149 := @Sphere.Proofs.verifiedM149
#print axioms Sphere.Proofs.verifiedM149
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM149 | throwError "not a theorem Sphere.Proofs.verifiedM149"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M149 do throwError "wrong final target M149"
