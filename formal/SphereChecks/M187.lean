import Lean
import SphereTasks.Part1TamCases
import SphereProofs.M187

open Sphere.Tasks

example : M187 := @Sphere.Proofs.verifiedM187
#print axioms Sphere.Proofs.verifiedM187
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM187 | throwError "not a theorem Sphere.Proofs.verifiedM187"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M187 do throwError "wrong final target M187"
