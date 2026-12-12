import Lean
import SphereTasks.Part1TamBase
import SphereProofs.M150

open Sphere.Tasks

example : M150 := @Sphere.Proofs.verifiedM150
#print axioms Sphere.Proofs.verifiedM150
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM150 | throwError "not a theorem Sphere.Proofs.verifiedM150"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M150 do throwError "wrong final target M150"
