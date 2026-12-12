import Lean
import SphereTasks.Part3
import SphereProofs.M350

open Sphere.Tasks

example : M350 := @Sphere.Proofs.verifiedM350
#print axioms Sphere.Proofs.verifiedM350
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM350 | throwError "not a theorem Sphere.Proofs.verifiedM350"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M350 do throwError "wrong final target M350"
