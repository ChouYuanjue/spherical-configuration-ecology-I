import Lean
import SphereTasks.Part4
import SphereProofs.M404

open Sphere.Tasks

example : M404 := @Sphere.Proofs.verifiedM404
#print axioms Sphere.Proofs.verifiedM404
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM404 | throwError "not a theorem Sphere.Proofs.verifiedM404"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M404 do throwError "wrong final target M404"
