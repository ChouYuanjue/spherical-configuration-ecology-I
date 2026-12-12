import Lean
import SphereTasks.Part5
import SphereProofs.M525

open Sphere.Tasks

example : M525 := @Sphere.Proofs.verifiedM525
#print axioms Sphere.Proofs.verifiedM525
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM525 | throwError "not a theorem Sphere.Proofs.verifiedM525"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M525 do throwError "wrong final target M525"
