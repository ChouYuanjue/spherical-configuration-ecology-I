import Lean
import SphereTasks.Part8AB
import SphereProofs.M810

open Sphere.Tasks

example : M810 := @Sphere.Proofs.verifiedM810
#print axioms Sphere.Proofs.verifiedM810
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM810 | throwError "not a theorem Sphere.Proofs.verifiedM810"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M810 do throwError "wrong final target M810"
