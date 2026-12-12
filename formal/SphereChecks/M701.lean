import Lean
import SphereTasks.Part7
import SphereProofs.M701

open Sphere.Tasks

example : M701 := @Sphere.Proofs.verifiedM701
#print axioms Sphere.Proofs.verifiedM701
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM701 | throwError "not a theorem Sphere.Proofs.verifiedM701"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M701 do throwError "wrong final target M701"
