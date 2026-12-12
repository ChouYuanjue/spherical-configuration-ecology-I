import Lean
import SphereTasks.Part5C
import SphereProofs.M592

open Sphere.Tasks

example : M592 := @Sphere.Proofs.verifiedM592
#print axioms Sphere.Proofs.verifiedM592
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM592 | throwError "not a theorem Sphere.Proofs.verifiedM592"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M592 do throwError "wrong final target M592"
