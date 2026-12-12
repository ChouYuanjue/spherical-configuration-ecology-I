import Lean
import SphereTasks.Part8C
import SphereProofs.M855

open Sphere.Tasks

example : M855 := @Sphere.Proofs.verifiedM855
#print axioms Sphere.Proofs.verifiedM855
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM855 | throwError "not a theorem Sphere.Proofs.verifiedM855"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M855 do throwError "wrong final target M855"
