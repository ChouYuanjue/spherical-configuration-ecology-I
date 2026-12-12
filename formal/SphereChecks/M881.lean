import Lean
import SphereTasks.Part8D
import SphereProofs.M881

open Sphere.Tasks

example : M881 := @Sphere.Proofs.verifiedM881
#print axioms Sphere.Proofs.verifiedM881
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM881 | throwError "not a theorem Sphere.Proofs.verifiedM881"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M881 do throwError "wrong final target M881"
