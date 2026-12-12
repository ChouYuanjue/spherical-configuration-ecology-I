import Lean
import SphereTasks.Part2
import SphereProofs.M207

open Sphere.Tasks

example : M207 := @Sphere.Proofs.verifiedM207
#print axioms Sphere.Proofs.verifiedM207
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM207 | throwError "not a theorem Sphere.Proofs.verifiedM207"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M207 do throwError "wrong final target M207"
