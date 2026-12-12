import Lean
import SphereTasks.Part1TamAngles
import SphereProofs.M174

open Sphere.Tasks

example : M174 := @Sphere.Proofs.verifiedM174
#print axioms Sphere.Proofs.verifiedM174
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM174 | throwError "not a theorem Sphere.Proofs.verifiedM174"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M174 do throwError "wrong final target M174"
