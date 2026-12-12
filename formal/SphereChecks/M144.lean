import Lean
import SphereTasks.Part1B
import SphereProofs.M144

open Sphere.Tasks

example : M144 := @Sphere.Proofs.verifiedM144
#print axioms Sphere.Proofs.verifiedM144
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM144 | throwError "not a theorem Sphere.Proofs.verifiedM144"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M144 do throwError "wrong final target M144"
