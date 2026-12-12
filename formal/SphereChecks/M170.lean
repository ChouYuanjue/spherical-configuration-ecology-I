import Lean
import SphereTasks.Part1TamAngles
import SphereProofs.M170

open Sphere.Tasks

example : M170 := @Sphere.Proofs.verifiedM170
#print axioms Sphere.Proofs.verifiedM170
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM170 | throwError "not a theorem Sphere.Proofs.verifiedM170"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M170 do throwError "wrong final target M170"
