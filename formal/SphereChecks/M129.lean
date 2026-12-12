import Lean
import SphereTasks.Part1B
import SphereProofs.M129

open Sphere.Tasks

example : M129 := @Sphere.Proofs.verifiedM129
#print axioms Sphere.Proofs.verifiedM129
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM129 | throwError "not a theorem Sphere.Proofs.verifiedM129"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M129 do throwError "wrong final target M129"
