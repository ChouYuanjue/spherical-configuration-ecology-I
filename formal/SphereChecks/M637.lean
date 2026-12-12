import Lean
import SphereTasks.Part6B
import SphereProofs.M637

open Sphere.Tasks

example : M637 := @Sphere.Proofs.verifiedM637
#print axioms Sphere.Proofs.verifiedM637
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM637 | throwError "not a theorem Sphere.Proofs.verifiedM637"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M637 do throwError "wrong final target M637"
