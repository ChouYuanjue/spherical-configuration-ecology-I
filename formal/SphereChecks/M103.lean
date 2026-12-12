import Lean
import SphereTasks.Part1A
import SphereProofs.M103

open Sphere.Tasks

example : M103 := @Sphere.Proofs.verifiedM103
#print axioms Sphere.Proofs.verifiedM103
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM103 | throwError "not a theorem Sphere.Proofs.verifiedM103"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M103 do throwError "wrong final target M103"
