import Lean
import SphereTasks.Part1A
import SphereProofs.M101

open Sphere.Tasks

example : M101 := @Sphere.Proofs.verifiedM101
#print axioms Sphere.Proofs.verifiedM101
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM101 | throwError "not a theorem Sphere.Proofs.verifiedM101"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M101 do throwError "wrong final target M101"
