import Lean
import SphereTasks.Part1TamGraph
import SphereProofs.M160

open Sphere.Tasks

example : M160 := @Sphere.Proofs.verifiedM160
#print axioms Sphere.Proofs.verifiedM160
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM160 | throwError "not a theorem Sphere.Proofs.verifiedM160"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M160 do throwError "wrong final target M160"
