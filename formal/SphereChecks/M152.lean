import Lean
import SphereTasks.Part1TamBase
import SphereProofs.M152

open Sphere.Tasks

example : M152 := @Sphere.Proofs.verifiedM152
#print axioms Sphere.Proofs.verifiedM152
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM152 | throwError "not a theorem Sphere.Proofs.verifiedM152"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M152 do throwError "wrong final target M152"
