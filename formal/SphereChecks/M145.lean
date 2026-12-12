import Lean
import SphereTasks.Part1B
import SphereProofs.M145

open Sphere.Tasks

example : M145 := @Sphere.Proofs.verifiedM145
#print axioms Sphere.Proofs.verifiedM145
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM145 | throwError "not a theorem Sphere.Proofs.verifiedM145"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M145 do throwError "wrong final target M145"
