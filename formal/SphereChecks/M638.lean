import Lean
import SphereTasks.Part6B
import SphereProofs.M638

open Sphere.Tasks

example : M638 := @Sphere.Proofs.verifiedM638
#print axioms Sphere.Proofs.verifiedM638
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM638 | throwError "not a theorem Sphere.Proofs.verifiedM638"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M638 do throwError "wrong final target M638"
