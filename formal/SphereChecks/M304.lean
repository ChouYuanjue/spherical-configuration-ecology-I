import Lean
import SphereTasks.Part3
import SphereProofs.M304

open Sphere.Tasks

example : M304 := @Sphere.Proofs.verifiedM304
#print axioms Sphere.Proofs.verifiedM304
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM304 | throwError "not a theorem Sphere.Proofs.verifiedM304"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M304 do throwError "wrong final target M304"
