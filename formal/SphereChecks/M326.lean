import Lean
import SphereTasks.Part3
import SphereProofs.M326

open Sphere.Tasks

example : M326 := @Sphere.Proofs.verifiedM326
#print axioms Sphere.Proofs.verifiedM326
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM326 | throwError "not a theorem Sphere.Proofs.verifiedM326"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M326 do throwError "wrong final target M326"
