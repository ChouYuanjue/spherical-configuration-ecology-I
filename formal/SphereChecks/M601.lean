import Lean
import SphereTasks.Part6
import SphereProofs.M601

open Sphere.Tasks

example : M601 := @Sphere.Proofs.verifiedM601
#print axioms Sphere.Proofs.verifiedM601
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM601 | throwError "not a theorem Sphere.Proofs.verifiedM601"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M601 do throwError "wrong final target M601"
