import Lean
import SphereTasks.Part6
import SphereProofs.M631

open Sphere.Tasks

example : M631 := @Sphere.Proofs.verifiedM631
#print axioms Sphere.Proofs.verifiedM631
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM631 | throwError "not a theorem Sphere.Proofs.verifiedM631"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M631 do throwError "wrong final target M631"
