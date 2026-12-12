import Lean
import SphereTasks.Part5
import SphereProofs.M548

open Sphere.Tasks

example : M548 := @Sphere.Proofs.verifiedM548
#print axioms Sphere.Proofs.verifiedM548
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM548 | throwError "not a theorem Sphere.Proofs.verifiedM548"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M548 do throwError "wrong final target M548"
