import Lean
import SphereTasks.Part5
import SphereProofs.M507

open Sphere.Tasks

example : M507 := @Sphere.Proofs.verifiedM507
#print axioms Sphere.Proofs.verifiedM507
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM507 | throwError "not a theorem Sphere.Proofs.verifiedM507"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M507 do throwError "wrong final target M507"
