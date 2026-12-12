import Lean
import SphereTasks.Part5
import SphereProofs.M513

open Sphere.Tasks

example : M513 := @Sphere.Proofs.verifiedM513
#print axioms Sphere.Proofs.verifiedM513
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM513 | throwError "not a theorem Sphere.Proofs.verifiedM513"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M513 do throwError "wrong final target M513"
