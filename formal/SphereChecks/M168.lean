import Lean
import SphereTasks.Part1TamGraph
import SphereProofs.M168

open Sphere.Tasks

example : M168 := @Sphere.Proofs.verifiedM168
#print axioms Sphere.Proofs.verifiedM168
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM168 | throwError "not a theorem Sphere.Proofs.verifiedM168"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M168 do throwError "wrong final target M168"
