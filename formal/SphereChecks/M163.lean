import Lean
import SphereTasks.Part1TamGraph
import SphereProofs.M163

open Sphere.Tasks

example : M163 := @Sphere.Proofs.verifiedM163
#print axioms Sphere.Proofs.verifiedM163
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM163 | throwError "not a theorem Sphere.Proofs.verifiedM163"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M163 do throwError "wrong final target M163"
