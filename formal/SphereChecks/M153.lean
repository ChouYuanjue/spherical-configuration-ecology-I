import Lean
import SphereTasks.Part1TamBase
import SphereProofs.M153

open Sphere.Tasks

example : M153 := @Sphere.Proofs.verifiedM153
#print axioms Sphere.Proofs.verifiedM153
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM153 | throwError "not a theorem Sphere.Proofs.verifiedM153"
    let t := decl.type
    unless t.isConstOf `Sphere.Tasks.M153 do throwError "wrong final target M153"
