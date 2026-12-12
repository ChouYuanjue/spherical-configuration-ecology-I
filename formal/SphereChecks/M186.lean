import Lean
import SphereTasks.Part1TamCases
import SphereTasks.Part1TamGraph
import SphereTasks.Part1TamLocal
import SphereProofs.M186

open Sphere.Tasks

example : M154 → M155 → M156 → M157 → M169 → M180 → M181 → M182 → M183 → M184 → M185 → M186 := @Sphere.Proofs.verifiedM186
#print axioms Sphere.Proofs.verifiedM186
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM186 | throwError "not a theorem Sphere.Proofs.verifiedM186"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M154"
    unless d.isConstOf `Sphere.Tasks.M154 do throwError "wrong parameter M154"
    let .forallE _ d t .default := t | throwError "expected explicit binder M155"
    unless d.isConstOf `Sphere.Tasks.M155 do throwError "wrong parameter M155"
    let .forallE _ d t .default := t | throwError "expected explicit binder M156"
    unless d.isConstOf `Sphere.Tasks.M156 do throwError "wrong parameter M156"
    let .forallE _ d t .default := t | throwError "expected explicit binder M157"
    unless d.isConstOf `Sphere.Tasks.M157 do throwError "wrong parameter M157"
    let .forallE _ d t .default := t | throwError "expected explicit binder M169"
    unless d.isConstOf `Sphere.Tasks.M169 do throwError "wrong parameter M169"
    let .forallE _ d t .default := t | throwError "expected explicit binder M180"
    unless d.isConstOf `Sphere.Tasks.M180 do throwError "wrong parameter M180"
    let .forallE _ d t .default := t | throwError "expected explicit binder M181"
    unless d.isConstOf `Sphere.Tasks.M181 do throwError "wrong parameter M181"
    let .forallE _ d t .default := t | throwError "expected explicit binder M182"
    unless d.isConstOf `Sphere.Tasks.M182 do throwError "wrong parameter M182"
    let .forallE _ d t .default := t | throwError "expected explicit binder M183"
    unless d.isConstOf `Sphere.Tasks.M183 do throwError "wrong parameter M183"
    let .forallE _ d t .default := t | throwError "expected explicit binder M184"
    unless d.isConstOf `Sphere.Tasks.M184 do throwError "wrong parameter M184"
    let .forallE _ d t .default := t | throwError "expected explicit binder M185"
    unless d.isConstOf `Sphere.Tasks.M185 do throwError "wrong parameter M185"
    unless t.isConstOf `Sphere.Tasks.M186 do throwError "wrong final target M186"
