import Lean
import SphereTasks.Part1TamGraph
import SphereProofs.M169

open Sphere.Tasks

example : M160 → M161 → M162 → M163 → M164 → M165 → M166 → M167 → M168 → M169 := @Sphere.Proofs.verifiedM169
#print axioms Sphere.Proofs.verifiedM169
run_cmd do
    let some (.thmInfo decl) := (← Lean.getEnv).find? `Sphere.Proofs.verifiedM169 | throwError "not a theorem Sphere.Proofs.verifiedM169"
    let t := decl.type
    let .forallE _ d t .default := t | throwError "expected explicit binder M160"
    unless d.isConstOf `Sphere.Tasks.M160 do throwError "wrong parameter M160"
    let .forallE _ d t .default := t | throwError "expected explicit binder M161"
    unless d.isConstOf `Sphere.Tasks.M161 do throwError "wrong parameter M161"
    let .forallE _ d t .default := t | throwError "expected explicit binder M162"
    unless d.isConstOf `Sphere.Tasks.M162 do throwError "wrong parameter M162"
    let .forallE _ d t .default := t | throwError "expected explicit binder M163"
    unless d.isConstOf `Sphere.Tasks.M163 do throwError "wrong parameter M163"
    let .forallE _ d t .default := t | throwError "expected explicit binder M164"
    unless d.isConstOf `Sphere.Tasks.M164 do throwError "wrong parameter M164"
    let .forallE _ d t .default := t | throwError "expected explicit binder M165"
    unless d.isConstOf `Sphere.Tasks.M165 do throwError "wrong parameter M165"
    let .forallE _ d t .default := t | throwError "expected explicit binder M166"
    unless d.isConstOf `Sphere.Tasks.M166 do throwError "wrong parameter M166"
    let .forallE _ d t .default := t | throwError "expected explicit binder M167"
    unless d.isConstOf `Sphere.Tasks.M167 do throwError "wrong parameter M167"
    let .forallE _ d t .default := t | throwError "expected explicit binder M168"
    unless d.isConstOf `Sphere.Tasks.M168 do throwError "wrong parameter M168"
    unless t.isConstOf `Sphere.Tasks.M169 do throwError "wrong final target M169"
