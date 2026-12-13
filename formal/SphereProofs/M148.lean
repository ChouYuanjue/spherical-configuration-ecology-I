import SphereTasks.Part1B
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions

open scoped BigOperators
open Sphere Sphere.Tasks

set_option maxHeartbeats 1000000

namespace Sphere.Proofs

theorem verifiedM148 (hM133 : M133) : M148 := by
  classical
  intro n d G hdn hpos hdiag hrank
  let U := G.mulVecLin.ker
  let L : Vec n →ₗ[ℝ] ℝ := ∑ i : Fin n, LinearMap.proj i
  let V := (L.domRestrict U).ker
  have hU : d + Module.finrank ℝ U ≥ n := by
    have hh := G.mulVecLin.finrank_range_add_finrank_ker
    have hh : Module.finrank ℝ G.mulVecLin.range + Module.finrank ℝ U = n := by
      simpa [U, Module.finrank_pi] using hh
    change Module.finrank ℝ G.mulVecLin.range ≤ d at hrank
    omega
  have hV : n-d-1 ≤ Module.finrank ℝ V := by
    have hh := (L.domRestrict U).finrank_range_add_finrank_ker
    have hi := (L.domRestrict U).range.finrank_le
    have hi' : Module.finrank ℝ (L.domRestrict U).range ≤ 1 := by simpa using hi
    change Module.finrank ℝ (L.domRestrict U).range + Module.finrank ℝ V = Module.finrank ℝ U at hh
    omega
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank (R := ℝ) hV
  let T : V →ₗ[ℝ] Vec n := U.subtype.comp V.subtype
  have hT : Function.Injective T := by
    intro x y hxy
    apply V.subtype_injective
    apply U.subtype_injective
    exact hxy
  let f : Fin (n-d-1) → Vec n := T ∘ v
  have hf : LinearIndependent ℝ f := hv.map_injOn T hT.injOn
  let K := Submodule.span ℝ (Set.range f)
  refine ⟨K, ?_, ?_, hpos, hdiag, ?_⟩
  · simpa [K] using finrank_span_eq_card hf
  · intro x hx
    have hle : K ≤ L.ker := by
      apply Submodule.span_le.mpr
      rintro y ⟨i, rfl⟩
      have hh : (L.domRestrict U) (v i).val = 0 := (v i).property
      change L (f i) = 0
      exact hh
    have hh : L x = 0 := hle hx
    simpa [L, LinearMap.sum_apply] using hh
  · intro x hx
    have hle : K ≤ U := by
      apply Submodule.span_le.mpr
      rintro y ⟨i, rfl⟩
      exact (v i).val.property
    exact hle hx

end Sphere.Proofs
