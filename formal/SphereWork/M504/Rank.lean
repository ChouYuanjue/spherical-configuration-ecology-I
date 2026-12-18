import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel

noncomputable section
open Module
namespace Sphere.Proofs.M504Work

variable {𝕜 W N : Type} [Field 𝕜] [AddCommGroup W] [Module 𝕜 W] [FiniteDimensional 𝕜 W]
  [AddCommGroup N] [Module 𝕜 N] [FiniteDimensional 𝕜 N]

/-- Independent rows of the parameter derivative give a rank bound for the
branch derivative in H·D + K = 0. This uses equality of a map's rank and
its dual's rank; no choice of a Hessian basis is needed. -/
theorem branch_rank {r : ℕ} (D : W →ₗ[𝕜] N) (H : N →ₗ[𝕜] Module.Dual 𝕜 N)
    (K : W →ₗ[𝕜] Module.Dual 𝕜 N) (v : Fin r → N)
    (hEq : ∀ w, H (D w) + K w = 0)
    (hRows : LinearIndependent 𝕜 (fun i => K.flip (v i))) :
    ∃ w : Fin r → W, LinearIndependent 𝕜 (fun i => D (w i)) := by
  let a (i : Fin r) : K.dualMap.range :=
    ⟨K.dualMap (Module.Dual.eval 𝕜 N (v i)), ⟨_,rfl⟩⟩
  have ha : LinearIndependent 𝕜 a := by
    apply LinearIndependent.of_comp K.dualMap.range.subtype
    exact hRows
  have h₁ : r ≤ finrank 𝕜 K.range := by
    have h := ha.fintype_card_le_finrank
    simpa only [Fintype.card_fin,LinearMap.finrank_range_dualMap_eq_finrank_range] using h
  have hsub : K.range ≤ (H.comp D).range := by
    rintro _ ⟨w,rfl⟩
    have he : -H (D w) = K w := by
      calc
        _ = -H (D w) + (H (D w) + K w) := by rw [hEq,add_zero]
        _ = K w := by abel
    refine ⟨-w,?_⟩
    simpa only [LinearMap.comp_apply,map_neg] using he
  have h₂ : finrank 𝕜 K.range ≤ finrank 𝕜 D.range := by
    calc
      _ ≤ finrank 𝕜 (H.comp D).range := Submodule.finrank_mono hsub
      _ = finrank 𝕜 (D.range.map H) := by rw [LinearMap.range_comp]
      _ ≤ _ := Submodule.finrank_map_le _ _
  obtain ⟨b,hb⟩ := exists_linearIndependent_of_le_finrank (h₁.trans h₂)
  have hpre (i : Fin r) : ∃ w : W, D w = (b i : D.range).val := (b i : D.range).property
  choose w hw using hpre
  refine ⟨w,?_⟩
  have hLI := hb.map' D.range.subtype (LinearMap.ker_eq_bot.mpr D.range.subtype_injective)
  have he : (fun i => D (w i)) = fun i => (b i : D.range).val := funext hw
  rw [he]
  exact hLI

end Sphere.Proofs.M504Work
