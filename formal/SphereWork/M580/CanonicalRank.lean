import SphereWork.M580.SignCoverage
import SphereWork.M580.Relabel

namespace Sphere.Proofs.M580Work

open Sphere Sphere.Tasks Module
open scoped BigOperators RealInnerProductSpace

noncomputable section

theorem norm_physical {u : Profile} (hn : u 0^2+u 1^2+u 2^2 = 1) (h : SignGroup) :
    ‖physicalPoint u h‖ = 1 := by
  have e : ⟪physicalPoint u h,physicalPoint u h⟫ = ∑ i : Fin 3, u i^2 := by
    rw [innerCoords]
    apply Finset.sum_congr rfl
    intro i _
    rw [physicalPoint_apply]
    calc
      _ = coordSign h i^2 * u i^2 := by ring
      _ = _ := by rw [coordSign_sq,one_mul]
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
  rw [← real_inner_self_eq_norm_sq,one_pow,e,Fin.sum_univ_three,hn]

theorem canonical_unit {u v : Profile} (hU : u 0^2+u 1^2+u 2^2 = 1)
    (hV : v 0^2+v 1^2+v 2^2 = 1) : UnitPoints (canonicalPoints u v) := by
  intro i
  rcases index_dichotomy i with ⟨h,rfl⟩|⟨h,rfl⟩
  · simpa only [canonical_top] using norm_physical hU h
  · simpa only [canonical_bot,norm_neg] using norm_physical hV h

theorem canonical_sep {q a b p r : ℝ} (hd : ZData q a b p r) :
    |⟪canonicalPoints (baseU a p) (baseV b r) (topIndex 0),
      canonicalPoints (baseU a p) (baseV b r) (topIndex 1)⟫| < 1 := by
  have e :
      ⟪canonicalPoints (baseU a p) (baseV b r) (topIndex 0),
        canonicalPoints (baseU a p) (baseV b r) (topIndex 1)⟫ = -(a^2) := by
    rw [canonical_top,canonical_top,physicalInner,Fin.sum_univ_three]
    norm_num [baseU,shift,coordSign,chi] <;> ring
  rw [e,abs_neg,abs_of_nonneg (sq_nonneg _)]
  linarith only [hd.aupper]

theorem canonical_rank_eq_nine {q a b p r : ℝ} (hlo : (8:ℝ)/25 < q)
    (hd : ZData q a b p r) :
    centeredContactRank (canonicalPoints (baseU a p) (baseV b r)) q = 9 := by
  let X := canonicalPoints (baseU a p) (baseV b r)
  have hf := baseFacts hd
  have hX : UnitPoints X := canonical_unit hf.unorm hf.vnorm
  have he : topIndex 0 ≠ topIndex 1 := fun h => (by decide : (0 : SignGroup) ≠ 1) (topIndex_inj h)
  have hc : finrank ℝ (constraintMap X).ker = 13 :=
    constraint_dim X (constraint_surjective X hX _ _ he (canonical_sep hd))
  have hk : finrank ℝ (activeMap X q).ker = 4 := canonical_ker_dim hlo hd
  have hr := (activeMap X q).finrank_range_add_finrank_ker
  rw [hk,hc] at hr
  rw [officialRank_eq_range]
  change finrank ℝ (activeMap X q).range = 9
  omega

end

end Sphere.Proofs.M580Work
