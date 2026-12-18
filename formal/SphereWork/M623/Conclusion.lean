/-
Adapted for M623 by @inertia42 from the author's M622 (PR #852).
Source at 7a5cc2d39c88a6b812c0f5310a567fbaccf1192c, formal/SphereWork/M622/Conclusion.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/852
CC BY-NC 4.0, see LICENSE and NOTICE.md. The square root change of scale is reused for the determinant estimates.
-/
import SphereWork.M623.Crossing
import SphereWork.M623.Reduction

/-! # Jointly analytic critical reduction and strict positivity -/

namespace Sphere.Proofs.M623
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section


theorem critical (hm : M610) (hM : M621) (hs : M615) (ha : M622) (hq : M613) (he : M612) :
    Sphere.Tasks.M623 := by
  intro W₀ P₀ hw₀
  let c₀ := -phaseDer P₀ 1 / pentKappa
  obtain ⟨h₀,A,hA⟩ := phase_crossing hs ha hw₀
  change 0 < c₀ at h₀
  have ha₀ : 0 < c₀/2 := by positivity
  obtain ⟨B,hB⟩ := analytic_families hm he hM (b := 3*c₀/2) ha₀
  obtain ⟨T,_,hT,_,hT'⟩ := hM
  have ht : Tendsto (fun L : ℝ => (Real.sqrt L)⁻¹) atTop (𝓝 0) :=
    Real.tendsto_sqrt_atTop.inv_tendsto_atTop
  obtain ⟨R,hR⟩ := eventually_atTop.mp (ht.eventually (bounds_near hm hs hq hw₀ h₀))
  refine ⟨max (max A B) (max T R),fun L hL => ?_⟩
  simp only [max_lt_iff] at hL
  have hpos := hT.trans hL.2.1
  let h := (Real.sqrt L)⁻¹
  have hh : h ≠ 0 := by unfold h; positivity
  have hl : (h^2)⁻¹ = L := by unfold h; rw [inv_pow,inv_inv,Real.sq_sqrt hpos.le]
  have hb : Bounds hm P₀ c₀ h := hR L hL.2.2.le
  obtain ⟨c,hc,hcross⟩ := hA L hL.1.1
  change c ∈ Ioo (3*c₀/4) (5*c₀/4) at hc
  have hc₀ : c ∈ Ioo (c₀/2) (3*c₀/2) := ⟨by linarith [hc.1],by linarith [hc.2]⟩
  have hcp := ha₀.trans hc₀.1
  obtain ⟨W,P,hw,hp,hred,hr⟩ := hB L hL.1.2 c (Ioo_subset_Icc_self hc₀)
  rw [((hT' L hL.2.1).2 c hcp).2.2 0,zero_mul,mul_zero] at hr
  have hbase : reducedPent (tunedPent L c 0) (W 0) (P 0) := by
    simpa using hred.self_of_nhds
  have hph := family_phase hm h₀ hh hb hc (by rw [hl]; exact hcross)
    (W := W) (P := P) (by rw [hl]; exact hred)
  have hdet := determinant hm hw₀ h₀ hh hb hc (W := W 0) (P := P 0)
    (by rw [hl]; exact hbase) hs
  rw [hl] at hdet
  exact ⟨c,hc₀,⟨W,P,hw,hp,hred,hr,hph.1,hph.2,hdet.1,hdet.2.1⟩,
    W 0,P 0,hbase,hdet.2.2⟩

end
end Sphere.Proofs.M623
