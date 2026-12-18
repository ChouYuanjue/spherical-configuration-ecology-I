/-
Adapted for M623 by @inertia42 from the author's M622 (PR #852).
Source at 7a5cc2d39c88a6b812c0f5310a567fbaccf1192c, formal/SphereWork/M622/Conclusion.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/852
CC BY-NC 4.0, see LICENSE and NOTICE.md. Reuse the sign of κ in the intermediate value argument below.
-/
import SphereWork.M623.Estimates

/-! # The negative-slope zero of the tenth-order phase coefficient -/

namespace Sphere.Proofs.M623
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section


theorem kappa_negative (hs : M615) : pentKappa < 0 := by
  have h : pentAmp 1 < 0 := by linarith [hs.1]
  have h₅ : pentAmp 1 ^ 5 < 0 := by
    rw [show 5 = 4+1 by rfl,pow_succ]
    have h₂ := sq_pos_of_ne_zero h.ne
    exact mul_neg_of_pos_of_neg (by rw [show 4 = 2*2 by rfl,pow_mul]; exact sq_pos_of_pos h₂) h
  unfold pentKappa
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) h₅) (by positivity)

def Crossing (L c₀ c : ℝ) : Prop :=
  ∃ B : ℝ → ℝ, B c = 0 ∧ DifferentiableAt ℝ B c ∧ deriv B c < 0 ∧
    ∀ x ∈ Icc (c₀/2) (3*c₀/2), ∃ W P, reducedPent (tunedPent L x 0) W P ∧
      B x = phaseDer P 1

theorem phase_crossing (hs : M615) (ha : M622)
    {W₀ : Plane → V} {P₀ : Plane → ℝ} (hw : reducedPent invOne W₀ P₀) :
    let c₀ := -phaseDer P₀ 1 / pentKappa
    0 < c₀ ∧ ∃ T : ℝ, ∀ L : ℝ, T < L →
      ∃ c ∈ Ioo (3*c₀/4) (5*c₀/4), Crossing L c₀ c := by
  let c₀ := -phaseDer P₀ 1 / pentKappa
  have h₀ : 0 < c₀ := (ha W₀ P₀ hw).1
  have hk := kappa_negative hs
  have he : c₀*pentKappa = -phaseDer P₀ 1 := div_mul_cancel₀ _ hk.ne
  let ε := min (c₀*(-pentKappa)/8) (-pentKappa/2)
  have hk' : 0 < -pentKappa := neg_pos.mpr hk
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨T,hT⟩ := (ha W₀ P₀ hw).2 ε hε
  refine ⟨h₀,T,fun L hL => ?_⟩
  obtain ⟨B,hB⟩ := hT L hL
  let a := 3*c₀/4
  let b := 5*c₀/4
  have hab : a ≤ b := by unfold a b; linarith
  have hsub : Icc a b ⊆ Icc (c₀/2) (3*c₀/2) := Icc_subset_Icc
    (by unfold a; linarith) (by unfold b; linarith)
  have hcont : ContinuousOn B (Icc a b) :=
    fun x hx => (hB x (hsub hx)).1.continuousAt.continuousWithinAt
  have hsmall : ε ≤ c₀*(-pentKappa)/8 := min_le_left _ _
  have hleft : 0 < B a := by
    have hv := (abs_lt.mp (hB a (hsub ⟨le_rfl,hab⟩)).2.1).1
    unfold a at hv ⊢
    linarith only [hv,he,hsmall,hε]
  have hright : B b < 0 := by
    have hv := (abs_lt.mp (hB b (hsub ⟨hab,le_rfl⟩)).2.1).2
    unfold b at hv ⊢
    linarith only [hv,he,hsmall,hε]
  obtain ⟨c,hc,hz⟩ := intermediate_value_Ioo' hab hcont (show 0 ∈ Ioo (B b) (B a) from
    ⟨hright,hleft⟩)
  have hv := hB c (hsub (Ioo_subset_Icc_self hc))
  refine ⟨c,hc,B,hz,hv.1,?_,fun x hx => ?_⟩
  · have hsmall' : ε ≤ -pentKappa/2 := min_le_right _ _
    linarith only [(abs_lt.mp hv.2.2.1).2,hsmall',hk]
  · obtain ⟨W,P,hw,hB',_⟩ := (hB x hx).2.2.2
    exact ⟨W,P,hw,hB'⟩

theorem family_phase (hm : M610) {P₀ : Plane → ℝ} {h c₀ c : ℝ}
    (h₀ : 0 < c₀) (hh : h ≠ 0) (hb : Bounds hm P₀ c₀ h)
    (hc : c ∈ Ioo (3*c₀/4) (5*c₀/4)) (he : Crossing (h^2)⁻¹ c₀ c)
    {W : Plane → Plane → V} {P : Plane → Plane → ℝ}
    (hw : ∀ᶠ q in 𝓝 (0 : Plane), reducedPent (tunedPent (h^2)⁻¹ (c+q.2) q.1) (W q) (P q)) :
    phaseDer (P 0) 1 = 0 ∧ deriv (fun t => phaseDer (P (0,t)) 1) 0 < 0 := by
  obtain ⟨B,hz,hd,hneg,hB⟩ := he
  have ht : Tendsto (fun t : ℝ => ((0:ℝ),t)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hu : Tendsto (fun t : ℝ => c+t) (𝓝 0) (𝓝 c) := by
    simpa using (show Continuous (fun t : ℝ => c+t) by fun_prop).tendsto 0
  have hv : Icc (c₀/2) (3*c₀/2) ∈ 𝓝 c :=
    Icc_mem_nhds (by linarith [hc.1]) (by linarith [hc.2])
  have heq : (fun t => phaseDer (P (0,t)) 1) =ᶠ[𝓝 0] (fun t => B (c+t)) := by
    filter_upwards [ht.eventually hw,hu.eventually hv] with t hr hx
    obtain ⟨W',P',hr',hB'⟩ := hB (c+t) hx
    have hg := (hb.control (c+t) ⟨by linarith [hx.1],hx.2⟩).ready
    exact (coefficient_eq hm hh hg hr).symm.trans ((coefficient_eq hm hh hg hr').trans hB'.symm)
  have hder : HasDerivAt (fun t => B (c+t)) (deriv B c) 0 :=
    HasDerivAt.comp_const_add c 0 (by rw [add_zero]; exact hd.hasDerivAt)
  constructor
  · have h : phaseDer (P 0) 1 = B (c+0) := heq.self_of_nhds
    rwa [h,add_zero]
  · rw [heq.deriv_eq,hder.deriv]
    exact hneg

end
end Sphere.Proofs.M623
