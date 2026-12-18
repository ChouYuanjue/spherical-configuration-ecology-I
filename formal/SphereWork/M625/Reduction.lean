/-
Adapted for M625 by @inertia42 from the author's M623 (PR #855).
Source at 1a4d0feaaa517bb167f80cd6bcbb6aa2e7559cd7, formal/SphereWork/M623/Reduction.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/855
CC BY-NC 4.0, see LICENSE and NOTICE.md. Also using second_smul from Implicit.lean in the same source.
Retain the stable lower bound and the formula for the radial derivative.
-/
/-
Adapted for M623 by @inertia42 from the author's M622 (PR #852).
Source at 7a5cc2d39c88a6b812c0f5310a567fbaccf1192c, formal/SphereWork/M622/Reduction.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/852
CC BY-NC 4.0, see LICENSE and NOTICE.md. Use joint analytic dependence on both tuning parameters.
-/
/-
Adapted by @inertia42 from the same author's M624, PR #847, commit
f5edba43636fdfc01f2112b239112d0ee94006fa, formal/SphereWork/M624/.
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/847
CC BY-NC 4.0, see LICENSE and NOTICE.md in the repository root.
The coefficient limits from Limits.lean are used here for the stable quadratic form.
-/
import SphereWork.M625.Block
import SphereWork.M625.Kernel

/-! # Existence of reduced germs for the tuned potentials -/

namespace Sphere.Proofs.M625
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

theorem second_smul (f : ℝ → ℝ) (a : ℝ) (v : V) :
    secondVar f bipyramid (a • v) = a^2 * secondVar f bipyramid v := by
  simp only [secondVar,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [edgeD,Pi.smul_apply,real_inner_smul_left,real_inner_smul_right,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

private def hessianEdge (i j : I) (p : (ℝ × ℝ) × V) :=
  p.1.2 * edgeD bipyramid p.2 i j ^ 2 +
  p.1.1 * (2*⟪p.2 i,p.2 j⟫ - ⟪bipyramid i,bipyramid j⟫*(‖p.2 i‖^2 + ‖p.2 j‖^2))

set_option maxHeartbeats 500000 in
private theorem second_limit (hM : M621) {a b : ℝ} (ha : 0 < a)
    {L c : ℕ → ℝ} (hL : Tendsto L atTop atTop) (hc : ∀ n, c n ∈ Icc a b)
    {w : ℕ → V} {v : V} (hw : Tendsto w atTop (𝓝 v)) :
    Tendsto (fun n => secondVar (tunedPent (L n) (c n) 0) bipyramid (w n))
      atTop (𝓝 (secondVar invOne bipyramid v)) := by
  unfold secondVar
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j hj => ?_
  let u := ⟪bipyramid i,bipyramid j⟫
  have hu : u ≤ pentCos := edge_le (Finset.mem_filter.mp hj).2
  have ht : u < 1 := hu.trans_lt c1_lt
  let f := fun n => tunedPent (L n) (c n) 0
  have hd : Tendsto (fun n => deriv (f n) u) atTop (𝓝 (deriv invOne u)) := by
    simp only [f,tuned_first _ _ ht]
    simpa using (tendsto_const_nhds (x := deriv invOne u)).add
      (perturb_limit hM ha hL hc hu (by decide : 1 ≤ 3))
  have hg : Tendsto (fun n => iteratedDeriv 2 (f n) u) atTop (𝓝 (iteratedDeriv 2 invOne u)) := by
    simp only [f,tuned_second _ _ ht]
    simpa using (tendsto_const_nhds (x := iteratedDeriv 2 invOne u)).add
      (perturb_limit hM ha hL hc hu (by decide : 2 ≤ 3))
  have hh : Continuous (hessianEdge i j) := by unfold hessianEdge edgeD; fun_prop
  have hlim := (hh.tendsto _).comp ((hd.prodMk_nhds hg).prodMk_nhds hw)
  exact hlim

theorem stable_positive (hm : M610) (hM : M621) {a b : ℝ} (ha : 0 < a) :
    ∃ T : ℝ, ∀ L : ℝ, T < L → ∀ c ∈ Icc a b, ∀ v : S, ‖v‖ = 1 →
      0 < secondVar (tunedPent L c 0) bipyramid (v : V) := by
  by_contra! h
  choose L hl c hc w hw hbad using fun n : ℕ => h (n : ℝ)
  have hL : Tendsto L atTop atTop := by
    refine tendsto_atTop.2 fun t => ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop t)] with n hn
    exact hn.trans (hl n).le
  have hunit : ∀ n, w n ∈ Metric.sphere (0 : S) 1 := by
    intro n
    rw [Metric.mem_sphere,dist_zero_right,hw]
  obtain ⟨v,hv,φ,hφ,ht⟩ := (isCompact_sphere (0 : S) 1).tendsto_subseq hunit
  have hne : (v : V) ≠ 0 := by
    intro he
    have hv0 : v = 0 := Subtype.ext he
    simp [hv0] at hv
  have hpos := hm.2.2.1 v v.property hne
  have hlim := second_limit hM ha (hL.comp hφ.tendsto_atTop) (fun n => hc (φ n))
    ((toV_smooth.continuous.tendsto v).comp ht)
  exact hpos.not_ge (le_of_tendsto' hlim (fun n => hbad (φ n)))

def potential (L c : ℝ) (q : Plane) := tunedPent L (c+q.2) q.1

theorem potential_zero (L c : ℝ) : potential L c 0 = tunedPent L c 0 := by
  simp [potential]

theorem analytic_families (hm : M610) (hae : M612) (hM : M621)
    {a b : ℝ} (ha : 0 < a) :
    ∃ T : ℝ, ∀ L : ℝ, T < L → ∀ c ∈ Icc a b,
      (∀ w, inStableBlock w → w ≠ 0 → 0 < secondVar (potential L c 0) bipyramid w) ∧
      (∀ t ∈ InnerValues bipyramid, AnalyticAt ℝ
        (fun p : Plane × ℝ => potential L c p.1 p.2) (0,t)) ∧
      ∃ (W : Plane → Plane → V) (P : Plane → Plane → ℝ), ∀ᶠ q in 𝓝 (0:Plane),
        reducedPent (potential L c q) (W q) (P q) ∧
        radialDer (P q) 1 = 10*criticalD (potential L c q) := by
  obtain ⟨T,hT⟩ := stable_positive hm hM (b := b) ha
  refine ⟨T,fun L hL c hc => ?_⟩
  let F := fun q : Plane => tunedPent L (c+q.2) q.1
  have hf₀ : F 0 = tunedPent L c 0 := by simp [F]
  have hstable : ∀ w, inStableBlock w → w ≠ 0 → 0 < secondVar (F 0) bipyramid w := by
    rw [hf₀]
    intro w hw hne
    let v : S := ⟨w,hw⟩
    have hp := norm_pos_iff.mpr hne
    have hu : ‖‖w‖⁻¹ • v‖ = 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hp]
      exact inv_mul_cancel₀ hp.ne'
    have h := hT L hL c hc _ hu
    change 0 < secondVar (tunedPent L c 0) bipyramid (‖w‖⁻¹ • w) at h
    rw [second_smul] at h
    exact pos_of_mul_pos_right h (sq_nonneg _)
  have hf : ∀ t ∈ InnerValues bipyramid, AnalyticAt ℝ
      (fun p : Plane × ℝ => F p.1 p.2) (0,t) := by
    rintro _ ⟨i,j,hij,rfl⟩
    have hlt := (edge_le hij).trans_lt c1_lt
    unfold F tunedPent invOne steepPent balancePent
    simp only [div_eq_mul_inv,one_mul]
    have hs : AnalyticAt ℝ (fun x : Plane × ℝ => x.2) (0,⟪bipyramid i,bipyramid j⟫) :=
      (ContinuousLinearMap.snd ℝ Plane ℝ).analyticAt _
    have hq : AnalyticAt ℝ (fun x : Plane × ℝ => x.1) (0,⟪bipyramid i,bipyramid j⟫) :=
      (ContinuousLinearMap.fst ℝ Plane ℝ).analyticAt _
    have hη := ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp hq
    have hu := ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp hq
    have hb := (analyticAt_const (v := c)).add hu
    refine AnalyticAt.add (AnalyticAt.add ?_ ?_) ?_
    · exact (analyticAt_const.sub hs).inv (sub_ne_zero.mpr hlt.ne')
    · exact (((hb.neg.mul analyticAt_const).mul analyticAt_const).add hη).mul
        (analyticAt_rexp.comp (analyticAt_const.mul hs))
    · exact hb.mul
        ((analyticAt_rexp.comp (analyticAt_const.mul (hs.sub analyticAt_const))).mul
          analyticAt_const)
  obtain ⟨W,P,_,_,h⟩ := hae F hf hstable
  exact ⟨hstable,hf,W,P,h⟩

end
end Sphere.Proofs.M625
