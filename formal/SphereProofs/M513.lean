import SphereTasks.Part5
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue

namespace Sphere.Proofs
open Sphere.Tasks Filter
open scoped BigOperators Topology

namespace M513Work

private lemma tendsto_sum_fin {m : ℕ} (f : Fin m → ℕ → ℝ) (g : Fin m → ℝ)
    (hf : ∀ ℓ, Tendsto (f ℓ) atTop (𝓝 (g ℓ))) :
    Tendsto (fun q => ∑ ℓ : Fin m, f ℓ q) atTop (𝓝 (∑ ℓ : Fin m, g ℓ)) := by
  have hgen : ∀ s : Finset (Fin m),
      Tendsto (fun q => ∑ ℓ ∈ s, f ℓ q) atTop (𝓝 (∑ ℓ ∈ s, g ℓ)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a).add ih
  exact hgen Finset.univ

private lemma momentPenalty_diff {d k n m : ℕ} (D : Vec d) (b : ℝ)
    (T : MultiCoord d k n → Vec m) (P : MultiCoord d k n → ℝ) (z : MultiCoord d k n)
    (hT : DifferentiableAt ℝ T z) (hP : DifferentiableAt ℝ P z) :
    DifferentiableAt ℝ (momentPenalty D b T P) z := by
  have hcoord : ∀ i : Fin d, DifferentiableAt ℝ (fun q : MultiCoord d k n => q.1 i) z := fun i =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (Vec d) (Vec k × Vec n))).differentiableAt
  have h1 : DifferentiableAt ℝ (fun q : MultiCoord d k n => (∑ i : Fin d, D i * q.1 i ^ 2) / 2) z := by
    have hsum : DifferentiableAt ℝ (fun q : MultiCoord d k n => ∑ i : Fin d, D i * q.1 i ^ 2) z := by
      refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.const_mul ?_ (D i)
      convert DifferentiableAt.mul (hcoord i) (hcoord i) using 1
      ext q; simp [sq]
    simpa only [div_eq_mul_inv] using DifferentiableAt.mul_const hsum (2⁻¹ : ℝ)
  have h2 : DifferentiableAt ℝ (fun q : MultiCoord d k n => b * (∑ ℓ : Fin m, (T q ℓ) ^ 2) / 2) z := by
    have hsum : DifferentiableAt ℝ (fun q : MultiCoord d k n => ∑ ℓ : Fin m, (T q ℓ) ^ 2) z := by
      refine DifferentiableAt.fun_sum fun ℓ _ => ?_
      have hTℓ : DifferentiableAt ℝ (fun q : MultiCoord d k n => T q ℓ) z :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) ℓ).differentiableAt.comp z hT
      convert DifferentiableAt.mul hTℓ hTℓ using 1
      ext q; simp [sq]
    simpa only [div_eq_mul_inv] using
      DifferentiableAt.mul_const (DifferentiableAt.const_mul hsum b) (2⁻¹ : ℝ)
  exact DifferentiableAt.add (DifferentiableAt.add h1 h2) hP

private lemma stat_eval {d k n m : ℕ} (D : Vec d) (b : ℝ)
    (T : MultiCoord d k n → Vec m) (P : MultiCoord d k n → ℝ) (z : MultiCoord d k n)
    (hT : DifferentiableAt ℝ T z) (hP : DifferentiableAt ℝ P z)
    (hstat : fderiv ℝ (momentPenalty D b T P) z = 0) (v : MultiCoord d k n) :
    (∑ i : Fin d, D i * z.1 i * v.1 i) +
      b * (∑ ℓ : Fin m, T z ℓ * fderiv ℝ T z v ℓ) + fderiv ℝ P z v = 0 := by
  let γ : ℝ → MultiCoord d k n := fun t => z + t • v
  have hγ : HasDerivAt γ v 0 := by
    have hs : HasDerivAt (fun t : ℝ => t • v) ((1 : ℝ) • v) 0 :=
      (hasDerivAt_id' (0 : ℝ)).smul_const v
    rw [one_smul] at hs
    exact hs.const_add z
  have hγ0 : γ 0 = z := by simp [γ]
  have hF_diff : DifferentiableAt ℝ (momentPenalty D b T P) (γ 0) := by
    rw [hγ0]
    exact momentPenalty_diff D b T P z hT hP
  have hF_deriv : HasDerivAt (fun t => momentPenalty D b T P (γ t))
      (fderiv ℝ (momentPenalty D b T P) z v) 0 := by
    have hc := hF_diff.hasFDerivAt.comp_hasDerivAt 0 hγ
    rwa [hγ0] at hc
  have h1 : HasDerivAt (fun t => (∑ i : Fin d, D i * (γ t).1 i ^ 2) / 2)
      (∑ i : Fin d, D i * z.1 i * v.1 i) 0 := by
    have hsum : HasDerivAt (fun t => ∑ i : Fin d, D i * (γ t).1 i ^ 2)
        (∑ i : Fin d, D i * (z.1 i * v.1 i + v.1 i * z.1 i)) 0 := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      have hc : HasDerivAt (fun t : ℝ => (γ t).1 i) (v.1 i) 0 := by
        simpa [γ] using (((hasDerivAt_id' (0 : ℝ)).smul_const (v.1 i)).const_add (z.1 i))
      have hmul := (hc.mul hc).const_mul (D i)
      convert hmul using 1
      · funext t; simp [sq]
      · rw [hγ0]; ring
    have hdiv := hsum.div_const 2
    convert hdiv using 1
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have h2 : HasDerivAt (fun t => b * (∑ ℓ : Fin m, (T (γ t) ℓ) ^ 2) / 2)
      (b * ∑ ℓ : Fin m, T z ℓ * fderiv ℝ T z v ℓ) 0 := by
    have hsum : HasDerivAt (fun t => ∑ ℓ : Fin m, (T (γ t) ℓ) ^ 2)
        (∑ ℓ : Fin m, (T z ℓ * fderiv ℝ T z v ℓ + fderiv ℝ T z v ℓ * T z ℓ)) 0 := by
      refine HasDerivAt.fun_sum fun ℓ _ => ?_
      have hTℓ : HasFDerivAt (fun q : MultiCoord d k n => T q ℓ)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) ℓ).comp (fderiv ℝ T z))
          (γ 0) := by
        rw [hγ0]
        exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) ℓ).hasFDerivAt).comp z
          hT.hasFDerivAt
      have hdℓ : HasDerivAt (fun t => T (γ t) ℓ) (fderiv ℝ T z v ℓ) 0 :=
        hTℓ.comp_hasDerivAt 0 hγ
      convert hdℓ.mul hdℓ using 1
      · funext t; simp [sq]
      · rw [hγ0]; ring
    have hdiv := (hsum.const_mul b).div_const 2
    convert hdiv using 1
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    ring
  have h3 : HasDerivAt (fun t => P (γ t)) (fderiv ℝ P z v) 0 := by
    have hP' : HasFDerivAt P (fderiv ℝ P z) (γ 0) := by
      rw [hγ0]
      exact hP.hasFDerivAt
    exact hP'.comp_hasDerivAt 0 hγ
  have hsum_deriv : HasDerivAt (fun t => momentPenalty D b T P (γ t))
      ((∑ i : Fin d, D i * z.1 i * v.1 i) +
        b * (∑ ℓ : Fin m, T z ℓ * fderiv ℝ T z v ℓ) + fderiv ℝ P z v) 0 :=
    (h1.add h2).add h3
  have heq := hsum_deriv.unique hF_deriv
  rw [heq, hstat]
  simp

private lemma extract_unbounded {α : ℕ → ℝ} (h : ∀ N : ℕ, ∃ᶠ j in atTop, (N : ℝ) < α j) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => α (φ n)) atTop atTop := by
  classical
  let step : ℕ → ℕ → ℕ := fun N k =>
    Classical.choose (frequently_atTop.mp (h N) k)
  have hstep : ∀ N k, k ≤ step N k ∧ (N : ℝ) < α (step N k) := fun N k =>
    Classical.choose_spec (frequently_atTop.mp (h N) k)
  let φ : ℕ → ℕ := Nat.rec (step 0 0) (fun n prev => step (n + 1) (prev + 1))
  have hφ_strict : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    exact (hstep (n + 1) (φ n + 1)).1
  have hφ_bound : ∀ n : ℕ, (n : ℝ) < α (φ n) := by
    intro n
    cases n with
    | zero => exact (hstep 0 0).2
    | succ k => exact (hstep (k + 1) (φ k + 1)).2
  refine ⟨φ, hφ_strict, ?_⟩
  refine tendsto_atTop_mono (fun n => (hφ_bound n).le) tendsto_natCast_atTop_atTop

end M513Work
open M513Work

theorem verifiedM513 : M513 := by
  intro d k n m D b T P p hreg x hx hstat
  obtain ⟨hb_top, hD_reg, hT_cd, hT_zero, hT_inj, _, _, _, ⟨rP, hrP_pos, hP_cd⟩, hP_lim⟩ := hreg
  by_contra hcontra
  have hfreq (N : ℕ) : ∃ᶠ j in atTop, (N : ℝ) < b j * (‖(x j).1‖ + ‖(x j).2.1‖) := by
    by_contra hnot
    rw [Filter.not_frequently] at hnot
    exact hcontra ⟨(N : ℝ), hnot.mono fun j hj => not_lt.mp hj⟩
  obtain ⟨φ, hφ, hprod_top⟩ := extract_unbounded hfreq
  let s : ℕ → ℝ := fun j => ‖(x j).1‖ + ‖(x j).2.1‖
  have hprod_pos : ∀ᶠ q in atTop, 0 < b (φ q) * s (φ q) :=
    (tendsto_atTop.mp hprod_top) 1 |>.mono fun q hq => by
      have hq' : 1 ≤ b (φ q) * s (φ q) := hq
      linarith
  have hb_pos_φ : ∀ᶠ q in atTop, 0 < b (φ q) :=
    (tendsto_atTop.mp (hb_top.comp hφ.tendsto_atTop)) 1 |>.mono fun q hq => by
      have hq' : 1 ≤ b (φ q) := hq
      linarith
  have hs_pos : ∀ᶠ q in atTop, 0 < s (φ q) := by
    filter_upwards [hprod_pos, hb_pos_φ] with q hps hbq
    exact pos_of_mul_pos_right hps hbq.le
  let u : ℕ → Vec d := fun q => (s (φ q))⁻¹ • (x (φ q)).1
  let w : ℕ → Vec k := fun q => (s (φ q))⁻¹ • (x (φ q)).2.1
  let uw : ℕ → Vec d × Vec k := fun q => if 0 < s (φ q) then (u q, w q) else 0
  have huw_ball : ∀ q : ℕ, uw q ∈ Metric.closedBall (0 : Vec d × Vec k) 1 := by
    intro q
    dsimp only [uw]
    split_ifs with hsq
    · rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      have hu_le : ‖u q‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsq), inv_mul_le_iff₀ hsq, mul_one]
        exact le_add_of_le_of_nonneg le_rfl (norm_nonneg _)
      have hw_le : ‖w q‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsq), inv_mul_le_iff₀ hsq, mul_one]
        exact le_add_of_nonneg_of_le (norm_nonneg _) le_rfl
      exact max_le hu_le hw_le
    · rw [Metric.mem_closedBall, dist_self]
      exact zero_le_one
  obtain ⟨⟨u₀, w₀⟩, _, ψ, hψ, huw_lim⟩ :=
    (isCompact_closedBall (0 : Vec d × Vec k) 1).tendsto_subseq huw_ball
  let σ : ℕ → ℕ := φ ∘ ψ
  have hσ_top : Tendsto σ atTop atTop := (hφ.comp hψ).tendsto_atTop
  have hxσ : Tendsto (fun q => x (σ q)) atTop (𝓝 0) := hx.comp hσ_top
  have hs_pos_ψ : ∀ᶠ q in atTop, 0 < s (σ q) := hψ.tendsto_atTop.eventually hs_pos
  have hb_pos_σ : ∀ᶠ q in atTop, 0 < b (σ q) := hψ.tendsto_atTop.eventually hb_pos_φ
  have hu_lim : Tendsto (fun q => u (ψ q)) atTop (𝓝 u₀) := by
    have hfst : Tendsto (fun q => (uw (ψ q)).1) atTop (𝓝 u₀) :=
      (continuous_fst.tendsto (u₀, w₀)).comp huw_lim
    refine hfst.congr' ?_
    filter_upwards [hs_pos_ψ] with q hq
    change (if 0 < s (φ (ψ q)) then (u (ψ q), w (ψ q)) else 0).1 = u (ψ q)
    split_ifs
    · rfl
    · exact absurd hq ‹_›
  have hw_lim : Tendsto (fun q => w (ψ q)) atTop (𝓝 w₀) := by
    have hsnd : Tendsto (fun q => (uw (ψ q)).2) atTop (𝓝 w₀) :=
      (continuous_snd.tendsto (u₀, w₀)).comp huw_lim
    refine hsnd.congr' ?_
    filter_upwards [hs_pos_ψ] with q hq
    change (if 0 < s (φ (ψ q)) then (u (ψ q), w (ψ q)) else 0).2 = w (ψ q)
    split_ifs
    · rfl
    · exact absurd hq ‹_›
  have hnorm_sum : ‖u₀‖ + ‖w₀‖ = 1 := by
    have hlim_sum : Tendsto (fun q => ‖u (ψ q)‖ + ‖w (ψ q)‖) atTop (𝓝 (‖u₀‖ + ‖w₀‖)) :=
      hu_lim.norm.add hw_lim.norm
    have hev_one : ∀ᶠ q in atTop, ‖u (ψ q)‖ + ‖w (ψ q)‖ = 1 := by
      filter_upwards [hs_pos_ψ] with q hq
      change ‖(s (σ q))⁻¹ • (x (σ q)).1‖ + ‖(s (σ q))⁻¹ • (x (σ q)).2.1‖ = 1
      rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hq), ← mul_add]
      exact inv_mul_cancel₀ hq.ne'
    exact tendsto_nhds_unique hlim_sum (tendsto_const_nhds.congr' (hev_one.mono fun _ h => h.symm))
  -- Regularity of T around 0
  obtain ⟨uT, huT, hcdT⟩ := hT_cd.contDiffOn (m := 2) le_rfl (by decide)
  obtain ⟨rT, hrT_pos, hrT_sub⟩ := Metric.mem_nhds_iff.mp huT
  have hcdT_ball : ContDiffOn ℝ 2 T (Metric.ball 0 rT) := hcdT.mono hrT_sub
  have hT_diff : ∀ z ∈ Metric.ball (0 : MultiCoord d k n) rT, DifferentiableAt ℝ T z := fun z hz =>
    (hcdT_ball.differentiableOn (by decide) z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  have hfT_cd : ContDiffOn ℝ 1 (fderiv ℝ T) (Metric.ball 0 rT) :=
    (hcdT_ball.fderivWithin Metric.isOpen_ball.uniqueDiffOn (by norm_num)).congr
      fun z hz => (fderivWithin_of_isOpen Metric.isOpen_ball hz).symm
  have hfT_cont0 : ContinuousAt (fderiv ℝ T) 0 :=
    hfT_cd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrT_pos))
  -- Scaled T limit
  have hT_scaled_lim : Tendsto (fun q => (s (σ q))⁻¹ • T (x (σ q))) atTop
      (𝓝 (fderiv ℝ T 0 (u₀, w₀, 0))) := by
    have hyσ : Tendsto (fun q => ((0 : Vec d), (0 : Vec k), (x (σ q)).2.2)) atTop (𝓝 0) := by
      have h22 := (continuous_snd.comp continuous_snd).tendsto (0 : MultiCoord d k n) |>.comp hxσ
      exact (continuous_const.prodMk (continuous_const.prodMk continuous_id)).tendsto 0 |>.comp h22
    have hT0_ev : ∀ᶠ q in atTop, T (0, 0, (x (σ q)).2.2) = 0 := by
      have h22 := (continuous_snd.comp continuous_snd).tendsto (0 : MultiCoord d k n) |>.comp hxσ
      exact h22.eventually hT_zero
    have hdiff_ev : ∀ᶠ q in atTop,
        (s (σ q))⁻¹ • T (x (σ q)) - fderiv ℝ T 0 (u (ψ q), w (ψ q), 0) =
          (s (σ q))⁻¹ • (T (x (σ q)) - T (0, 0, (x (σ q)).2.2) -
            fderiv ℝ T 0 (x (σ q) - (0, 0, (x (σ q)).2.2))) := by
      filter_upwards [hs_pos_ψ, hT0_ev] with q hq hT0
      have hsub : x (σ q) - (0, 0, (x (σ q)).2.2) =
          s (σ q) • ((u (ψ q), w (ψ q), 0) : MultiCoord d k n) := by
        apply Prod.ext
        · change (x (σ q)).1 - 0 = s (σ q) • ((s (σ q))⁻¹ • (x (σ q)).1)
          rw [sub_zero, smul_smul, mul_inv_cancel₀ hq.ne', one_smul]
        · apply Prod.ext
          · change (x (σ q)).2.1 - 0 = s (σ q) • ((s (σ q))⁻¹ • (x (σ q)).2.1)
            rw [sub_zero, smul_smul, mul_inv_cancel₀ hq.ne', one_smul]
          · simp
      rw [hT0, sub_zero, hsub, map_smul, smul_sub, smul_smul, inv_mul_cancel₀ hq.ne', one_smul]
    have h_o1 : Tendsto (fun q => (s (σ q))⁻¹ • (T (x (σ q)) - T (0, 0, (x (σ q)).2.2) -
        fderiv ℝ T 0 (x (σ q) - (0, 0, (x (σ q)).2.2)))) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hε_ball : ∀ᶠ z in 𝓝 (0 : MultiCoord d k n),
          ‖fderiv ℝ T z - fderiv ℝ T 0‖ < ε / 2 :=
        (hfT_cont0.sub continuousAt_const).norm.eventually
          (gt_mem_nhds (show ‖fderiv ℝ T 0 - fderiv ℝ T 0‖ < ε / 2 by simp; linarith))
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hε_ball
      let ρ := min rT δ
      have hρ_pos : 0 < ρ := lt_min hrT_pos hδ_pos
      have hx_in : ∀ᶠ q in atTop, x (σ q) ∈ Metric.ball (0 : MultiCoord d k n) ρ :=
        hxσ.eventually (Metric.ball_mem_nhds 0 hρ_pos)
      have hy_in : ∀ᶠ q in atTop, ((0 : Vec d), (0 : Vec k), (x (σ q)).2.2) ∈
          Metric.ball (0 : MultiCoord d k n) ρ :=
        hyσ.eventually (Metric.ball_mem_nhds 0 hρ_pos)
      filter_upwards [hs_pos_ψ, hx_in, hy_in] with q hq hxρ hyρ
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le'
        (f := T) (φ := fderiv ℝ T 0) (C := ε / 2)
        (fun z hz => hT_diff z (Metric.ball_subset_ball (min_le_left _ _) hz))
        (fun z hz => (hδ_ball (Metric.ball_subset_ball (min_le_right _ _) hz)).le)
        (convex_ball (0 : MultiCoord d k n) ρ) hyρ hxρ
      have hnorm_diff : ‖x (σ q) - (0, 0, (x (σ q)).2.2)‖ ≤ s (σ q) := by
        have hfst : ‖(x (σ q) - (0, 0, (x (σ q)).2.2)).1‖ = ‖(x (σ q)).1‖ := by simp
        have hsnd : ‖(x (σ q) - (0, 0, (x (σ q)).2.2)).2‖ = ‖(x (σ q)).2.1‖ := by
          rw [Prod.norm_def]
          simp
        rw [Prod.norm_def, hfst, hsnd]
        exact max_le (le_add_of_le_of_nonneg le_rfl (norm_nonneg _))
          (le_add_of_nonneg_of_le (norm_nonneg _) le_rfl)
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hq)]
      calc (s (σ q))⁻¹ * ‖T (x (σ q)) - T (0, 0, (x (σ q)).2.2) -
              fderiv ℝ T 0 (x (σ q) - (0, 0, (x (σ q)).2.2))‖
          ≤ (s (σ q))⁻¹ * (ε / 2 * ‖x (σ q) - (0, 0, (x (σ q)).2.2)‖) :=
            mul_le_mul_of_nonneg_left hmvt (inv_pos.mpr hq).le
        _ ≤ (s (σ q))⁻¹ * (ε / 2 * s (σ q)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_diff (by linarith))
              (inv_pos.mpr hq).le
        _ = ε / 2 := by field_simp [hq.ne']
        _ < ε := by linarith
    have hlin_lim : Tendsto (fun q => fderiv ℝ T 0 (u (ψ q), w (ψ q), 0)) atTop
        (𝓝 (fderiv ℝ T 0 (u₀, w₀, 0))) := by
      have hzero_vec : Tendsto (fun _ : ℕ => (0 : Vec n)) atTop (𝓝 0) := tendsto_const_nhds
      have huw0 : Tendsto (fun q => ((u (ψ q), w (ψ q), (0 : Vec n)) : MultiCoord d k n)) atTop
          (𝓝 (u₀, w₀, 0)) := by
        rw [nhds_prod_eq, nhds_prod_eq]
        exact hu_lim.prodMk (hw_lim.prodMk hzero_vec)
      exact (fderiv ℝ T 0).continuous.tendsto (u₀, w₀, 0) |>.comp huw0
    have hsum_lim : Tendsto (fun q => ((s (σ q))⁻¹ • T (x (σ q)) -
        fderiv ℝ T 0 (u (ψ q), w (ψ q), 0)) + fderiv ℝ T 0 (u (ψ q), w (ψ q), 0)) atTop
        (𝓝 (0 + fderiv ℝ T 0 (u₀, w₀, 0))) :=
      (h_o1.congr' (hdiff_ev.mono fun _ h => h.symm)).add hlin_lim
    simpa only [sub_add_cancel, zero_add] using hsum_lim
  -- Regularity and limits along σ
  have hT_diff_ev : ∀ᶠ q in atTop, DifferentiableAt ℝ T (x (σ q)) :=
    (hxσ.eventually (Metric.ball_mem_nhds 0 hrT_pos)).mono fun q hq => hT_diff _ hq
  have hP_diff_ev : ∀ᶠ q in atTop, DifferentiableAt ℝ (P (σ q)) (x (σ q)) :=
    (hxσ.eventually (Metric.ball_mem_nhds 0 hrP_pos)).mono fun q hq =>
      ((hP_cd (σ q)).differentiableOn (by decide) _ hq).differentiableAt
        (Metric.isOpen_ball.mem_nhds hq)
  have hfT_eval (v : MultiCoord d k n) :
      Tendsto (fun q => fderiv ℝ T (x (σ q)) v) atTop (𝓝 (fderiv ℝ T 0 v)) :=
    ((continuous_id.clm_apply (continuous_const (y := v))).tendsto _).comp
      (hfT_cont0.tendsto.comp hxσ)
  have hfP_eval (v : MultiCoord d k n) :
      Tendsto (fun q => fderiv ℝ (P (σ q)) (x (σ q)) v) atTop (𝓝 (fderiv ℝ p 0 v)) :=
    ((continuous_id.clm_apply (continuous_const (y := v))).tendsto _).comp
      ((hP_lim x hx).1.comp hσ_top)
  have hprod_inv_lim : Tendsto (fun q => (b (σ q) * s (σ q))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (hprod_top.comp hψ.tendsto_atTop)
  -- Step 4: show u₀ = 0
  have hu₀_zero : u₀ = 0 := by
    ext i
    have hD_pos := (hD_reg i).1
    have hDb_lim : Tendsto (fun q => b (σ q) / D (σ q) i) atTop (𝓝 0) :=
      (hD_reg i).2.comp hσ_top
    let v : MultiCoord d k n := (Pi.single i (1 : ℝ), 0, 0)
    have hlhs_lim : Tendsto (fun q =>
        u (ψ q) i + (b (σ q) / D (σ q) i) *
          (∑ ℓ : Fin m, ((s (σ q))⁻¹ * T (x (σ q)) ℓ) * fderiv ℝ T (x (σ q)) v ℓ) +
        (b (σ q) / D (σ q) i) * (b (σ q) * s (σ q))⁻¹ * fderiv ℝ (P (σ q)) (x (σ q)) v)
        atTop (𝓝 (u₀ i)) := by
      have hu_i : Tendsto (fun q => u (ψ q) i) atTop (𝓝 (u₀ i)) :=
        (continuous_apply i).tendsto u₀ |>.comp hu_lim
      have hT_sum : Tendsto (fun q =>
          ∑ ℓ : Fin m, ((s (σ q))⁻¹ * T (x (σ q)) ℓ) * fderiv ℝ T (x (σ q)) v ℓ) atTop
          (𝓝 (∑ ℓ : Fin m, fderiv ℝ T 0 (u₀, w₀, 0) ℓ * fderiv ℝ T 0 v ℓ)) := by
        refine tendsto_sum_fin _ _ fun ℓ => ?_
        have hT1 : Tendsto (fun q => (s (σ q))⁻¹ * T (x (σ q)) ℓ) atTop
            (𝓝 (fderiv ℝ T 0 (u₀, w₀, 0) ℓ)) := by
          convert ((continuous_apply ℓ).tendsto _).comp hT_scaled_lim using 1
          · funext q; simp
        have hT2 : Tendsto (fun q => fderiv ℝ T (x (σ q)) v ℓ) atTop (𝓝 (fderiv ℝ T 0 v ℓ)) :=
          ((continuous_apply ℓ).tendsto _).comp (hfT_eval v)
        exact hT1.mul hT2
      have hmid := hDb_lim.mul hT_sum
      have htail := (hDb_lim.mul hprod_inv_lim).mul (hfP_eval v)
      simpa only [zero_mul, add_zero] using (hu_i.add hmid).add htail
    have h_ev0 : ∀ᶠ q in atTop,
        u (ψ q) i + (b (σ q) / D (σ q) i) *
          (∑ ℓ : Fin m, ((s (σ q))⁻¹ * T (x (σ q)) ℓ) * fderiv ℝ T (x (σ q)) v ℓ) +
        (b (σ q) / D (σ q) i) * (b (σ q) * s (σ q))⁻¹ * fderiv ℝ (P (σ q)) (x (σ q)) v = 0 := by
      filter_upwards [hs_pos_ψ, hb_pos_σ, hT_diff_ev, hP_diff_ev] with
        q hsq hbq hTd hPd
      have hst := stat_eval (D (σ q)) (b (σ q)) T (P (σ q)) (x (σ q)) hTd hPd (hstat (σ q)) v
      have hsum1 : (∑ i' : Fin d, D (σ q) i' * (x (σ q)).1 i' * v.1 i') =
          D (σ q) i * (x (σ q)).1 i := by
        rw [Finset.sum_eq_single i]
        · simp [v]
        · intro i' _ hi'; simp [v, hi']
        · simp
      rw [hsum1] at hst
      have hDi : 0 < D (σ q) i := hD_pos (σ q)
      have hdiv := congrArg (fun t : ℝ => t / (D (σ q) i * s (σ q))) hst
      rw [zero_div] at hdiv
      have hsum_eq : (∑ ℓ : Fin m, ((s (σ q))⁻¹ * T (x (σ q)) ℓ) * fderiv ℝ T (x (σ q)) v ℓ) =
          (s (σ q))⁻¹ * ∑ ℓ : Fin m, T (x (σ q)) ℓ * fderiv ℝ T (x (σ q)) v ℓ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ _ => by ring
      have huq : u (ψ q) i = (s (σ q))⁻¹ * (x (σ q)).1 i := rfl
      rw [huq, hsum_eq, ← hdiv]
      field_simp [hDi.ne', hbq.ne', hsq.ne']
    exact tendsto_nhds_unique hlhs_lim (tendsto_const_nhds.congr' (h_ev0.mono fun _ h => h.symm))
  -- Step 5: show w₀ = 0
  have hw₀_zero : w₀ = 0 := by
    let v : MultiCoord d k n := (0, w₀, 0)
    have hlhs_lim : Tendsto (fun q =>
        (∑ ℓ : Fin m, ((s (σ q))⁻¹ * T (x (σ q)) ℓ) * fderiv ℝ T (x (σ q)) v ℓ) +
        (b (σ q) * s (σ q))⁻¹ * fderiv ℝ (P (σ q)) (x (σ q)) v)
        atTop (𝓝 (∑ ℓ : Fin m, (fderiv ℝ T 0 (0, w₀, 0) ℓ) ^ 2)) := by
      have hT_sum : Tendsto (fun q =>
          ∑ ℓ : Fin m, ((s (σ q))⁻¹ * T (x (σ q)) ℓ) * fderiv ℝ T (x (σ q)) v ℓ) atTop
          (𝓝 (∑ ℓ : Fin m, (fderiv ℝ T 0 (0, w₀, 0) ℓ) ^ 2)) := by
        refine tendsto_sum_fin _ _ fun ℓ => ?_
        have hT1 : Tendsto (fun q => (s (σ q))⁻¹ * T (x (σ q)) ℓ) atTop
            (𝓝 (fderiv ℝ T 0 (0, w₀, 0) ℓ)) := by
          convert ((continuous_apply ℓ).tendsto _).comp hT_scaled_lim using 1
          · funext q; simp
          · rw [hu₀_zero]
        have hT2 : Tendsto (fun q => fderiv ℝ T (x (σ q)) v ℓ) atTop (𝓝 (fderiv ℝ T 0 v ℓ)) :=
          ((continuous_apply ℓ).tendsto _).comp (hfT_eval v)
        simpa only [sq] using hT1.mul hT2
      have htail := hprod_inv_lim.mul (hfP_eval v)
      simpa only [zero_mul, add_zero] using hT_sum.add htail
    have h_ev0 : ∀ᶠ q in atTop,
        (∑ ℓ : Fin m, ((s (σ q))⁻¹ * T (x (σ q)) ℓ) * fderiv ℝ T (x (σ q)) v ℓ) +
        (b (σ q) * s (σ q))⁻¹ * fderiv ℝ (P (σ q)) (x (σ q)) v = 0 := by
      filter_upwards [hs_pos_ψ, hb_pos_σ, hT_diff_ev, hP_diff_ev] with
        q hsq hbq hTd hPd
      have hst := stat_eval (D (σ q)) (b (σ q)) T (P (σ q)) (x (σ q)) hTd hPd (hstat (σ q)) v
      have hsum1 : (∑ i' : Fin d, D (σ q) i' * (x (σ q)).1 i' * v.1 i') = 0 := by
        simp [v]
      rw [hsum1, zero_add] at hst
      have hdiv := congrArg (fun t : ℝ => t / (b (σ q) * s (σ q))) hst
      rw [zero_div] at hdiv
      have hsum_eq : (∑ ℓ : Fin m, ((s (σ q))⁻¹ * T (x (σ q)) ℓ) * fderiv ℝ T (x (σ q)) v ℓ) =
          (s (σ q))⁻¹ * ∑ ℓ : Fin m, T (x (σ q)) ℓ * fderiv ℝ T (x (σ q)) v ℓ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ _ => by ring
      rw [hsum_eq, ← hdiv]
      field_simp [hbq.ne', hsq.ne']
    have hsum_sq_zero : ∑ ℓ : Fin m, (fderiv ℝ T 0 (0, w₀, 0) ℓ) ^ 2 = 0 :=
      tendsto_nhds_unique hlhs_lim (tendsto_const_nhds.congr' (h_ev0.mono fun _ h => h.symm))
    have hcomp_zero : fderiv ℝ T 0 (0, w₀, 0) = 0 := by
      ext ℓ
      have hℓ := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hsum_sq_zero
        ℓ (Finset.mem_univ ℓ)
      exact sq_eq_zero_iff.mp hℓ
    exact hT_inj w₀ hcomp_zero
  rw [hu₀_zero, hw₀_zero, norm_zero, zero_add] at hnorm_sum
  norm_num at hnorm_sum

end Sphere.Proofs
