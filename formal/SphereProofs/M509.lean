import SphereTasks.Part5

noncomputable section

open scoped BigOperators
open Filter Topology Metric

namespace Sphere.Proofs

open Sphere Sphere.Tasks

namespace M509Work

private lemma abs_le_exp_sub (u : ℝ) : |u| ≤ Real.exp u - u := by
  by_cases hu : 0 ≤ u
  · have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexpu : u ≤ Real.exp (u - 1) := by linarith [Real.add_one_le_exp (u - 1)]
    have hexp : Real.exp u = Real.exp 1 * Real.exp (u - 1) := by
      rw [← Real.exp_add]
      ring_nf
    have hmul : 2 * u ≤ Real.exp u := by
      rw [hexp]
      nlinarith [Real.exp_pos (1 : ℝ)]
    rw [abs_of_nonneg hu]
    linarith
  · rw [abs_of_neg (lt_of_not_ge hu)]
    linarith [Real.exp_pos u]

private lemma linear_vec_formula {d k : ℕ} (J : Vec d →ₗ[ℝ] Vec k) (y : Vec d) (i : Fin k) :
    J y i = ∑ a : Fin d, y a * J (Pi.single a 1) i := by
  have hy : y = ∑ a : Fin d, y a • Pi.single a (1 : ℝ) := by
    ext b
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hy]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [map_smul, Pi.smul_apply, smul_eq_mul]

private lemma continuous_sum_univ {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = f a + fun x => ∑ i ∈ s, f i x := by
      funext x
      exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_linear_vec {d k : ℕ} (J : Vec d →ₗ[ℝ] Vec k) (i : Fin k) :
    Continuous (fun y : Vec d => J y i) := by
  have hfun : (fun y : Vec d => J y i) = fun y => ∑ a : Fin d, y a * J (Pi.single a 1) i :=
    funext fun y => linear_vec_formula J y i
  rw [hfun]
  exact continuous_sum_univ _ _ fun a _ => (continuous_apply a).mul continuous_const

private lemma deriv_eq_zero_of_isLocalMin {ψ : ℝ → ℝ} {f' : ℝ}
    (hmin : IsLocalMin ψ 0) (hderiv : HasDerivAt ψ f' 0) : f' = 0 := by
  by_contra hne
  have hf'_pos : 0 < |f'| := abs_pos.mpr hne
  have hbound : ∀ᶠ t in 𝓝 (0 : ℝ), |ψ t - ψ 0 - t * f'| ≤ (|f'| / 2) * |t| := by
    simpa [sub_zero, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
      smul_eq_mul, Real.norm_eq_abs] using
      (hderiv.hasFDerivAt.isLittleO.bound (half_pos hf'_pos))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hbound.and hmin)
  let s : ℝ := if 0 < f' then -(δ / 2) else δ / 2
  have hs_abs : |s| = δ / 2 := by
    dsimp [s]
    split_ifs
    · rw [abs_neg]; exact abs_of_pos (half_pos hδ)
    · exact abs_of_pos (half_pos hδ)
  have hs_ball : s ∈ ball (0 : ℝ) δ := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, hs_abs]
    linarith
  have hs_mul : s * f' = -(δ / 2) * |f'| := by
    dsimp [s]
    split_ifs with h
    · rw [abs_of_pos h]
    · rw [abs_of_nonpos (le_of_not_gt h)]; ring
  obtain ⟨hb_s, hmin_s⟩ := hball s hs_ball
  rw [hs_abs, hs_mul] at hb_s
  have hle_zero : -(δ / 4) * |f'| < 0 := by
    have : 0 < (δ / 4) * |f'| := mul_pos (by linarith) hf'_pos
    linarith
  have hdiff : ψ s - ψ 0 ≤ -(δ / 4) * |f'| := by
    have h1 := (abs_le.mp hb_s).2
    linarith
  linarith [show (0 : ℝ) ≤ ψ s - ψ 0 from sub_nonneg.mpr hmin_s]

end M509Work
open M509Work

theorem verifiedM509 : M509 := by
  intro d k J c β hc hβ hSJ
  by_cases hsurj : Function.Surjective J
  · obtain ⟨y, hy⟩ := hsurj (fun i => Real.log (β i / c))
    have hpt : ∀ i, c * Real.exp (J y i) = β i := fun i => by
      have hi : J y i = Real.log (β i / c) := congrArg (fun f => f i) hy
      rw [hi, Real.exp_log (div_pos (hβ i) hc), mul_div_cancel₀ _ hc.ne']
    exact ⟨y, fun v => Finset.sum_congr rfl fun i _ => by rw [hpt i], fun _ => hpt⟩
  · have hinj : Function.Injective J := hSJ.resolve_left hsurj
    by_cases hk : k = 0
    · subst hk
      exact ⟨0, fun v => by simp, fun hs => False.elim (hsurj hs)⟩
    have : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
    by_cases hd : d = 0
    · subst hd
      refine ⟨0, fun v => ?_, fun hs => False.elim (hsurj hs)⟩
      have hJ0 : ∀ w : Vec 0, J w = 0 := fun w => by rw [Subsingleton.elim w 0, map_zero]
      simp [hJ0]
    have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
    let Φ : Vec d → ℝ := fun y => ∑ i : Fin k, (c * Real.exp (J y i) - β i * J y i)
    have hΦ_cont : Continuous Φ :=
      continuous_sum_univ _ _ fun i _ =>
        (continuous_const.mul (Real.continuous_exp.comp (continuous_linear_vec J i))).sub
          (continuous_const.mul (continuous_linear_vec J i))
    let N : Vec d → ℝ := fun z => ∑ i : Fin k, |J z i|
    have hN_cont : Continuous N :=
      continuous_sum_univ _ _ fun i _ => (continuous_linear_vec J i).abs
    let z0 : Vec d := fun _ => 1
    have hz0S : z0 ∈ sphere (0 : Vec d) 1 := by
      rw [mem_sphere_zero_iff_norm]
      refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => by norm_num) ?_
      have h := norm_le_pi_norm z0 (Classical.arbitrary (Fin d))
      simpa only [z0, norm_one] using h
    obtain ⟨zmin, hzminS, hzmin⟩ :=
      (isCompact_sphere (0 : Vec d) 1).exists_isMinOn ⟨z0, hz0S⟩ hN_cont.continuousOn
    let m : ℝ := N zmin
    have hm_pos : 0 < m := by
      have hz_norm : ‖zmin‖ = 1 := (mem_sphere_zero_iff_norm).mp hzminS
      have hz_ne : zmin ≠ 0 := fun h0 => by simp [h0] at hz_norm
      have hJz_ne : J zmin ≠ 0 := by
        simpa [map_zero] using hinj.ne hz_ne
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hJz_ne
      have hle : |J zmin i| ≤ N zmin :=
        Finset.single_le_sum (f := fun j => |J zmin j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      exact lt_of_lt_of_le (abs_pos.mpr hi) hle
    have hN_low : ∀ y : Vec d, m * ‖y‖ ≤ N y := by
      intro y
      by_cases hy0 : y = 0
      · subst hy0
        simp [N]
      · have hry : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        let z : Vec d := (‖y‖⁻¹) • y
        have hzS : z ∈ sphere (0 : Vec d) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hry),
            inv_mul_cancel₀ hry.ne']
        have hm_le : m ≤ N z := hzmin hzS
        have hNz : N z = ‖y‖⁻¹ * N y := by
          calc N z = ∑ i : Fin k, |J ((‖y‖⁻¹) • y) i| := rfl
            _ = ∑ i : Fin k, |‖y‖⁻¹ * J y i| := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [map_smul, Pi.smul_apply, smul_eq_mul]
            _ = ∑ i : Fin k, ‖y‖⁻¹ * |J y i| := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [abs_mul, abs_of_pos (inv_pos.mpr hry)]
            _ = ‖y‖⁻¹ * N y := by rw [← Finset.mul_sum]
        have hmul := mul_le_mul_of_nonneg_left hm_le hry.le
        rw [hNz, mul_inv_cancel_left₀ hry.ne'] at hmul
        simpa [mul_comm] using hmul
    obtain ⟨i0, _, hi0⟩ := Finset.univ.exists_min_image β Finset.univ_nonempty
    let b : ℝ := β i0
    have hb_pos : 0 < b := hβ i0
    let t0 : Fin k → ℝ := fun i => Real.log (β i / c)
    let C : ℝ := ∑ i : Fin k, (β i * |t0 i| + β i * t0 i)
    have hΦ_low : ∀ y : Vec d, b * m * ‖y‖ - C ≤ Φ y := by
      intro y
      have hpt : ∀ i : Fin k,
          β i * |J y i| - (β i * |t0 i| + β i * t0 i) ≤
            c * Real.exp (J y i) - β i * J y i := by
        intro i
        have hexp_t0 : c * Real.exp (t0 i) = β i := by
          rw [Real.exp_log (div_pos (hβ i) hc), mul_div_cancel₀ _ hc.ne']
        have hid : c * Real.exp (J y i) - β i * J y i =
            β i * (Real.exp (J y i - t0 i) - (J y i - t0 i)) - β i * t0 i := by
          have hexp : Real.exp (J y i) = Real.exp (t0 i) * Real.exp (J y i - t0 i) := by
            rw [← Real.exp_add]
            ring_nf
          rw [hexp, ← mul_assoc, hexp_t0]
          ring
        have h1 : |J y i| - |t0 i| ≤ |J y i - t0 i| := sub_le_iff_le_add.mpr (abs_le.mpr
          ⟨by linarith [abs_nonneg (t0 i), le_abs_self (J y i), neg_abs_le (J y i),
             le_abs_self (J y i - t0 i), neg_abs_le (J y i - t0 i), le_abs_self (t0 i),
             neg_abs_le (t0 i)],
           by linarith [abs_nonneg (t0 i), le_abs_self (J y i), neg_abs_le (J y i),
             le_abs_self (J y i - t0 i), neg_abs_le (J y i - t0 i), le_abs_self (t0 i),
             neg_abs_le (t0 i)]⟩)
        have h2 := h1.trans (abs_le_exp_sub (J y i - t0 i))
        have h3 := mul_le_mul_of_nonneg_left h2 (hβ i).le
        rw [hid]
        linarith
      have hsum1 : ∑ i : Fin k, (β i * |J y i| - (β i * |t0 i| + β i * t0 i)) ≤ Φ y :=
        Finset.sum_le_sum fun i _ => hpt i
      have hsum2 : b * N y ≤ ∑ i : Fin k, β i * |J y i| := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (hi0 i (Finset.mem_univ i)) (abs_nonneg _)
      have hbm : b * m * ‖y‖ ≤ b * N y := by
        simpa [mul_assoc] using mul_le_mul_of_nonneg_left (hN_low y) hb_pos.le
      rw [Finset.sum_sub_distrib] at hsum1
      linarith
    have hbm_pos : 0 < b * m := mul_pos hb_pos hm_pos
    have hC0 : 0 ≤ Φ 0 + C := by
      have h := hΦ_low 0
      simp only [norm_zero, mul_zero, zero_sub] at h
      linarith
    let R : ℝ := (Φ 0 + C + 1) / (b * m)
    have hR_pos : 0 < R := div_pos (by linarith) hbm_pos
    have hΦ_outer : ∀ w : Vec d, R ≤ ‖w‖ → Φ 0 < Φ w := by
      intro w hw
      have h1 : Φ 0 + C + 1 = b * m * R := by
        dsimp [R]
        rw [mul_div_cancel₀ _ hbm_pos.ne']
      have h2 : b * m * R ≤ b * m * ‖w‖ := mul_le_mul_of_nonneg_left hw hbm_pos.le
      linarith [hΦ_low w]
    obtain ⟨y, hy_mem, hy_min⟩ :=
      (isCompact_closedBall (0 : Vec d) R).exists_isMinOn
        ⟨0, mem_closedBall_self hR_pos.le⟩ hΦ_cont.continuousOn
    have hy0 : Φ y ≤ Φ 0 := hy_min (mem_closedBall_self hR_pos.le)
    have hy_norm : ‖y‖ < R := by
      by_contra hge
      exact (hΦ_outer y (le_of_not_gt hge)).not_ge hy0
    have hy_ball : y ∈ ball (0 : Vec d) R := by rwa [mem_ball_zero_iff]
    refine ⟨y, fun v => ?_, fun hs => False.elim (hsurj hs)⟩
    let ψ : ℝ → ℝ := fun t => Φ (y + t • v)
    have hψ_loc : IsLocalMin ψ 0 := by
      have hcont_line : Continuous (fun t : ℝ => y + t • v) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hev : ∀ᶠ t in 𝓝 (0 : ℝ), y + t • v ∈ ball (0 : Vec d) R :=
        hcont_line.continuousAt.preimage_mem_nhds (by simpa using isOpen_ball.mem_nhds hy_ball)
      refine hev.mono fun t ht => ?_
      have h0 : ψ 0 = Φ y := by simp [ψ]
      rw [h0]
      exact hy_min (ball_subset_closedBall ht)
    have hderiv_i : ∀ i : Fin k,
        HasDerivAt (fun t : ℝ => c * Real.exp (J (y + t • v) i) - β i * J (y + t • v) i)
          ((c * Real.exp (J y i) - β i) * J v i) 0 := by
      intro i
      have harg : ∀ t : ℝ, J (y + t • v) i = J y i + t * J v i := fun t => by
        simp [map_add, map_smul, smul_eq_mul]
      simp_rw [harg]
      have hlin : HasDerivAt (fun t : ℝ => J y i + t * J v i) (J v i) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (J v i)).const_add (J y i))
      have hexp : HasDerivAt (fun t : ℝ => c * Real.exp (J y i + t * J v i))
          (c * (Real.exp (J y i) * J v i)) 0 := by
        simpa using (hlin.exp.const_mul c)
      have hlin2 : HasDerivAt (fun t : ℝ => β i * (J y i + t * J v i)) (β i * J v i) 0 :=
        hlin.const_mul (β i)
      exact (hexp.fun_sub hlin2).congr_deriv (by ring)
    have hderiv : HasDerivAt ψ (∑ i : Fin k, (c * Real.exp (J y i) - β i) * J v i) 0 := by
      simpa [ψ, Φ] using HasDerivAt.fun_sum fun i _ => hderiv_i i
    have hzero : ∑ i : Fin k, (c * Real.exp (J y i) - β i) * J v i = 0 :=
      deriv_eq_zero_of_isLocalMin hψ_loc hderiv
    simp_rw [sub_mul, Finset.sum_sub_distrib, sub_eq_zero] at hzero
    exact hzero

end Sphere.Proofs
