import SphereTasks.Part8AB

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

namespace M809Aux

private lemma one_sub_inner_pos {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : x ≠ y) :
    0 < 1 - ⟪x, y⟫ := by
  have hsub_sq : ‖x - y‖ ^ 2 = 2 * (1 - ⟪x, y⟫) := by
    rw [norm_sub_sq_real, hx, hy]
    ring
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hsq_pos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos hpos
  linarith

private lemma bessel_two {p e b : E} (hp : ‖p‖ = 1) (he : ‖e‖ = 1) (hpe : ⟪p, e⟫ = 0) :
    ⟪b, p⟫ ^ 2 + ⟪b, e⟫ ^ 2 ≤ ‖b‖ ^ 2 := by
  let bp := ⟪b, p⟫
  let be := ⟪b, e⟫
  have hnonneg : 0 ≤ ‖b - bp • p - be • e‖ ^ 2 := sq_nonneg _
  have h1 : ‖b - bp • p‖ ^ 2 = ‖b‖ ^ 2 - bp ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hp, mul_one, sq_abs]
    dsimp [bp]
    ring
  have h2 : ⟪b - bp • p, be • e⟫ = be ^ 2 := by
    rw [inner_sub_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, hpe]
    dsimp [be]
    ring
  have h3 : ‖be • e‖ ^ 2 = be ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs]
  rw [norm_sub_sq_real, h1, h2, h3] at hnonneg
  linarith

private lemma pair_lower_bound {x y b : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : x ≠ y)
    (c : ℝ) : (c ^ 2 - ‖b‖ ^ 2) / 2 ≤ (c + ⟪b, x⟫) * (c + ⟪b, y⟫) / (1 - ⟪x, y⟫) := by
  have h1mt : 0 < 1 - ⟪x, y⟫ := one_sub_inner_pos hx hy hxy
  by_cases hsum0 : x + y = 0
  · have hy_neg : y = -x := eq_neg_of_add_eq_zero_right hsum0
    have hxy_val : ⟪x, y⟫ = -1 := by
      rw [hy_neg, inner_neg_right, real_inner_self_eq_norm_sq, hx]
      ring
    have hby_val : ⟪b, y⟫ = -⟪b, x⟫ := by
      rw [hy_neg, inner_neg_right]
    have hcs : ⟪b, x⟫ ^ 2 ≤ ‖b‖ ^ 2 := by
      have habs : |⟪b, x⟫| ≤ ‖b‖ := by
        simpa [hx] using abs_real_inner_le_norm b x
      nlinarith [norm_nonneg b, le_abs_self ⟪b, x⟫, neg_le_abs ⟪b, x⟫]
    rw [hxy_val, hby_val]
    linarith
  · let a := ‖x + y‖ / 2
    let d := ‖x - y‖ / 2
    let p := ‖x + y‖⁻¹ • (x + y)
    let e := ‖x - y‖⁻¹ • (x - y)
    have hsp : 0 < ‖x + y‖ := norm_pos_iff.mpr hsum0
    have hdp : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hp : ‖p‖ = 1 := by
      dsimp [p]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsp), inv_mul_cancel₀ hsp.ne']
    have he : ‖e‖ = 1 := by
      dsimp [e]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hdp), inv_mul_cancel₀ hdp.ne']
    have hpe : ⟪p, e⟫ = 0 := by
      dsimp [p, e]
      simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_comm y x, hx, hy]
      ring
    have hap : a • p = (1 / 2 : ℝ) • (x + y) := by
      dsimp [a, p]
      rw [smul_smul, div_mul_eq_mul_div, mul_inv_cancel₀ hsp.ne']
    have hde : d • e = (1 / 2 : ℝ) • (x - y) := by
      dsimp [d, e]
      rw [smul_smul, div_mul_eq_mul_div, mul_inv_cancel₀ hdp.ne']
    have hx_dec : x = a • p + d • e := by
      rw [hap, hde, smul_add, smul_sub]
      module
    have hy_dec : y = a • p - d • e := by
      rw [hap, hde, smul_add, smul_sub]
      module
    have ha2d2 : a ^ 2 + d ^ 2 = 1 := by
      have h1 : ‖x + y‖ ^ 2 = 2 * (1 + ⟪x, y⟫) := by
        rw [norm_add_sq_real, hx, hy]
        ring
      have h2 : ‖x - y‖ ^ 2 = 2 * (1 - ⟪x, y⟫) := by
        rw [norm_sub_sq_real, hx, hy]
        ring
      dsimp [a, d]
      linarith
    have hd2 : 1 - ⟪x, y⟫ = 2 * d ^ 2 := by
      have h2 : ‖x - y‖ ^ 2 = 2 * (1 - ⟪x, y⟫) := by
        rw [norm_sub_sq_real, hx, hy]
        ring
      dsimp [d]
      linarith
    have hbx : ⟪b, x⟫ = a * ⟪b, p⟫ + d * ⟪b, e⟫ := by
      rw [hx_dec]
      simp only [inner_add_right, real_inner_smul_right]
    have hby : ⟪b, y⟫ = a * ⟪b, p⟫ - d * ⟪b, e⟫ := by
      rw [hy_dec]
      simp only [inner_sub_right, real_inner_smul_right]
    have hbessel : ⟪b, p⟫ ^ 2 + ⟪b, e⟫ ^ 2 ≤ ‖b‖ ^ 2 := bessel_two hp he hpe
    have hnum_eq :
        (c + ⟪b, x⟫) * (c + ⟪b, y⟫) - d ^ 2 * (c ^ 2 - ‖b‖ ^ 2) =
          (a * c + ⟪b, p⟫) ^ 2 + d ^ 2 * (‖b‖ ^ 2 - ⟪b, p⟫ ^ 2 - ⟪b, e⟫ ^ 2) := by
      have ha2 : a ^ 2 = 1 - d ^ 2 := by linarith
      rw [hbx, hby]
      ring_nf
      rw [ha2]
      ring
    have hnum_nonneg : 0 ≤ (c + ⟪b, x⟫) * (c + ⟪b, y⟫) - d ^ 2 * (c ^ 2 - ‖b‖ ^ 2) := by
      rw [hnum_eq]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (by linarith))
    have hd_pos : 0 < d := div_pos hdp (by norm_num)
    have hdiff :
        (c + ⟪b, x⟫) * (c + ⟪b, y⟫) / (1 - ⟪x, y⟫) - (c ^ 2 - ‖b‖ ^ 2) / 2 =
          ((c + ⟪b, x⟫) * (c + ⟪b, y⟫) - d ^ 2 * (c ^ 2 - ‖b‖ ^ 2)) / (2 * d ^ 2) := by
      rw [hd2]
      field_simp [hd_pos.ne']
    have hdiff_nonneg : 0 ≤ (c + ⟪b, x⟫) * (c + ⟪b, y⟫) / (1 - ⟪x, y⟫) - (c ^ 2 - ‖b‖ ^ 2) / 2 := by
      rw [hdiff]
      exact div_nonneg hnum_nonneg (by positivity)
    linarith

private lemma ell_pos {c : ℝ} {b x : E} (hc : 0 < c) (hhyp : c ^ 2 - ‖b‖ ^ 2 = 1) (hx : ‖x‖ = 1) :
    0 < c + ⟪b, x⟫ := by
  have hb_lt_c : ‖b‖ < c := by nlinarith [norm_nonneg b]
  have habs : |⟪b, x⟫| ≤ ‖b‖ := by simpa [hx] using abs_real_inner_le_norm b x
  linarith [neg_le_abs ⟪b, x⟫]

private lemma conformal_unnorm_inner {c : ℝ} {b x y : E} (hc : 0 < c)
    (hhyp : c ^ 2 - ‖b‖ ^ 2 = 1) :
    ⟪b + x + (⟪b, x⟫ / (1 + c)) • b, b + y + (⟪b, y⟫ / (1 + c)) • b⟫ =
      (c + ⟪b, x⟫) * (c + ⟪b, y⟫) - (1 - ⟪x, y⟫) := by
  have hc1 : 1 + c ≠ 0 := by linarith
  have hu_eq (z : E) : b + z + (⟪b, z⟫ / (1 + c)) • b = z + (1 + ⟪b, z⟫ / (1 + c)) • b := by
    rw [add_smul, one_smul]
    abel
  have hbn : ⟪b, b⟫ = c ^ 2 - 1 := by
    rw [real_inner_self_eq_norm_sq]
    linarith
  rw [hu_eq x, hu_eq y]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hbn,
    real_inner_comm x b]
  field_simp [hc1]
  ring

private lemma conformal_norm_eq_one {c : ℝ} {b x : E} (hc : 0 < c) (hhyp : c ^ 2 - ‖b‖ ^ 2 = 1)
    (hx : ‖x‖ = 1) : ‖conformalPoint c b x‖ = 1 := by
  have hl : 0 < c + ⟪b, x⟫ := ell_pos hc hhyp hx
  let u := b + x + (⟪b, x⟫ / (1 + c)) • b
  have hu_sq : ‖u‖ ^ 2 = (c + ⟪b, x⟫) ^ 2 := by
    dsimp [u]
    rw [← real_inner_self_eq_norm_sq, conformal_unnorm_inner hc hhyp, real_inner_self_eq_norm_sq, hx]
    ring
  have hu_norm : ‖u‖ = c + ⟪b, x⟫ := by
    have hsq := hu_sq
    nlinarith [norm_nonneg u]
  change ‖(c + ⟪b, x⟫)⁻¹ • u‖ = 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hl), hu_norm, inv_mul_cancel₀ hl.ne']

private lemma one_sub_conformal_inner {c : ℝ} {b x y : E} (hc : 0 < c)
    (hhyp : c ^ 2 - ‖b‖ ^ 2 = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    1 - ⟪conformalPoint c b x, conformalPoint c b y⟫ =
      (1 - ⟪x, y⟫) / ((c + ⟪b, x⟫) * (c + ⟪b, y⟫)) := by
  have hlx : 0 < c + ⟪b, x⟫ := ell_pos hc hhyp hx
  have hly : 0 < c + ⟪b, y⟫ := ell_pos hc hhyp hy
  dsimp [conformalPoint]
  rw [real_inner_smul_left, real_inner_smul_right, conformal_unnorm_inner hc hhyp]
  field_simp [hlx.ne', hly.ne']
  ring

end M809Aux

theorem verifiedM809 : M809 := by
  intro X ⟨hXinj, hXunit⟩
  constructor
  · intro c b
    have hpair :
        ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j), ((c ^ 2 - ‖b‖ ^ 2) / 2) ≤
          conformalEnergy X c b := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
      have hij : i < j := (Finset.mem_filter.mp hj).2
      exact M809Aux.pair_lower_bound (hXunit i) (hXunit j) (fun h => hij.ne (hXinj h)) c
    have hcard :
        (∑ i : Fin 7, (Finset.univ.filter (fun j : Fin 7 => i < j)).card) = 21 := by
      decide
    have hconst :
        (∑ i : Fin 7, ∑ _j ∈ Finset.univ.filter (fun j => i < j), ((c ^ 2 - ‖b‖ ^ 2) / 2)) =
          21 / 2 * (c ^ 2 - ‖b‖ ^ 2) := by
      simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
      have hcardR :
          (∑ i : Fin 7, ((Finset.univ.filter (fun j : Fin 7 => i < j)).card : ℝ)) = 21 := by
        exact_mod_cast hcard
      rw [hcardR]
      ring
    linarith
  · intro c b hc hhyp
    let Y := fun i => conformalPoint c b (X i)
    have hYunit : ∀ i, ‖Y i‖ = 1 := fun i => M809Aux.conformal_norm_eq_one hc hhyp (hXunit i)
    have hYinj : Function.Injective Y := by
      intro i j hij
      have h1 : 1 - ⟪Y i, Y j⟫ = 0 := by
        rw [hij, real_inner_self_eq_norm_sq, hYunit j]
        ring
      rw [M809Aux.one_sub_conformal_inner hc hhyp (hXunit i) (hXunit j)] at h1
      have hlx : 0 < c + ⟪b, X i⟫ := M809Aux.ell_pos hc hhyp (hXunit i)
      have hly : 0 < c + ⟪b, X j⟫ := M809Aux.ell_pos hc hhyp (hXunit j)
      have h1mt : 1 - ⟪X i, X j⟫ = 0 := by
        by_contra hne
        exact (div_ne_zero hne (mul_pos hlx hly).ne') h1
      have hsub_sq : ‖X i - X j‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hXunit i, hXunit j]
        linarith
      have hdiff0 : X i - X j = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsub_sq)
      exact hXinj (sub_eq_zero.mp hdiff0)
    refine ⟨⟨hYinj, hYunit⟩, ?_⟩
    unfold Energy dot conformalEnergy
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    rw [M809Aux.one_sub_conformal_inner hc hhyp (hXunit i) (hXunit j), one_div_div]

end Sphere.Proofs
