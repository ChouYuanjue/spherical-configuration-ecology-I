import SphereTasks.Part5C
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

namespace M592Work

private lemma inner_eq_sum_fin3 (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma inner_xyz (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ⟪xyz x₁ y₁ z₁, xyz x₂ y₂ z₂⟫ = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [inner_eq_sum_fin3]
  simp [xyz]

private noncomputable def c₁ (h : ℝ) : ℝ := h
private noncomputable def c₂ (h : ℝ) : ℝ := 2 * h - 1
private noncomputable def c₃ (h : ℝ) : ℝ := -h + (1 - h) * (Real.sqrt 2 / 2)
private noncomputable def c₄ (h : ℝ) : ℝ := -h - (1 - h) * (Real.sqrt 2 / 2)

private noncomputable def explicitAntiprism (h : ℝ) : Points 8 :=
  let r := Real.sqrt (1 - h)
  let d := r * (Real.sqrt 2 / 2)
  let z := Real.sqrt h
  ![xyz r 0 z, xyz 0 r z, xyz (-r) 0 z, xyz 0 (-r) z,
    xyz d d (-z), xyz (-d) d (-z), xyz (-d) (-d) (-z), xyz d (-d) (-z)]

private lemma antiprism_eq_explicit {h : ℝ} (hh0 : 0 ≤ h) :
    antiprism h = explicitAntiprism h := by
  have hs : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh0
  have hns : (-Real.sqrt h) ^ 2 = h := by rw [neg_sq, hs]
  have hp2 : Real.pi * (2 : ℝ)⁻¹ = Real.pi / 2 := by ring
  have hp3 : (3 : ℝ) * (Real.pi / 2) = Real.pi / 2 + Real.pi := by ring
  have h14 : Real.pi / 2 + Real.pi / 4 = Real.pi / 4 + Real.pi / 2 := by ring
  have h24 : (2 : ℝ) * (Real.pi / 2) + Real.pi / 4 = Real.pi / 4 + Real.pi := by ring
  have h34 : (3 : ℝ) * (Real.pi / 2) + Real.pi / 4 = (Real.pi / 4 + Real.pi / 2) + Real.pi := by ring
  funext i
  fin_cases i <;>
    simp only [antiprism, explicitAntiprism, polar]
  · norm_num [hs, hp2]
  · norm_num [hs, hp2, Real.cos_pi_div_two, Real.sin_pi_div_two]
  · norm_num [hs]
    rw [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, Real.cos_pi, Real.sin_pi]
    simp
  · norm_num [hs]
    rw [hp3, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  · norm_num [hns, Real.cos_pi_div_four, Real.sin_pi_div_four]
  · norm_num [hns]
    rw [h14, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    simp
  · norm_num [hns]
    rw [h24, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_four, Real.sin_pi_div_four]
    simp
  · norm_num [hns]
    rw [h34, Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    simp

private lemma antiprism_unit {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (i : Fin 8) :
    ‖antiprism h i‖ = 1 := by
  rw [antiprism_eq_explicit hh0]
  have hh : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh0
  have hr : Real.sqrt (1 - h) ^ 2 = 1 - h := Real.sq_sqrt (sub_nonneg.mpr hh1)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : ‖explicitAntiprism h i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_sum_fin3]
    fin_cases i <;>
      simp [explicitAntiprism, xyz] <;>
      nlinarith [hh, hr, hs2]
  nlinarith [norm_nonneg (explicitAntiprism h i)]

private lemma sqrt2_bounds : 0 < Real.sqrt 2 / 2 ∧ Real.sqrt 2 / 2 < 1 := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_lt : Real.sqrt 2 < 2 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  exact ⟨by positivity, by linarith⟩

private lemma antiprism_pairs {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (f : ℝ → ℝ) :
    Energy (dot f) (antiprism h) =
      8 * f (c₁ h) + 4 * f (c₂ h) + 8 * f (c₃ h) + 8 * f (c₄ h) := by
  rw [antiprism_eq_explicit hh0]
  have hh : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh0
  have hr : Real.sqrt (1 - h) ^ 2 = 1 - h := Real.sq_sqrt (sub_nonneg.mpr hh1)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [Energy, dot, Finset.sum_filter, Fin.sum_univ_eight, Fin.lt_def]
  norm_num
  simp only [explicitAntiprism, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue, inner_xyz]
  ring_nf
  simp only [hh, hr, hs2]
  have e2a : -(1 - h) + h = c₂ h := by unfold c₂; ring
  have e2b : (1 - h) * 2 * (-1 / 2) + h = c₂ h := by unfold c₂; ring
  have e3 : (1 - h) * Real.sqrt 2 * (1 / 2) - h = c₃ h := by unfold c₃; ring
  have e4 : (1 - h) * Real.sqrt 2 * (-1 / 2) - h = c₄ h := by unfold c₄; ring
  rw [e2a, e2b, e3, e4]
  unfold c₁
  ring

private lemma c_lt_one {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h < 1) :
    c₁ h < 1 ∧ c₂ h < 1 ∧ c₃ h < 1 ∧ c₄ h < 1 := by
  obtain ⟨hs2_pos, hs2_lt⟩ := sqrt2_bounds
  refine ⟨hh1, ?_, ?_, ?_⟩
  · unfold c₂; linarith
  · unfold c₃; nlinarith
  · unfold c₄; nlinarith

private lemma explicit_pair_lt_one {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    {i j : Fin 8} (hij : i < j) : ⟪explicitAntiprism h i, explicitAntiprism h j⟫ < 1 := by
  have hh : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh0.le
  have hr : Real.sqrt (1 - h) ^ 2 = 1 - h := Real.sq_sqrt (sub_nonneg.mpr hh1.le)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  obtain ⟨hc1, hc2, hc3, hc4⟩ := c_lt_one hh0.le hh1
  have h1 : h < 1 := hc1
  have h2 : 2 * h - 1 < 1 := hc2
  have h3 : -h + (1 - h) * (Real.sqrt 2 / 2) < 1 := hc3
  have h4 : -h - (1 - h) * (Real.sqrt 2 / 2) < 1 := hc4
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd hij (by decide)
    | (simp [explicitAntiprism, inner_xyz];
       ring_nf;
       simp only [hh, hr, hs2];
       nlinarith [h1, h2, h3, h4])

private lemma antiprism_config {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    Configuration (antiprism h) := by
  have hunit := antiprism_unit hh0.le hh1.le
  refine ⟨?_, hunit⟩
  intro i j he
  by_contra hne
  have hlt : ⟪antiprism h i, antiprism h j⟫ < 1 := by
    rw [antiprism_eq_explicit hh0.le]
    rcases lt_trichotomy i j with hij | heq | hji
    · exact explicit_pair_lt_one hh0 hh1 hij
    · exact (hne heq).elim
    · rw [real_inner_comm]
      exact explicit_pair_lt_one hh0 hh1 hji
  rw [he, real_inner_self_eq_norm_sq, hunit j, one_pow] at hlt
  exact lt_irrefl (1 : ℝ) hlt

private noncomputable def gR (p t : ℝ) : ℝ := (1 - t) ^ (-p - 1)

private lemma rieszNormal_hasDerivAt {p t : ℝ} (hp : 0 ≤ p) (ht : t < 1) :
    HasDerivAt (rieszNormal p) (gR p t) t := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht
  by_cases hp0 : p = 0
  · subst hp0
    have heq : rieszNormal 0 = fun x => -Real.log (1 - x) := by
      ext x; simp [rieszNormal]
    rw [heq]
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t :=
      (hasDerivAt_id' t).const_sub 1
    have hlog := (hsub.log h1t.ne').neg
    convert hlog using 1
    simp only [gR, neg_zero, zero_sub]
    rw [Real.rpow_neg_one]
    ring
  · have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
    have heq : rieszNormal p = fun x => ((1 - x) ^ (-p) - 1) / p := by
      ext x; simp [rieszNormal, hp0]
    rw [heq]
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t :=
      (hasDerivAt_id' t).const_sub 1
    have hrp : HasDerivAt (fun x : ℝ => ((1 - x) ^ (-p) - 1) / p)
        (((-1) * (-p) * (1 - t) ^ (-p - 1)) / p) t :=
      ((hsub.rpow_const (Or.inl h1t.ne')).sub_const 1).div_const p
    convert hrp using 1
    simp only [gR]
    field_simp [hp_pos.ne']

private lemma gR_lt {p x y : ℝ} (hp : 0 ≤ p) (hx : x < 1) (hy : y < 1) (hxy : x < y) :
    gR p x < gR p y := by
  have hx' : 0 < 1 - x := sub_pos.mpr hx
  have hy' : 0 < 1 - y := sub_pos.mpr hy
  have hyx : 1 - y < 1 - x := by linarith
  have hp1 : 0 < p + 1 := by linarith
  have hpow : (1 - y) ^ (p + 1) < (1 - x) ^ (p + 1) := Real.rpow_lt_rpow hy'.le hyx hp1
  have hpos_y : 0 < (1 - y) ^ (p + 1) := Real.rpow_pos_of_pos hy' (p + 1)
  simp only [gR, show -p - 1 = -(p + 1) by ring, Real.rpow_neg hx'.le, Real.rpow_neg hy'.le]
  exact inv_strictAnti₀ hpos_y hpow

private noncomputable def E₀ (p h : ℝ) : ℝ :=
  8 * rieszNormal p (c₁ h) + 4 * rieszNormal p (c₂ h) +
    8 * rieszNormal p (c₃ h) + 8 * rieszNormal p (c₄ h)

private noncomputable def D₀ (p h : ℝ) : ℝ :=
  gR p (c₁ h) + gR p (c₂ h) - (1 + Real.sqrt 2 / 2) * gR p (c₃ h) -
    (1 - Real.sqrt 2 / 2) * gR p (c₄ h)

private lemma E₀_hasDerivAt {p h : ℝ} (hp : 0 ≤ p) (hh0 : 0 ≤ h) (hh1 : h < 1) :
    HasDerivAt (E₀ p) (8 * D₀ p h) h := by
  obtain ⟨hc1_lt, hc2_lt, hc3_lt, hc4_lt⟩ := c_lt_one hh0 hh1
  have d1 : HasDerivAt c₁ 1 h := by unfold c₁; exact hasDerivAt_id h
  have d2 : HasDerivAt c₂ 2 h := by
    unfold c₂
    simpa using ((hasDerivAt_id' h).const_mul 2).sub_const 1
  have d3 : HasDerivAt c₃ (-(1 + Real.sqrt 2 / 2)) h := by
    unfold c₃
    have hc : HasDerivAt (fun x : ℝ => -x + (1 - x) * (Real.sqrt 2 / 2))
        (-1 + (-1) * (Real.sqrt 2 / 2)) h :=
      (hasDerivAt_id' h).neg.add (((hasDerivAt_id' h).const_sub 1).mul_const _)
    convert hc using 1
    ring
  have d4 : HasDerivAt c₄ (-(1 - Real.sqrt 2 / 2)) h := by
    unfold c₄
    have hc : HasDerivAt (fun x : ℝ => -x - (1 - x) * (Real.sqrt 2 / 2))
        (-1 - (-1) * (Real.sqrt 2 / 2)) h :=
      (hasDerivAt_id' h).neg.sub (((hasDerivAt_id' h).const_sub 1).mul_const _)
    convert hc using 1
    ring
  have hE : HasDerivAt (E₀ p)
      (8 * (gR p (c₁ h) * 1) + 4 * (gR p (c₂ h) * 2) +
        8 * (gR p (c₃ h) * -(1 + Real.sqrt 2 / 2)) +
        8 * (gR p (c₄ h) * -(1 - Real.sqrt 2 / 2))) h := by
    unfold E₀
    exact ((((rieszNormal_hasDerivAt hp hc1_lt).comp h d1).const_mul 8).add
      (((rieszNormal_hasDerivAt hp hc2_lt).comp h d2).const_mul 4)).add
      (((rieszNormal_hasDerivAt hp hc3_lt).comp h d3).const_mul 8) |>.add
      (((rieszNormal_hasDerivAt hp hc4_lt).comp h d4).const_mul 8)
  convert hE using 1
  unfold D₀
  ring

private lemma D₀_strictMono {p : ℝ} (hp : 0 ≤ p) : StrictMonoOn (D₀ p) (Set.Ico 0 1) := by
  obtain ⟨hs2_pos, hs2_lt⟩ := sqrt2_bounds
  have hk1 : 0 < 1 + Real.sqrt 2 / 2 := by linarith
  have hk2 : 0 < 1 - Real.sqrt 2 / 2 := by linarith
  intro a ha b hb hab
  obtain ⟨ha1, ha2, ha3, ha4⟩ := c_lt_one ha.1 ha.2
  obtain ⟨hb1, hb2, hb3, hb4⟩ := c_lt_one hb.1 hb.2
  have g1 : gR p (c₁ a) < gR p (c₁ b) := gR_lt hp ha1 hb1 hab
  have g2 : gR p (c₂ a) < gR p (c₂ b) := gR_lt hp ha2 hb2 (by unfold c₂; linarith)
  have hc3_lt : c₃ b < c₃ a := by unfold c₃; nlinarith
  have hc4_lt : c₄ b < c₄ a := by unfold c₄; nlinarith
  have g3 : gR p (c₃ b) < gR p (c₃ a) := gR_lt hp hb3 ha3 hc3_lt
  have g4 : gR p (c₄ b) < gR p (c₄ a) := gR_lt hp hb4 ha4 hc4_lt
  unfold D₀
  nlinarith [g1, g2, mul_lt_mul_of_pos_left g3 hk1, mul_lt_mul_of_pos_left g4 hk2]

private lemma D₀_zero_neg {p : ℝ} (hp : 0 ≤ p) : D₀ p 0 < 0 := by
  obtain ⟨hs2_pos, hs2_lt⟩ := sqrt2_bounds
  have hc10 : c₁ 0 = 0 := rfl
  have hc20 : c₂ 0 = -1 := by unfold c₂; ring
  have hc30 : c₃ 0 = Real.sqrt 2 / 2 := by unfold c₃; ring
  have hc40 : c₄ 0 = -(Real.sqrt 2 / 2) := by unfold c₄; ring
  have hneg_lt : -(Real.sqrt 2 / 2) < 1 := by linarith
  have h1 : gR p 0 < gR p (Real.sqrt 2 / 2) :=
    gR_lt hp (by norm_num) hs2_lt hs2_pos
  have h2 : gR p (-1) < gR p (-(Real.sqrt 2 / 2)) :=
    gR_lt hp (by norm_num) hneg_lt (by linarith)
  have h3 : gR p (-(Real.sqrt 2 / 2)) < gR p (Real.sqrt 2 / 2) :=
    gR_lt hp hneg_lt hs2_lt (by linarith)
  unfold D₀
  rw [hc10, hc20, hc30, hc40]
  nlinarith [h1, h2, h3, hs2_pos]

private lemma D₀_pos_right {p : ℝ} (hp : 0 ≤ p) :
    ∃ b ∈ Set.Ioo (0 : ℝ) 1, 0 < D₀ p b := by
  obtain ⟨hs2_pos, hs2_lt⟩ := sqrt2_bounds
  let M : ℝ := max 2 (2 * gR p (Real.sqrt 2 / 2) + 1)
  have hM2 : 2 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := by linarith
  let b : ℝ := 1 - M⁻¹
  have hb0 : 0 < b := by
    have hinv : M⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hM2
    linarith
  have hb1 : b < 1 := by
    have : 0 < M⁻¹ := inv_pos.mpr hM_pos
    linarith
  refine ⟨b, ⟨hb0, hb1⟩, ?_⟩
  obtain ⟨_, _, hc3_lt1, hc4_lt1⟩ := c_lt_one hb0.le hb1
  have hc3_le : c₃ b ≤ Real.sqrt 2 / 2 := by unfold c₃; nlinarith
  have hc4_le : c₄ b ≤ Real.sqrt 2 / 2 := by unfold c₄; nlinarith
  have hc3_mono : gR p (c₃ b) ≤ gR p (Real.sqrt 2 / 2) := by
    rcases eq_or_lt_of_le hc3_le with he | hl
    · rw [he]
    · exact (gR_lt hp hc3_lt1 hs2_lt hl).le
  have hc4_mono : gR p (c₄ b) ≤ gR p (Real.sqrt 2 / 2) := by
    rcases eq_or_lt_of_le hc4_le with he | hl
    · rw [he]
    · exact (gR_lt hp hc4_lt1 hs2_lt hl).le
  have h1b : 1 - b = M⁻¹ := by simp [b]
  have hg1 : M ≤ gR p (c₁ b) := by
    unfold gR c₁
    rw [h1b, show -p - 1 = -(p + 1) by ring, Real.rpow_neg (inv_nonneg.mpr hM_pos.le),
      Real.inv_rpow hM_pos.le, inv_inv]
    calc M = M ^ (1 : ℝ) := (Real.rpow_one M).symm
      _ ≤ M ^ (p + 1) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hg2 : 0 < gR p (c₂ b) := by
    unfold gR c₂
    exact Real.rpow_pos_of_pos (by linarith) _
  have hM_gt : 2 * gR p (Real.sqrt 2 / 2) < M := by
    have := le_max_right 2 (2 * gR p (Real.sqrt 2 / 2) + 1)
    change 2 * gR p (Real.sqrt 2 / 2) + 1 ≤ M at this
    linarith
  unfold D₀
  nlinarith [hg1, hg2, hc3_mono, hc4_mono, hs2_lt, hs2_pos, hM_gt]

private lemma D₀_continuousOn {p : ℝ} : ContinuousOn (D₀ p) (Set.Ico 0 1) := by
  have hsub (f : ℝ → ℝ) (hf : Continuous f) (h1 : ∀ x ∈ Set.Ico (0 : ℝ) 1, f x < 1) :
      ContinuousOn (fun x => gR p (f x)) (Set.Ico 0 1) := by
    intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    have hpos : 1 - f x ≠ 0 := sub_ne_zero.mpr (ne_of_gt (h1 x hx))
    exact ((continuous_const.sub hf).continuousAt.rpow continuousAt_const (Or.inl hpos))
  have h1 := hsub c₁ continuous_id fun x hx => (c_lt_one hx.1 hx.2).1
  have h2 := hsub c₂ (by unfold c₂; continuity) fun x hx => (c_lt_one hx.1 hx.2).2.1
  have h3 := hsub c₃ (by unfold c₃; continuity) fun x hx => (c_lt_one hx.1 hx.2).2.2.1
  have h4 := hsub c₄ (by unfold c₄; continuity) fun x hx => (c_lt_one hx.1 hx.2).2.2.2
  exact ((h1.add h2).sub (continuousOn_const.mul h3)).sub (continuousOn_const.mul h4)

end M592Work
open M592Work

theorem verifiedM592 : M592 := by
  intro p hp
  obtain ⟨b, hb, hb_pos⟩ := D₀_pos_right hp
  have hIcc_sub : Set.Icc (0 : ℝ) b ⊆ Set.Ico 0 1 := fun x hx => ⟨hx.1, hx.2.trans_lt hb.2⟩
  have hcont_Icc : ContinuousOn (D₀ p) (Set.Icc 0 b) := D₀_continuousOn.mono hIcc_sub
  have hzero_in : (0 : ℝ) ∈ Set.Icc (D₀ p 0) (D₀ p b) :=
    ⟨(D₀_zero_neg hp).le, hb_pos.le⟩
  obtain ⟨h₀, hh₀_mem, hD_zero⟩ := intermediate_value_Icc hb.1.le hcont_Icc hzero_in
  have hh₀0 : 0 < h₀ := by
    rcases eq_or_lt_of_le hh₀_mem.1 with h0 | hpos
    · exfalso
      have h0neg := D₀_zero_neg hp
      have h0zero : D₀ p 0 = 0 := calc
        D₀ p 0 = D₀ p h₀ := congrArg (D₀ p) h0
        _ = 0 := hD_zero
      linarith
    · exact hpos
  have hh₀1 : h₀ < 1 := hh₀_mem.2.trans_lt hb.2
  have hstrict_min : ∀ z ∈ Set.Ioo (0 : ℝ) 1, z ≠ h₀ → E₀ p h₀ < E₀ p z := by
    intro z hz hne
    rcases lt_trichotomy z h₀ with hlt | heq | hgt
    · have hcont : ContinuousOn (E₀ p) (Set.Icc z h₀) := fun x hx =>
        (E₀_hasDerivAt hp (hz.1.le.trans hx.1) (hx.2.trans_lt hh₀1)).continuousAt.continuousWithinAt
      have hderiv : ∀ x ∈ Set.Ioo z h₀, HasDerivAt (E₀ p) (8 * D₀ p x) x := fun x hx =>
        E₀_hasDerivAt hp (hz.1.le.trans hx.1.le) (hx.2.trans hh₀1)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (E₀ p) (fun x => 8 * D₀ p x)
        hlt hcont hderiv
      have hcD : D₀ p c < 0 := by
        rw [← hD_zero]
        exact D₀_strictMono hp ⟨hz.1.le.trans hc.1.le, hc.2.trans hh₀1⟩ ⟨hh₀0.le, hh₀1⟩ hc.2
      have hdiv : (E₀ p h₀ - E₀ p z) / (h₀ - z) < 0 := by rw [← hslope]; linarith
      have hnum : E₀ p h₀ - E₀ p z < 0 := by
        have hm := mul_neg_of_neg_of_pos hdiv (sub_pos.mpr hlt)
        rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')] at hm
      linarith
    · exact (hne heq).elim
    · have hcont : ContinuousOn (E₀ p) (Set.Icc h₀ z) := fun x hx =>
        (E₀_hasDerivAt hp (hh₀0.le.trans hx.1) (hx.2.trans_lt hz.2)).continuousAt.continuousWithinAt
      have hderiv : ∀ x ∈ Set.Ioo h₀ z, HasDerivAt (E₀ p) (8 * D₀ p x) x := fun x hx =>
        E₀_hasDerivAt hp (hh₀0.le.trans hx.1.le) (hx.2.trans hz.2)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (E₀ p) (fun x => 8 * D₀ p x)
        hgt hcont hderiv
      have hcD : 0 < D₀ p c := by
        rw [← hD_zero]
        exact D₀_strictMono hp ⟨hh₀0.le, hh₀1⟩ ⟨hh₀0.le.trans hc.1.le, hc.2.trans hz.2⟩ hc.1
      have hdiv : 0 < (E₀ p z - E₀ p h₀) / (z - h₀) := by rw [← hslope]; linarith
      have hnum : 0 < E₀ p z - E₀ p h₀ := by
        have hm := mul_pos hdiv (sub_pos.mpr hgt)
        rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')] at hm
      linarith
  refine ⟨h₀, ⟨⟨hh₀0, hh₀1⟩, antiprism_config hh₀0 hh₀1, fun z hz => ?_⟩, fun z hz => ?_⟩
  · rw [antiprism_pairs hh₀0.le hh₀1.le, antiprism_pairs hz.1.le hz.2.le]
    by_cases he : z = h₀
    · subst he; exact le_rfl
    · exact (hstrict_min z hz he).le
  · by_contra hne
    have hlt := hstrict_min z hz.1 hne
    have hle := hz.2.2 h₀ ⟨hh₀0, hh₀1⟩
    rw [antiprism_pairs hz.1.1.le hz.1.2.le, antiprism_pairs hh₀0.le hh₀1.le] at hle
    exact hlt.not_ge hle

end Sphere.Proofs
