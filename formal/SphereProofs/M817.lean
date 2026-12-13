import SphereTasks.Part8AB
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

noncomputable section

open scoped RealInnerProductSpace BigOperators

namespace Sphere.Proofs

open Sphere Sphere.Tasks

namespace M817Work

private lemma inner_fin3 (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [RCLike.inner_apply, mul_comm]

private lemma xyz0 (a b c : ℝ) : (xyz a b c) 0 = a := rfl
private lemma xyz1 (a b c : ℝ) : (xyz a b c) 1 = b := rfl
private lemma xyz2 (a b c : ℝ) : (xyz a b c) 2 = c := rfl

private structure OrthoFrame (a₀ a₁ a₂ : E) : Prop where
  n0 : ⟪a₀, a₀⟫ = 1
  n1 : ⟪a₁, a₁⟫ = 1
  n2 : ⟪a₂, a₂⟫ = 1
  o01 : ⟪a₀, a₁⟫ = 0
  o02 : ⟪a₀, a₂⟫ = 0
  o12 : ⟪a₁, a₂⟫ = 0
  parseval : ∀ x y : E,
    ⟪a₀, x⟫ * ⟪a₀, y⟫ + ⟪a₁, x⟫ * ⟪a₁, y⟫ + ⟪a₂, x⟫ * ⟪a₂, y⟫ = ⟪x, y⟫

private lemma complete_from_one (x : E) (hx : ⟪x, x⟫ = 1) :
    ∃ u₁ u₂ : E, OrthoFrame x u₁ u₂ := by
  have hnorm : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
    rw [inner_fin3] at hx; linarith
  by_cases h01 : x 0 ^ 2 + x 1 ^ 2 = 0
  · have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx2 : x 2 ^ 2 = 1 := by linarith
    refine ⟨xyz 1 0 0, xyz 0 1 0, ⟨hx, ?_, ?_, ?_, ?_, ?_, fun y z => ?_⟩⟩
    · simp only [inner_fin3, xyz0, xyz1, xyz2]; ring
    · simp only [inner_fin3, xyz0, xyz1, xyz2]; ring
    · simp only [inner_fin3, xyz0, xyz1, xyz2]; rw [hx0]; ring
    · simp only [inner_fin3, xyz0, xyz1, xyz2]; rw [hx1]; ring
    · simp only [inner_fin3, xyz0, xyz1, xyz2]; ring
    · simp only [inner_fin3, xyz0, xyz1, xyz2]
      rw [hx0, hx1]; ring_nf; rw [hx2]; ring
  · have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h01)
    let r := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hr_sq : r ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt hpos.le
    refine ⟨xyz (-x 1 / r) (x 0 / r) 0, xyz (-x 0 * x 2 / r) (-x 1 * x 2 / r) r,
      ⟨hx, ?_, ?_, ?_, ?_, ?_, fun y z => ?_⟩⟩
    · simp only [inner_fin3, xyz0, xyz1, xyz2]
      field_simp [hr_pos.ne']; linarith [hr_sq]
    · simp only [inner_fin3, xyz0, xyz1, xyz2]
      field_simp [hr_pos.ne']
      ring_nf
      rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr_sq, show x 2 ^ 2 = 1 - x 0 ^ 2 - x 1 ^ 2 by linarith]
      ring
    · simp only [inner_fin3, xyz0, xyz1, xyz2]
      ring
    · simp only [inner_fin3, xyz0, xyz1, xyz2]
      field_simp [hr_pos.ne']; ring_nf; rw [hr_sq]; ring
    · simp only [inner_fin3, xyz0, xyz1, xyz2]
      ring
    · simp only [inner_fin3, xyz0, xyz1, xyz2]
      field_simp [hr_pos.ne']
      ring_nf
      rw [hr_sq]
      ring_nf
      rw [show x 2 ^ 2 = 1 - x 0 ^ 2 - x 1 ^ 2 by linarith]
      rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr_sq]
      ring

private lemma cos_two_pi_sub (θ : ℝ) : Real.cos (2 * Real.pi - θ) = Real.cos θ := by
  rw [Real.cos_sub, show 2 * Real.pi = Real.pi + Real.pi by ring, Real.cos_add, Real.sin_add,
    Real.cos_pi, Real.sin_pi]
  ring

private lemma sin_two_pi_sub (θ : ℝ) : Real.sin (2 * Real.pi - θ) = -Real.sin θ := by
  rw [Real.sin_sub, show 2 * Real.pi = Real.pi + Real.pi by ring, Real.cos_add, Real.sin_add,
    Real.cos_pi, Real.sin_pi]
  ring

private lemma cos_two_pi_add (θ : ℝ) : Real.cos (2 * Real.pi + θ) = Real.cos θ := by
  rw [Real.cos_add, show 2 * Real.pi = Real.pi + Real.pi by ring, Real.cos_add, Real.sin_add,
    Real.cos_pi, Real.sin_pi]
  ring

private lemma cos_pi_sub (θ : ℝ) : Real.cos (Real.pi - θ) = -Real.cos θ := by
  rw [Real.cos_sub, Real.cos_pi, Real.sin_pi]
  ring

private lemma sin_pi_sub (θ : ℝ) : Real.sin (Real.pi - θ) = Real.sin θ := by
  rw [Real.sin_sub, Real.cos_pi, Real.sin_pi]
  ring

private lemma cos_sub_pi_div_two (θ : ℝ) : Real.cos (θ - Real.pi / 2) = Real.sin θ := by
  rw [Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, cos_pi_sub, Real.cos_pi_div_three]

private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, sin_pi_sub, Real.sin_pi_div_three]

private lemma arc_ge_of_cos_le {θ α : ℝ} (hθ : θ ∈ Set.Icc 0 (2 * Real.pi))
    (hα : α ∈ Set.Icc 0 Real.pi) (hcos : Real.cos θ ≤ Real.cos α) :
    α ≤ θ ∧ θ ≤ 2 * Real.pi - α := by
  by_cases hpi : θ ≤ Real.pi
  · have hge : α ≤ θ := (Real.strictAntiOn_cos.le_iff_ge ⟨hθ.1, hpi⟩ hα).mp hcos
    exact ⟨hge, by linarith [hα.2, hpi]⟩
  · have hpi' : Real.pi < θ := lt_of_not_ge hpi
    let θ' := 2 * Real.pi - θ
    have hθ' : θ' ∈ Set.Icc 0 Real.pi := ⟨by linarith [hθ.2], by linarith [hpi']⟩
    have hcos' : Real.cos θ' ≤ Real.cos α := by simpa [θ', cos_two_pi_sub] using hcos
    have hge : α ≤ θ' := (Real.strictAntiOn_cos.le_iff_ge hθ' hα).mp hcos'
    exact ⟨by linarith [hα.2, hpi'], by dsimp [θ'] at hge; linarith⟩

private def ang (e₀ w₀ p : E) : ℝ :=
  if 0 ≤ ⟪p, w₀⟫ then Real.arccos ⟪p, e₀⟫ else 2 * Real.pi - Real.arccos ⟪p, e₀⟫

private lemma ang_spec {u e₀ w₀ p : E} (hf : OrthoFrame u e₀ w₀)
    (hp_norm : ‖p‖ = 1) (hpu : ⟪p, u⟫ = 0) :
    Real.cos (ang e₀ w₀ p) = ⟪p, e₀⟫ ∧
    Real.sin (ang e₀ w₀ p) = ⟪p, w₀⟫ ∧
    ang e₀ w₀ p ∈ Set.Ico 0 (2 * Real.pi) := by
  have hnorm : ⟪p, e₀⟫ ^ 2 + ⟪p, w₀⟫ ^ 2 = 1 := by
    have hpar := hf.parseval p p
    have hpp : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp_norm, one_pow]
    have hup : ⟪u, p⟫ = 0 := by rw [real_inner_comm]; exact hpu
    have hep : ⟪e₀, p⟫ = ⟪p, e₀⟫ := real_inner_comm p e₀
    have hwp : ⟪w₀, p⟫ = ⟪p, w₀⟫ := real_inner_comm p w₀
    rw [hup, hep, hwp, zero_mul, zero_add] at hpar
    rw [← hpp, ← hpar]
    ring
  let c := ⟪p, e₀⟫
  let d := ⟪p, w₀⟫
  have hc1 : -1 ≤ c := by nlinarith [sq_nonneg d, hnorm]
  have hc2 : c ≤ 1 := by nlinarith [sq_nonneg d, hnorm]
  let φ := Real.arccos c
  have hcosphi : Real.cos φ = c := Real.cos_arccos hc1 hc2
  have hsinphi : Real.sin φ = |d| := by
    dsimp only [φ]
    rw [Real.sin_arccos, show 1 - c ^ 2 = d ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  dsimp only [ang]
  split_ifs with hwn
  · rw [abs_of_nonneg hwn] at hsinphi
    exact ⟨hcosphi, hsinphi, Real.arccos_nonneg c,
      lt_of_le_of_lt (Real.arccos_le_pi c) (by linarith [Real.pi_pos])⟩
  · have hd_neg : d < 0 := lt_of_not_ge hwn
    rw [abs_of_neg hd_neg] at hsinphi
    have hphi_pos : 0 < φ := by
      refine lt_of_le_of_ne (Real.arccos_nonneg c) ?_
      intro h0
      have hce : c = 1 := by rw [← hcosphi, ← h0, Real.cos_zero]
      nlinarith [hce, hd_neg, hnorm]
    have hphi_lt : φ < Real.pi := by
      refine lt_of_le_of_ne (Real.arccos_le_pi c) ?_
      intro hpi
      have hce : c = -1 := by rw [← hcosphi, hpi, Real.cos_pi]
      nlinarith [hce, hd_neg, hnorm]
    exact ⟨by rw [cos_two_pi_sub, hcosphi], by rw [sin_two_pi_sub, hsinphi]; ring,
      by linarith, by linarith⟩

private lemma inner_eq_cos_sub {u e₀ w₀ p q : E} (hf : OrthoFrame u e₀ w₀)
    (hp_norm : ‖p‖ = 1) (hpu : ⟪p, u⟫ = 0)
    (hq_norm : ‖q‖ = 1) (hqu : ⟪q, u⟫ = 0) :
    ⟪p, q⟫ = Real.cos (ang e₀ w₀ p - ang e₀ w₀ q) := by
  obtain ⟨hcp, hsp, _⟩ := ang_spec hf hp_norm hpu
  obtain ⟨hcq, hsq, _⟩ := ang_spec hf hq_norm hqu
  rw [Real.cos_sub, hcp, hsp, hcq, hsq]
  have hpar := hf.parseval p q
  have hup : ⟪u, p⟫ = 0 := by rw [real_inner_comm]; exact hpu
  have hep : ⟪e₀, p⟫ = ⟪p, e₀⟫ := real_inner_comm p e₀
  have hwp : ⟪w₀, p⟫ = ⟪p, w₀⟫ := real_inner_comm p w₀
  have heq : ⟪e₀, q⟫ = ⟪q, e₀⟫ := real_inner_comm q e₀
  have hwq : ⟪w₀, q⟫ = ⟪q, w₀⟫ := real_inner_comm q w₀
  rw [← hpar, hup, hep, hwp, heq, hwq, zero_mul, zero_add]

private lemma not_both_in_arc {R L δ₁ δ₂ : ℝ} (hR_lo : 4 / 9 ≤ R)
    (hL_le : L ≤ Real.pi)
    (hδ1 : δ₁ ∈ Set.Ioo 0 L) (hδ2 : δ₂ ∈ Set.Ioo 0 L)
    (hc1L : Real.cos δ₁ ≤ 1 / (3 * Real.sqrt R))
    (hc1R : Real.cos (L - δ₁) ≤ 1 / (3 * Real.sqrt R))
    (hc2L : Real.cos δ₂ ≤ 1 / (3 * Real.sqrt R))
    (hc2R : Real.cos (L - δ₂) ≤ 1 / (3 * Real.sqrt R))
    (hdiff : Real.cos (δ₂ - δ₁) ≤ 1 / 3) : False := by
  let r := Real.sqrt R
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr_ge : (2 : ℝ) / 3 ≤ r := Real.le_sqrt_of_sq_le (by linarith)
  have hb_ub : 1 / (3 * r) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hb_pos : 0 < 1 / (3 * r) := by positivity
  let β := Real.arccos (1 / (3 * r))
  have hβ_mem : β ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hcosβ : Real.cos β = 1 / (3 * r) := Real.cos_arccos (by linarith) (by linarith)
  have hβ_ge : Real.pi / 3 ≤ β := by
    have hmem : Real.pi / 3 ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    refine (Real.strictAntiOn_cos.le_iff_ge hβ_mem hmem).mp ?_
    rw [hcosβ, Real.cos_pi_div_three, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let γ := Real.arccos (1 / 3 : ℝ)
  have hγ_mem : γ ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hcosγ : Real.cos γ = 1 / 3 := Real.cos_arccos (by norm_num) (by norm_num)
  have hγ_gt : Real.pi / 3 < γ := by
    have hmem : Real.pi / 3 ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hlt : Real.cos γ < Real.cos (Real.pi / 3) := by
      rw [hcosγ, Real.cos_pi_div_three]; norm_num
    exact (Real.strictAntiOn_cos.lt_iff_gt hγ_mem hmem).mp hlt
  have hδ1_ge : β ≤ δ₁ :=
    (Real.strictAntiOn_cos.le_iff_ge ⟨hδ1.1.le, hδ1.2.le.trans hL_le⟩ hβ_mem).mp
      (by rw [hcosβ]; exact hc1L)
  have hδ1R_ge : β ≤ L - δ₁ :=
    (Real.strictAntiOn_cos.le_iff_ge ⟨sub_nonneg.mpr hδ1.2.le, by linarith [hδ1.1, hL_le]⟩ hβ_mem).mp
      (by rw [hcosβ]; exact hc1R)
  have hδ2_ge : β ≤ δ₂ :=
    (Real.strictAntiOn_cos.le_iff_ge ⟨hδ2.1.le, hδ2.2.le.trans hL_le⟩ hβ_mem).mp
      (by rw [hcosβ]; exact hc2L)
  have hδ2R_ge : β ≤ L - δ₂ :=
    (Real.strictAntiOn_cos.le_iff_ge ⟨sub_nonneg.mpr hδ2.2.le, by linarith [hδ2.1, hL_le]⟩ hβ_mem).mp
      (by rw [hcosβ]; exact hc2R)
  have hsep : γ ≤ |δ₂ - δ₁| := by
    have habs_mem : |δ₂ - δ₁| ∈ Set.Icc 0 Real.pi :=
      ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [hδ1.2, hδ2.1, hL_le], by linarith [hδ1.1, hδ2.2, hL_le]⟩⟩
    refine (Real.strictAntiOn_cos.le_iff_ge habs_mem hγ_mem).mp ?_
    rcases le_total δ₁ δ₂ with h12 | h21
    · rw [abs_of_nonneg (sub_nonneg.mpr h12), hcosγ]; exact hdiff
    · rw [abs_of_neg (sub_neg.mpr (lt_of_le_of_ne h21 (by
        intro heq; rw [heq, sub_self, Real.cos_zero] at hdiff; norm_num at hdiff))),
        Real.cos_neg, hcosγ]
      exact hdiff
  rcases le_total δ₁ δ₂ with h12 | h21
  · rw [abs_of_nonneg (sub_nonneg.mpr h12)] at hsep
    linarith only [hsep, hδ1_ge, hδ2R_ge, hβ_ge, hγ_gt, hL_le]
  · rw [abs_of_nonpos (sub_nonpos.mpr h21), neg_sub] at hsep
    linarith only [hsep, hδ2_ge, hδ1R_ge, hβ_ge, hγ_gt, hL_le]

private lemma term1_ge {R : ℝ} (hR_lo : 4 / 9 ≤ R) (hR_hi : R ≤ 2 / 3) :
    Real.sqrt (2 / 3) - 2 * Real.sqrt (1 / 3) ≤ Real.sqrt R - 2 * Real.sqrt (R - 1 / 3) := by
  let a := Real.sqrt (2 / 3)
  let b := Real.sqrt R
  let c := Real.sqrt (1 / 3)
  let d := Real.sqrt (R - 1 / 3)
  have ha2 : a ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hb2 : b ^ 2 = R := Real.sq_sqrt (by linarith)
  have hc2 : c ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  have hd2 : d ^ 2 = R - 1 / 3 := Real.sq_sqrt (by linarith)
  have hcd_le : c + d ≤ a + b := by
    have hca : c ≤ a := Real.sqrt_le_sqrt (by norm_num)
    have hdb : d ≤ b := Real.sqrt_le_sqrt (by linarith)
    linarith
  have hsum_pos : 0 < c + d := by
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by norm_num)
    have hd_pos : 0 < d := Real.sqrt_pos.mpr (by linarith)
    linarith
  have hab_diff : (a - b) * (a + b) = 2 / 3 - R := by nlinarith [ha2, hb2]
  have hcd_diff : (c - d) * (c + d) = 2 / 3 - R := by nlinarith [hc2, hd2]
  have ha_ge : b ≤ a := Real.sqrt_le_sqrt hR_hi
  have hle_cd : a - b ≤ c - d := by
    have h1 : (a - b) * (c + d) ≤ (a - b) * (a + b) :=
      mul_le_mul_of_nonneg_left hcd_le (sub_nonneg.mpr ha_ge)
    have h2 : (a - b) * (c + d) ≤ (c - d) * (c + d) := by linarith
    exact le_of_mul_le_mul_right h2 hsum_pos
  have hc_ge : d ≤ c := Real.sqrt_le_sqrt (by linarith)
  linarith

private lemma term2_le {R : ℝ} (hR_lo : 4 / 9 ≤ R) :
    Real.sqrt (R - 1 / 3) / R ≤ Real.sqrt (1 / 3) / (2 / 3) := by
  have hR_pos : 0 < R := by linarith
  have hsq : (Real.sqrt (R - 1 / 3) / R) ^ 2 ≤ (Real.sqrt (1 / 3) / (2 / 3)) ^ 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt (by linarith)]
    have hs13 : Real.sqrt (1 / 3 : ℝ) ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
    rw [hs13]
    have hsub : 0 ≤ (1 / 3 : ℝ) / (2 / 3) ^ 2 - (R - 1 / 3) / R ^ 2 := by
      have hid : (1 / 3 : ℝ) / (2 / 3) ^ 2 - (R - 1 / 3) / R ^ 2 =
          (3 * R - 2) ^ 2 / (12 * R ^ 2) := by field_simp [hR_pos.ne']; ring
      rw [hid]
      positivity
    linarith only [hsub]
  have h1 : 0 ≤ Real.sqrt (R - 1 / 3) / R := div_nonneg (Real.sqrt_nonneg _) hR_pos.le
  have h2 : 0 ≤ Real.sqrt (1 / 3) / (2 / 3) := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  nlinarith [hsq, h1, h2]

private lemma term3_ge {R : ℝ} (hR_lo : 4 / 9 ≤ R) (hR_hi : R ≤ 2 / 3) :
    Real.sqrt (5 / 3) / (2 / 3) ≤ Real.sqrt (3 * R - 1 / 3) / R := by
  have hR_pos : 0 < R := by linarith
  have hsq : (Real.sqrt (5 / 3) / (2 / 3)) ^ 2 ≤ (Real.sqrt (3 * R - 1 / 3) / R) ^ 2 := by
    have hsqL : (Real.sqrt (5 / 3) / (2 / 3)) ^ 2 = (5 / 3 : ℝ) / (2 / 3) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
    have hsqR : (Real.sqrt (3 * R - 1 / 3) / R) ^ 2 = (3 * R - 1 / 3) / R ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by linarith)]
    rw [hsqL, hsqR]
    have hdiff : 0 ≤ (3 * R - 1 / 3) / R ^ 2 - (5 / 3 : ℝ) / (2 / 3) ^ 2 := by
      have hid : (3 * R - 1 / 3) / R ^ 2 - (5 / 3 : ℝ) / (2 / 3) ^ 2 =
          3 * (2 / 3 - R) * (5 * R - 2 / 3) / (4 * R ^ 2) := by
        field_simp [hR_pos.ne']; ring
      rw [hid]
      exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith))
        (by positivity)
    linarith
  have h1 : 0 ≤ Real.sqrt (5 / 3) / (2 / 3) := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  have h2 : 0 ≤ Real.sqrt (3 * R - 1 / 3) / R := div_nonneg (Real.sqrt_nonneg _) hR_pos.le
  nlinarith [hsq, h1, h2]

private lemma g_midpoint_nonpos {R m : ℝ} (hR_lo : 4 / 9 ≤ R)
    (hm_lo : 2 * Real.pi / 3 ≤ m) (hm_hi : m ≤ Real.pi) :
    (2 * Real.sqrt R + 1 / (3 * Real.sqrt R)) * Real.cos m +
      (Real.sqrt (9 * R - 1) / (3 * Real.sqrt R)) * Real.sin m ≤ 0 := by
  let r := Real.sqrt R
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr_sq : r ^ 2 = R := Real.sq_sqrt (by linarith)
  have hA_pos : 0 < 2 * r + 1 / (3 * r) := by positivity
  have hB_nn : 0 ≤ Real.sqrt (9 * R - 1) / (3 * r) := by positivity
  have hm_mem : m ∈ Set.Icc (Real.pi / 2) Real.pi := ⟨by linarith [Real.pi_pos], hm_hi⟩
  have h23_mem : 2 * Real.pi / 3 ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hcos_le : Real.cos m ≤ -(1 / 2 : ℝ) := by
    rw [← cos_two_pi_div_three]
    exact (Real.strictAntiOn_cos.le_iff_ge ⟨by linarith [Real.pi_pos], hm_hi⟩ h23_mem).mpr hm_lo
  have hsin_le : Real.sin m ≤ Real.sqrt 3 / 2 := by
    rw [← sin_two_pi_div_three, ← cos_sub_pi_div_two m, ← cos_sub_pi_div_two (2 * Real.pi / 3)]
    have hm' : m - Real.pi / 2 ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have h23' : 2 * Real.pi / 3 - Real.pi / 2 ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    exact (Real.strictAntiOn_cos.le_iff_ge hm' h23').mpr (by linarith)
  have hcomb : (2 * r + 1 / (3 * r)) * Real.cos m +
      (Real.sqrt (9 * R - 1) / (3 * r)) * Real.sin m ≤
      (-(2 * r + 1 / (3 * r)) + (Real.sqrt (9 * R - 1) / (3 * r)) * Real.sqrt 3) / 2 := by
    nlinarith [hA_pos, hB_nn, hcos_le, hsin_le]
  have hneg : Real.sqrt (9 * R - 1) * Real.sqrt 3 ≤ 6 * R + 1 := by
    have hsq : (Real.sqrt (9 * R - 1) * Real.sqrt 3) ^ 2 ≤ (6 * R + 1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by norm_num)]
      nlinarith [sq_nonneg (6 * R - 5 / 4)]
    nlinarith [Real.sqrt_nonneg (9 * R - 1), Real.sqrt_nonneg 3]
  have hnum_le : -(2 * r + 1 / (3 * r)) + (Real.sqrt (9 * R - 1) / (3 * r)) * Real.sqrt 3 ≤ 0 := by
    have hid : -(2 * r + 1 / (3 * r)) + (Real.sqrt (9 * R - 1) / (3 * r)) * Real.sqrt 3 =
        (Real.sqrt (9 * R - 1) * Real.sqrt 3 - (6 * R + 1)) / (3 * r) := by
      field_simp [hr_pos.ne']
      rw [hr_sq]
      ring
    rw [hid]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  linarith

private lemma arccos_nonpos_ge_pi_div_two {c : ℝ} (hc1 : -1 ≤ c) (hc0 : c ≤ 0) :
    Real.arccos c ∈ Set.Icc (Real.pi / 2) Real.pi := by
  refine ⟨?_, Real.arccos_le_pi _⟩
  have hpi2 : Real.pi / 2 ∈ Set.Icc 0 Real.pi := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hc_mem : Real.arccos c ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  refine (Real.strictAntiOn_cos.le_iff_ge hc_mem hpi2).mp ?_
  rw [Real.cos_arccos hc1 (hc0.trans (by norm_num)), Real.cos_pi_div_two]
  exact hc0

private lemma arccos_nonneg_le_pi_div_two {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Real.arccos c ∈ Set.Icc 0 (Real.pi / 2) := by
  refine ⟨Real.arccos_nonneg _, ?_⟩
  have hpi2 : Real.pi / 2 ∈ Set.Icc 0 Real.pi := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hc_mem : Real.arccos c ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  refine (Real.strictAntiOn_cos.le_iff_ge hpi2 hc_mem).mp ?_
  rw [Real.cos_arccos (by linarith) hc1, Real.cos_pi_div_two]
  exact hc0

private lemma eq_sqrt_of_sq_eq {x y : ℝ} (hx : 0 ≤ x) (hsq : x ^ 2 = y) : x = Real.sqrt y := by
  rw [← hsq, Real.sqrt_sq hx]

private lemma cos_half_eval {R α : ℝ} (_hR_pos : 0 < R) (_hR_hi : 1 / 3 ≤ R)
    (hα_mem : α ∈ Set.Icc 0 Real.pi) (hcosα : Real.cos α = 1 - 2 / (3 * R)) :
    Real.cos (α / 2) = Real.sqrt (1 - 1 / (3 * R)) := by
  have hc2 := Real.cos_two_mul (α / 2)
  rw [show 2 * (α / 2) = α by ring, hcosα] at hc2
  have h2eq : 2 / (3 * R) = 2 * (1 / (3 * R)) := by ring
  have hsq : Real.cos (α / 2) ^ 2 = 1 - 1 / (3 * R) := by linarith only [hc2, h2eq]
  have hnn : 0 ≤ Real.cos (α / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hα_mem.1, Real.pi_pos], by linarith [hα_mem.2]⟩
  exact eq_sqrt_of_sq_eq hnn hsq

private lemma sin_half_eval {R α : ℝ} (hR_pos : 0 < R) (hR_hi : 1 / 3 ≤ R)
    (hα_mem : α ∈ Set.Icc 0 Real.pi) (hcosα : Real.cos α = 1 - 2 / (3 * R)) :
    Real.sin (α / 2) = Real.sqrt (1 / (3 * R)) := by
  have hsc := Real.sin_sq_add_cos_sq (α / 2)
  have hch := cos_half_eval hR_pos hR_hi hα_mem hcosα
  have hrhs : 0 ≤ 1 - 1 / (3 * R) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have hsq : Real.sin (α / 2) ^ 2 = 1 / (3 * R) := by
    have hc2 : Real.cos (α / 2) ^ 2 = 1 - 1 / (3 * R) := by
      rw [hch, Real.sq_sqrt hrhs]
    linarith only [hsc, hc2]
  have hnn : 0 ≤ Real.sin (α / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hα_mem.1]) (by linarith [hα_mem.2, Real.pi_pos])
  exact eq_sqrt_of_sq_eq hnn hsq

private lemma lower_of_projected {R φ₁ φ₂ ψ₁ ψ₂ α β : ℝ}
    (hR_lo : 4 / 9 ≤ R) (hR_hi : R ≤ 2 / 3)
    (hφ1_le : φ₁ ≤ Real.pi) (hφ2_le : φ₂ ≤ Real.pi)
    (hsum : φ₁ + φ₂ ≤ 2 * Real.pi - α)
    (hα_mem : α ∈ Set.Icc (Real.pi / 2) Real.pi)
    (hcosα : Real.cos α = 1 - 2 / (3 * R))
    (hβ_lo : 0 ≤ β) (hβ_hi : β ≤ Real.pi / 2)
    (hcosβ : Real.cos β = 1 / (3 * Real.sqrt R))
    (hψ1_lo : β ≤ ψ₁) (hψ1_hi : ψ₁ ≤ φ₁ - β)
    (hψ2_lo : β ≤ ψ₂) (hψ2_hi : ψ₂ ≤ φ₂ - β) :
    (2 * Real.sqrt 2 + Real.sqrt 5 - 5) / Real.sqrt 3 ≤
      2 * Real.sqrt R * (1 + Real.cos φ₁ + Real.cos φ₂) + Real.cos ψ₁ + Real.cos ψ₂ := by
  let r := Real.sqrt R
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr_sq : r ^ 2 = R := Real.sq_sqrt (by linarith)
  have hr_ge : (2 : ℝ) / 3 ≤ r := Real.le_sqrt_of_sq_le (by linarith)
  have hβ_ge : Real.pi / 3 ≤ β := by
    have hmem_pi : β ∈ Set.Icc 0 Real.pi := ⟨hβ_lo, by linarith [Real.pi_pos]⟩
    have hmem3 : Real.pi / 3 ∈ Set.Icc 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
    refine (Real.strictAntiOn_cos.le_iff_ge hmem_pi hmem3).mp ?_
    rw [hcosβ, Real.cos_pi_div_three, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hφ1_ge : 2 * Real.pi / 3 ≤ φ₁ := by linarith [hψ1_lo, hψ1_hi, hβ_ge]
  have hφ2_ge : 2 * Real.pi / 3 ≤ φ₂ := by linarith [hψ2_lo, hψ2_hi, hβ_ge]
  have hcos_ψ1 : Real.cos (φ₁ - β) ≤ Real.cos ψ₁ :=
    (Real.strictAntiOn_cos.le_iff_ge ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩).mpr hψ1_hi
  have hcos_ψ2 : Real.cos (φ₂ - β) ≤ Real.cos ψ₂ :=
    (Real.strictAntiOn_cos.le_iff_ge ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩).mpr hψ2_hi
  have hsinβ : Real.sin β = Real.sqrt (9 * R - 1) / (3 * r) := by
    have hnn : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi hβ_lo (by linarith [Real.pi_pos])
    have hsq : Real.sin β ^ 2 = (Real.sqrt (9 * R - 1) / (3 * r)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by linarith), mul_pow, show (3 : ℝ) ^ 2 = 9 by norm_num, hr_sq]
      have hsc := Real.sin_sq_add_cos_sq β
      rw [hcosβ, div_pow, mul_pow, hr_sq] at hsc
      field_simp [show (0 : ℝ) < R by linarith] at hsc ⊢
      linarith
    nlinarith [hnn, show 0 ≤ Real.sqrt (9 * R - 1) / (3 * r) by positivity]
  let A := 2 * r + 1 / (3 * r)
  let B := Real.sqrt (9 * R - 1) / (3 * r)
  let g : ℝ → ℝ := fun φ => A * Real.cos φ + B * Real.sin φ
  have hg_eq : ∀ φ, 2 * r * Real.cos φ + Real.cos (φ - β) = g φ := by
    intro φ
    dsimp [g, A, B]
    rw [Real.cos_sub, hcosβ, hsinβ]
    ring
  let m := (φ₁ + φ₂) / 2
  let d := (φ₁ - φ₂) / 2
  have hsum_g : g φ₁ + g φ₂ = 2 * Real.cos d * g m := by
    dsimp [g]
    have hc12 : Real.cos φ₁ + Real.cos φ₂ = 2 * Real.cos m * Real.cos d := by
      have h1 : φ₁ = m + d := by dsimp [m, d]; ring
      have h2 : φ₂ = m - d := by dsimp [m, d]; ring
      rw [h1, h2, Real.cos_add, Real.cos_sub]
      ring
    have hs12 : Real.sin φ₁ + Real.sin φ₂ = 2 * Real.sin m * Real.cos d := by
      have h1 : φ₁ = m + d := by dsimp [m, d]; ring
      have h2 : φ₂ = m - d := by dsimp [m, d]; ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]
      ring
    rw [show A * Real.cos φ₁ + B * Real.sin φ₁ + (A * Real.cos φ₂ + B * Real.sin φ₂) =
      A * (Real.cos φ₁ + Real.cos φ₂) + B * (Real.sin φ₁ + Real.sin φ₂) by ring, hc12, hs12]
    ring
  have hm_lo : 2 * Real.pi / 3 ≤ m := by dsimp [m]; linarith
  have hm_hi : m ≤ Real.pi - α / 2 := by dsimp [m]; linarith
  have hm_le_pi : m ≤ Real.pi := by linarith [hα_mem.1, hm_hi]
  have hd_mem : d ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by dsimp [d]; linarith [Real.pi_pos], by dsimp [d]; linarith [Real.pi_pos]⟩
  have hcosd_nn : 0 ≤ Real.cos d := Real.cos_nonneg_of_mem_Icc hd_mem
  have hcosd_le : Real.cos d ≤ 1 := Real.cos_le_one d
  have hgm_nonpos : g m ≤ 0 := g_midpoint_nonpos hR_lo hm_lo hm_le_pi
  have hgm_ge : g (Real.pi - α / 2) ≤ g m := by
    have hpi_α_mem : Real.pi - α / 2 ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith [hα_mem.2], by linarith [hα_mem.1]⟩
    have hm_mem0 : m ∈ Set.Icc 0 Real.pi := ⟨by linarith [Real.pi_pos], hm_le_pi⟩
    have hcos_ge : Real.cos (Real.pi - α / 2) ≤ Real.cos m :=
      (Real.strictAntiOn_cos.le_iff_ge hpi_α_mem hm_mem0).mpr hm_hi
    have hsin_ge : Real.sin (Real.pi - α / 2) ≤ Real.sin m := by
      rw [← cos_sub_pi_div_two (Real.pi - α / 2), ← cos_sub_pi_div_two m]
      have h1 : Real.pi - α / 2 - Real.pi / 2 ∈ Set.Icc 0 Real.pi :=
        ⟨by linarith [hα_mem.2], by linarith [hα_mem.1]⟩
      have h2 : m - Real.pi / 2 ∈ Set.Icc 0 Real.pi :=
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      exact (Real.strictAntiOn_cos.le_iff_ge h1 h2).mpr (by linarith)
    dsimp [g]
    have hA_nn : 0 ≤ A := by dsimp [A]; positivity
    have hB_nn : 0 ≤ B := by dsimp [B]; positivity
    nlinarith only [hA_nn, hB_nn, hcos_ge, hsin_ge]
  have hg_pair_ge : 2 * g (Real.pi - α / 2) ≤ g φ₁ + g φ₂ := by
    rw [hsum_g]
    have hprod : 0 ≤ 2 * (1 - Real.cos d) * (-g m) :=
      mul_nonneg (by linarith only [hcosd_le]) (by linarith only [hgm_nonpos])
    have h1 : 2 * g m ≤ 2 * Real.cos d * g m := by linarith only [hprod]
    linarith only [h1, hgm_ge]
  have hcos_half : Real.cos (α / 2) = Real.sqrt (1 - 1 / (3 * R)) :=
    cos_half_eval (by linarith only [hR_lo]) (by linarith only [hR_lo])
      ⟨by linarith only [hα_mem.1, Real.pi_pos], hα_mem.2⟩ hcosα
  have hsin_half : Real.sin (α / 2) = Real.sqrt (1 / (3 * R)) :=
    sin_half_eval (by linarith only [hR_lo]) (by linarith only [hR_lo])
      ⟨by linarith only [hα_mem.1, Real.pi_pos], hα_mem.2⟩ hcosα
  have hg_eval : r + g (Real.pi - α / 2) =
      Real.sqrt R - 2 * Real.sqrt (R - 1 / 3) - Real.sqrt (R - 1 / 3) / (3 * R) +
        Real.sqrt (3 * R - 1 / 3) / (3 * R) := by
    dsimp [g, A, B]
    rw [cos_pi_sub, sin_pi_sub, hcos_half, hsin_half]
    have hR_pos : 0 < R := by linarith only [hR_lo]
    have hp1 : r * Real.sqrt (1 - 1 / (3 * R)) = Real.sqrt (R - 1 / 3) := by
      have hsq : (r * Real.sqrt (1 - 1 / (3 * R))) ^ 2 = R - 1 / 3 := by
        rw [mul_pow, hr_sq, Real.sq_sqrt (by rw [sub_nonneg, div_le_one (by positivity)]; linarith only [hR_lo])]
        field_simp [hR_pos.ne']
      exact eq_sqrt_of_sq_eq (mul_nonneg hr_pos.le (Real.sqrt_nonneg _)) hsq
    have hp2 : Real.sqrt (1 - 1 / (3 * R)) / (3 * r) = Real.sqrt (R - 1 / 3) / (3 * R) := by
      calc Real.sqrt (1 - 1 / (3 * R)) / (3 * r)
          = (r * Real.sqrt (1 - 1 / (3 * R))) / (3 * r ^ 2) := by
            field_simp [hr_pos.ne']
        _ = Real.sqrt (R - 1 / 3) / (3 * R) := by rw [hp1, hr_sq]
    have hp3 : Real.sqrt (9 * R - 1) / (3 * r) * Real.sqrt (1 / (3 * R)) =
        Real.sqrt (3 * R - 1 / 3) / (3 * R) := by
      have hnum : Real.sqrt (9 * R - 1) * Real.sqrt (1 / (3 * R)) * r = Real.sqrt (3 * R - 1 / 3) := by
        have hsq : (Real.sqrt (9 * R - 1) * Real.sqrt (1 / (3 * R)) * r) ^ 2 = 3 * R - 1 / 3 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith only [hR_lo]),
            Real.sq_sqrt (by positivity), hr_sq]
          field_simp [hR_pos.ne']
          ring
        exact eq_sqrt_of_sq_eq
          (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hr_pos.le) hsq
      calc Real.sqrt (9 * R - 1) / (3 * r) * Real.sqrt (1 / (3 * R))
          = (Real.sqrt (9 * R - 1) * Real.sqrt (1 / (3 * R)) * r) / (3 * r ^ 2) := by
            field_simp [hr_pos.ne']
        _ = Real.sqrt (3 * R - 1 / 3) / (3 * R) := by rw [hnum, hr_sq]
    rw [show r + ((2 * r + 1 / (3 * r)) * -Real.sqrt (1 - 1 / (3 * R)) +
        Real.sqrt (9 * R - 1) / (3 * r) * Real.sqrt (1 / (3 * R))) =
      r - 2 * (r * Real.sqrt (1 - 1 / (3 * R))) - Real.sqrt (1 - 1 / (3 * R)) / (3 * r) +
        Real.sqrt (9 * R - 1) / (3 * r) * Real.sqrt (1 / (3 * R)) by ring, hp1, hp2, hp3]
  have h1 := term1_ge hR_lo hR_hi
  have h2 := term2_le hR_lo
  have h3 := term3_ge hR_lo hR_hi
  have hs23 : Real.sqrt (2 / 3) = Real.sqrt 2 / Real.sqrt 3 := by
    rw [Real.sqrt_div (by norm_num)]
  have hs13 : Real.sqrt (1 / 3) = 1 / Real.sqrt 3 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  have hs53 : Real.sqrt (5 / 3) = Real.sqrt 5 / Real.sqrt 3 := by
    rw [Real.sqrt_div (by norm_num)]
  have htarget : 2 * (Real.sqrt (2 / 3) - 2 * Real.sqrt (1 / 3) - Real.sqrt (1 / 3) / (3 * (2 / 3)) +
      Real.sqrt (5 / 3) / (3 * (2 / 3))) = (2 * Real.sqrt 2 + Real.sqrt 5 - 5) / Real.sqrt 3 := by
    rw [hs23, hs13, hs53]
    ring
  have ht2' : Real.sqrt (R - 1 / 3) / (3 * R) ≤ Real.sqrt (1 / 3) / (3 * (2 / 3)) := by
    linarith only [show Real.sqrt (R - 1 / 3) / (3 * R) = (1 / 3) * (Real.sqrt (R - 1 / 3) / R) by ring,
      show Real.sqrt (1 / 3) / (3 * (2 / 3)) = (1 / 3) * (Real.sqrt (1 / 3) / (2 / 3)) by ring, h2]
  have ht3' : Real.sqrt (5 / 3) / (3 * (2 / 3)) ≤ Real.sqrt (3 * R - 1 / 3) / (3 * R) := by
    linarith only [show Real.sqrt (5 / 3) / (3 * (2 / 3)) = (1 / 3) * (Real.sqrt (5 / 3) / (2 / 3)) by ring,
      show Real.sqrt (3 * R - 1 / 3) / (3 * R) = (1 / 3) * (Real.sqrt (3 * R - 1 / 3) / R) by ring, h3]
  have hcomb_R : (2 * Real.sqrt 2 + Real.sqrt 5 - 5) / Real.sqrt 3 ≤ 2 * (r + g (Real.pi - α / 2)) := by
    rw [← htarget, hg_eval]
    linarith only [h1, ht2', ht3']
  have hmain_eq : 2 * r * (1 + Real.cos φ₁ + Real.cos φ₂) + Real.cos (φ₁ - β) + Real.cos (φ₂ - β) =
      2 * r + (g φ₁ + g φ₂) := by
    linarith only [hg_eq φ₁, hg_eq φ₂]
  linarith only [hcos_ψ1, hcos_ψ2, hg_pair_ge, hcomb_R, hmain_eq]

private lemma refl_inner {u x : E} (hu : ‖u‖ = 1) :
    ⟪reflection u x, u⟫ = -⟪x, u⟫ := by
  dsimp [reflection]
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
  ring

private lemma refl_invol {u x : E} (hu : ‖u‖ = 1) :
    reflection u (reflection u x) = x := by
  dsimp only [reflection]
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow]
  module

private lemma refl_eq_self_iff {u x : E} (hu : ‖u‖ = 1) :
    reflection u x = x ↔ ⟪x, u⟫ = 0 := by
  constructor
  · intro h
    have hi : ⟪reflection u x, u⟫ = ⟪x, u⟫ := congrArg (⟪·, u⟫) h
    rw [refl_inner hu] at hi
    linarith
  · intro h0
    dsimp [reflection]
    rw [h0, mul_zero, zero_smul, sub_zero]

private lemma empty_middle_bound {u e₀ w₀ v₀ v₁ q₀ q₁ q₂ : E}
    (_hf : OrthoFrame u e₀ w₀)
    {R r : ℝ} (hR_lo : 4 / 9 ≤ R) (hR_hi : R ≤ 2 / 3) (hr_eq : r = Real.sqrt R)
    (hq0_n : ‖q₀‖ = 1) (_hq0_u : ⟪q₀, u⟫ = 0)
    (_hq1_n : ‖q₁‖ = 1) (_hq1_u : ⟪q₁, u⟫ = 0)
    (_hq2_n : ‖q₂‖ = 1) (_hq2_u : ⟪q₂, u⟫ = 0)
    (_hv0_n : ‖v₀‖ = 1) (_hv0_u : ⟪v₀, u⟫ = 0)
    (_hv1_n : ‖v₁‖ = 1) (_hv1_u : ⟪v₁, u⟫ = 0)
    (hq_dot : ⟪q₁, q₂⟫ ≤ 1 - 2 / (3 * R))
    (hv0_0 : ⟪v₀, q₀⟫ ≤ 1 / (3 * r)) (hv0_1 : ⟪v₀, q₁⟫ ≤ 1 / (3 * r))
    (hv1_0 : ⟪v₁, q₀⟫ ≤ 1 / (3 * r)) (hv1_2 : ⟪v₁, q₂⟫ ≤ 1 / (3 * r))
    {φ₁ φ₂ ψ₁ ψ₂ g₁ : ℝ}
    (hφ1_le : φ₁ ≤ Real.pi) (hφ2_le : φ₂ ≤ Real.pi) (hg1_mem : g₁ ∈ Set.Icc 0 (2 * Real.pi))
    (hsum : φ₁ + φ₂ + g₁ = 2 * Real.pi)
    (hcos_g1 : Real.cos g₁ = ⟪q₁, q₂⟫)
    (hcos_φ1 : Real.cos φ₁ = ⟪q₁, q₀⟫) (hcos_φ2 : Real.cos φ₂ = ⟪q₂, q₀⟫)
    (hψ1_mem : ψ₁ ∈ Set.Ioo 0 φ₁) (hcos_ψ1 : Real.cos ψ₁ = ⟪v₀, q₀⟫)
    (hcos_φ1_ψ1 : Real.cos (φ₁ - ψ₁) = ⟪v₀, q₁⟫)
    (hψ2_mem : ψ₂ ∈ Set.Ioo 0 φ₂) (hcos_ψ2 : Real.cos ψ₂ = ⟪v₁, q₀⟫)
    (hcos_φ2_ψ2 : Real.cos (φ₂ - ψ₂) = ⟪v₁, q₂⟫) :
    (2 * Real.sqrt 2 + Real.sqrt 5 - 5) / Real.sqrt 3 ≤
      ‖v₀ + v₁ + (2 * r) • (q₀ + q₁ + q₂)‖ := by
  have hr_pos : 0 < r := by rw [hr_eq]; exact Real.sqrt_pos.mpr (by linarith)
  have hnorm_le := real_inner_le_norm (v₀ + v₁ + (2 * r) • (q₀ + q₁ + q₂)) q₀
  have hproj_eq : ⟪v₀ + v₁ + (2 * r) • (q₀ + q₁ + q₂), q₀⟫ =
      2 * r * (1 + Real.cos φ₁ + Real.cos φ₂) + Real.cos ψ₁ + Real.cos ψ₂ := by
    rw [inner_add_left, inner_add_left, real_inner_smul_left, inner_add_left, inner_add_left,
      real_inner_self_eq_norm_sq, hq0_n, one_pow, hcos_φ1, hcos_φ2, hcos_ψ1, hcos_ψ2]
    ring
  rw [hq0_n, mul_one] at hnorm_le
  have hcα_lo : -1 ≤ 1 - 2 / (3 * R) := by
    have : 2 / (3 * R) ≤ 3 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hcα_hi : 1 - 2 / (3 * R) ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ (by linarith)]; linarith
  let α := Real.arccos (1 - 2 / (3 * R))
  have hcosα : Real.cos α = 1 - 2 / (3 * R) := Real.cos_arccos hcα_lo (hcα_hi.trans (by norm_num))
  have hα_mem : α ∈ Set.Icc (Real.pi / 2) Real.pi := arccos_nonpos_ge_pi_div_two hcα_lo hcα_hi
  have hg1_bd := arc_ge_of_cos_le hg1_mem ⟨by linarith [hα_mem.1, Real.pi_pos], hα_mem.2⟩
    (by rw [hcos_g1, hcosα]; exact hq_dot)
  have hr_ge : (2 : ℝ) / 3 ≤ r := by rw [hr_eq]; exact Real.le_sqrt_of_sq_le (by linarith)
  have hcβ_lo : 0 ≤ 1 / (3 * r) := by positivity
  have hcβ_hi : 1 / (3 * r) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  let β := Real.arccos (1 / (3 * r))
  have hcosβ : Real.cos β = 1 / (3 * Real.sqrt R) := by
    rw [← hr_eq]; exact Real.cos_arccos (by linarith) (by linarith)
  have hβ_mem : β ∈ Set.Icc 0 (Real.pi / 2) :=
    arccos_nonneg_le_pi_div_two hcβ_lo (by linarith)
  have hβ_pi : β ≤ Real.pi := hβ_mem.2.trans (by linarith [Real.pi_pos])
  have hcosβ' : Real.cos β = 1 / (3 * r) := by rw [← hr_eq] at hcosβ; exact hcosβ
  have hψ1_lo : β ≤ ψ₁ :=
    (Real.strictAntiOn_cos.le_iff_ge ⟨hψ1_mem.1.le, hψ1_mem.2.le.trans hφ1_le⟩
      ⟨hβ_mem.1, hβ_pi⟩).mp (by rw [hcosβ', hcos_ψ1]; exact hv0_0)
  have hψ1_hi : ψ₁ ≤ φ₁ - β := by
    have := (Real.strictAntiOn_cos.le_iff_ge
      ⟨sub_nonneg.mpr hψ1_mem.2.le, by linarith [hψ1_mem.1, hφ1_le]⟩
      ⟨hβ_mem.1, hβ_pi⟩).mp (by rw [hcosβ', hcos_φ1_ψ1]; exact hv0_1)
    linarith
  have hψ2_lo : β ≤ ψ₂ :=
    (Real.strictAntiOn_cos.le_iff_ge ⟨hψ2_mem.1.le, hψ2_mem.2.le.trans hφ2_le⟩
      ⟨hβ_mem.1, hβ_pi⟩).mp (by rw [hcosβ', hcos_ψ2]; exact hv1_0)
  have hψ2_hi : ψ₂ ≤ φ₂ - β := by
    have := (Real.strictAntiOn_cos.le_iff_ge
      ⟨sub_nonneg.mpr hψ2_mem.2.le, by linarith [hψ2_mem.1, hφ2_le]⟩
      ⟨hβ_mem.1, hβ_pi⟩).mp (by rw [hcosβ', hcos_φ2_ψ2]; exact hv1_2)
    linarith
  have hlow := lower_of_projected hR_lo hR_hi hφ1_le hφ2_le (by linarith [hg1_bd.1])
    hα_mem hcosα hβ_mem.1 hβ_mem.2 hcosβ hψ1_lo hψ1_hi hψ2_lo hψ2_hi
  rw [← hr_eq] at hlow
  linarith [hlow, hnorm_le, hproj_eq]

end M817Work
open M817Work

theorem verifiedM817 : M817 := by
  intro X u hCfg hMir hFixed2 hEqui hMax
  rcases hCfg with ⟨hInj, hUnit⟩
  rcases hMir with ⟨hu_norm, hPres⟩
  rcases hEqui with ⟨h, hh_pos, hh_eq⟩
  have hMax_ne : ∀ {i j : Fin 8}, i ≠ j → ⟪X i, X j⟫ ≤ 1 / 3 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hMax i j hlt
    · rw [real_inner_comm]; exact hMax j i hgt
  have hσ_ex : ∀ i : Fin 8, ∃ j : Fin 8, X j = reflection u (X i) := by
    intro i
    have hmem : reflection u (X i) ∈ Set.range X := by
      rw [← hPres]
      exact ⟨X i, ⟨i, rfl⟩, rfl⟩
    exact hmem
  let σ : Fin 8 → Fin 8 := fun i => Classical.choose (hσ_ex i)
  have hσ_spec : ∀ i, X (σ i) = reflection u (X i) := fun i => Classical.choose_spec (hσ_ex i)
  have hσ_invol : ∀ i, σ (σ i) = i := fun i => hInj (by rw [hσ_spec, hσ_spec, refl_invol hu_norm])
  have hσ_inj : Function.Injective σ := fun i j hij => by
    have := congrArg σ hij
    rwa [hσ_invol, hσ_invol] at this
  have hσ_inner : ∀ i, ⟪X (σ i), u⟫ = -⟪X i, u⟫ := fun i => by
    rw [hσ_spec, refl_inner hu_norm]
  let I0 := Finset.univ.filter (fun i : Fin 8 => ⟪X i, u⟫ = 0)
  let Ip := Finset.univ.filter (fun i : Fin 8 => ⟪X i, u⟫ = h)
  let Im := Finset.univ.filter (fun i : Fin 8 => ⟪X i, u⟫ = -h)
  have hI0_set : fixed X u = X '' (I0 : Set (Fin 8)) := by
    ext x
    simp only [fixed, Set.mem_ofPred_eq, Set.mem_range, Set.mem_image, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_univ, true_and, I0]
    constructor
    · rintro ⟨⟨i, rfl⟩, hfix⟩
      exact ⟨i, (refl_eq_self_iff hu_norm).mp hfix, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, (refl_eq_self_iff hu_norm).mpr hi⟩
  have hI0_card : I0.card = 2 := by
    have hnc := congrArg Set.ncard hI0_set
    rw [hFixed2, Set.ncard_image_of_injective _ hInj, Set.ncard_coe_finset] at hnc
    exact hnc.symm
  have hσ_img : Ip.image σ = Im := by
    ext j
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Ip, Im]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [hσ_inner, hi]
    · intro hj
      refine ⟨σ j, ?_, hσ_invol j⟩
      rw [hσ_inner, hj, neg_neg]
  have hIp_eq_Im : Ip.card = Im.card := by
    rw [← hσ_img, Finset.card_image_of_injective _ hσ_inj]
  have hd0p : Disjoint I0 Ip := Finset.disjoint_filter.mpr fun i _ h0 hp => by linarith
  have hd0m : Disjoint I0 Im := Finset.disjoint_filter.mpr fun i _ h0 hm => by linarith
  have hdpm : Disjoint Ip Im := Finset.disjoint_filter.mpr fun i _ hp hm => by linarith
  have hunion : I0 ∪ Ip ∪ Im = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, I0, Ip, Im]
    rcases hh_eq i with h0 | habs
    · exact Or.inl (Or.inl h0)
    · rcases abs_eq hh_pos.le |>.mp habs with hp | hm
      · exact Or.inl (Or.inr hp)
      · exact Or.inr hm
  have hcard_sum : I0.card + Ip.card + Im.card = 8 := by
    rw [← Finset.card_union_of_disjoint hd0p, ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd0m, hdpm⟩),
      hunion, Finset.card_univ, Fintype.card_fin]
  have hIp_card : Ip.card = 3 := by omega
  obtain ⟨f₀, f₁, hf_ne, hI0_eq⟩ := Finset.card_eq_two.mp hI0_card
  obtain ⟨a₀, a₁, a₂, ha01, ha02, ha12, hIp_eq⟩ := Finset.card_eq_three.mp hIp_card
  have hf_mem : ∀ f ∈ ({f₀, f₁} : Finset (Fin 8)), ⟪X f, u⟫ = 0 := fun f hf => by
    have : f ∈ I0 := by rw [hI0_eq]; exact hf
    exact (Finset.mem_filter.mp this).2
  have hf0_u : ⟪X f₀, u⟫ = 0 := hf_mem f₀ (by simp)
  have hf1_u : ⟪X f₁, u⟫ = 0 := hf_mem f₁ (by simp)
  have ha_mem : ∀ a ∈ ({a₀, a₁, a₂} : Finset (Fin 8)), ⟪X a, u⟫ = h := fun a ha => by
    have : a ∈ Ip := by rw [hIp_eq]; exact ha
    exact (Finset.mem_filter.mp this).2
  have ha0_u : ⟪X a₀, u⟫ = h := ha_mem a₀ (by simp)
  have ha1_u : ⟪X a₁, u⟫ = h := ha_mem a₁ (by simp)
  have ha2_u : ⟪X a₂, u⟫ = h := ha_mem a₂ (by simp)
  let R : ℝ := 1 - h ^ 2
  let w : Fin 3 → E := ![X a₀ - h • u, X a₁ - h • u, X a₂ - h • u]
  have hw_u : ∀ k : Fin 3, ⟪w k, u⟫ = 0 := fun k => by
    fin_cases k <;>
      (dsimp [w]; rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm,
        one_pow, mul_one])
    · rw [ha0_u, sub_self]
    · rw [ha1_u, sub_self]
    · rw [ha2_u, sub_self]
  have hw_sq : ∀ k : Fin 3, ‖w k‖ ^ 2 = R := by
    have hsub : ∀ {x : E}, ‖x‖ = 1 → ⟪x, u⟫ = h → ‖x - h • u‖ ^ 2 = R := by
      intro x hx hxu
      have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
      have hxx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
      have hux : ⟪u, x⟫ = h := by rw [real_inner_comm, hxu]
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        hxu, hux, hxx, huu]
      dsimp [R]; ring
    intro k
    fin_cases k <;> dsimp [w]
    · exact hsub (hUnit a₀) ha0_u
    · exact hsub (hUnit a₁) ha1_u
    · exact hsub (hUnit a₂) ha2_u
  have hR_pos : 0 < R := by
    by_contra hle
    push Not at hle
    have hR0_nn : 0 ≤ R := by rw [← hw_sq 0]; exact sq_nonneg _
    have hR0 : R = 0 := le_antisymm hle hR0_nn
    have hw0 : w 0 = 0 := by rw [← norm_eq_zero, ← sq_eq_zero_iff, hw_sq 0, hR0]
    have hw1 : w 1 = 0 := by rw [← norm_eq_zero, ← sq_eq_zero_iff, hw_sq 1, hR0]
    have hx01 : X a₀ = X a₁ := by
      have h0 : X a₀ - h • u = 0 := hw0
      have h1 : X a₁ - h • u = 0 := hw1
      rw [sub_eq_zero.mp h0, sub_eq_zero.mp h1]
    exact ha01 (hInj hx01)
  let r : ℝ := Real.sqrt R
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hR_pos
  have hr_sq : r ^ 2 = R := Real.sq_sqrt hR_pos.le
  let wh : Fin 3 → E := fun k => r⁻¹ • w k
  have hwh_norm : ∀ k, ‖wh k‖ = 1 := fun k => by
    dsimp [wh]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
    have hsq : ‖w k‖ ^ 2 = r ^ 2 := by rw [hw_sq, hr_sq]
    have hnw : ‖w k‖ = r := by nlinarith [norm_nonneg (w k), hr_pos]
    rw [hnw, inv_mul_cancel₀ hr_pos.ne']
  have hwh_u : ∀ k, ⟪wh k, u⟫ = 0 := fun k => by
    dsimp [wh]; rw [real_inner_smul_left, hw_u, mul_zero]
  have ha_pair_ne : ∀ a ∈ Ip, a ≠ σ a := fun a ha hfix => by
    have ha_u : ⟪X a, u⟫ = h := (Finset.mem_filter.mp ha).2
    have hi : ⟪X (σ a), u⟫ = -h := by rw [hσ_inner, ha_u]
    have hfix' : σ a = a := hfix.symm
    rw [hfix', ha_u] at hi
    linarith
  have ha0_pair_ne : a₀ ≠ σ a₀ := ha_pair_ne a₀ (by rw [hIp_eq]; simp)
  have hR_hi : R ≤ 2 / 3 := by
    have hle := hMax_ne ha0_pair_ne
    have href : X (σ a₀) = w 0 - h • u := by
      dsimp [w]; rw [hσ_spec, reflection, ha0_u]; module
    have hx0 : X a₀ = w 0 + h • u := by dsimp [w]; module
    rw [hx0, href] at hle
    have hdot : ⟪w 0 + h • u, w 0 - h • u⟫ = 2 * R - 1 := by
      have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
      have hww : ⟪w 0, w 0⟫ = R := by rw [real_inner_self_eq_norm_sq, hw_sq 0]
      have huw : ⟪u, w 0⟫ = 0 := by rw [real_inner_comm]; exact hw_u 0
      rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, hw_u 0, huw, hww, huu]
      dsimp [R]; ring
    rw [hdot] at hle
    linarith
  have hwh_dot : ∀ {k l : Fin 3}, k ≠ l → ⟪wh k, wh l⟫ ≤ 1 - 2 / (3 * R) := by
    have ha_distinct : ∀ k l : Fin 3, k ≠ l →
        (![a₀, a₁, a₂] k) ≠ (![a₀, a₁, a₂] l) := fun k l hkl => by
      fin_cases k <;> fin_cases l <;>
        first | exact absurd rfl hkl | exact ha01 | exact ha02 | exact ha12 |
          exact ha01.symm | exact ha02.symm | exact ha12.symm
    intro k l hkl
    have hmax_kl := hMax_ne (ha_distinct k l hkl)
    have hxk : X (![a₀, a₁, a₂] k) = r • wh k + h • u := by
      fin_cases k <;> (dsimp [wh, w]; rw [smul_inv_smul₀ hr_pos.ne']; module)
    have hxl : X (![a₀, a₁, a₂] l) = r • wh l + h • u := by
      fin_cases l <;> (dsimp [wh, w]; rw [smul_inv_smul₀ hr_pos.ne']; module)
    rw [hxk, hxl] at hmax_kl
    have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
    have hlu : ⟪u, wh l⟫ = 0 := by rw [real_inner_comm]; exact hwh_u l
    have hdot : ⟪r • wh k + h • u, r • wh l + h • u⟫ = R * ⟪wh k, wh l⟫ + (1 - R) := by
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hwh_u k, hlu, huu]
      have hr2 : r * r = R := by rw [← sq, hr_sq]
      calc r * (r * ⟪wh k, wh l⟫) + r * (h * 0) + (h * (r * 0) + h * (h * 1))
          = (r * r) * ⟪wh k, wh l⟫ + h ^ 2 := by ring
        _ = R * ⟪wh k, wh l⟫ + (1 - R) := by rw [hr2]; dsimp [R]; ring
    rw [hdot] at hmax_kl
    rw [le_sub_iff_add_le, ← mul_le_mul_iff_of_pos_left hR_pos, mul_one]
    calc R * (⟪wh k, wh l⟫ + 2 / (3 * R))
        = R * ⟪wh k, wh l⟫ + 2 / 3 := by field_simp [hR_pos.ne']
      _ ≤ R := by linarith
  have hR_lo : 4 / 9 ≤ R := by
    have hnn : 0 ≤ ‖wh 0 + wh 1 + wh 2‖ ^ 2 := sq_nonneg _
    rw [← real_inner_self_eq_norm_sq] at hnn
    have h00 : ⟪wh 0, wh 0⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hwh_norm 0, one_pow]
    have h11 : ⟪wh 1, wh 1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hwh_norm 1, one_pow]
    have h22 : ⟪wh 2, wh 2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hwh_norm 2, one_pow]
    have hexp : ⟪wh 0 + wh 1 + wh 2, wh 0 + wh 1 + wh 2⟫ =
        3 + 2 * (⟪wh 0, wh 1⟫ + ⟪wh 0, wh 2⟫ + ⟪wh 1, wh 2⟫) := by
      simp only [inner_add_left, inner_add_right]
      rw [h00, h11, h22, real_inner_comm (wh 1) (wh 0), real_inner_comm (wh 2) (wh 0),
        real_inner_comm (wh 2) (wh 1)]
      ring
    rw [hexp] at hnn
    have h01 := hwh_dot (by decide : (0 : Fin 3) ≠ 1)
    have h02 := hwh_dot (by decide : (0 : Fin 3) ≠ 2)
    have h12 := hwh_dot (by decide : (1 : Fin 3) ≠ 2)
    have hle : (0 : ℝ) ≤ 3 + 6 * (1 - 2 / (3 * R)) := by linarith
    have hid : 3 + 6 * (1 - 2 / (3 * R)) = 9 - 4 / R := by field_simp [hR_pos.ne']; ring
    rw [hid, sub_nonneg, div_le_iff₀ hR_pos] at hle
    linarith
  let v₀ := X f₀
  let v₁ := X f₁
  have hv0_n : ‖v₀‖ = 1 := hUnit f₀
  have hv1_n : ‖v₁‖ = 1 := hUnit f₁
  have hv_dot : ⟪v₀, v₁⟫ ≤ 1 / 3 := hMax_ne hf_ne
  have hv_wh : ∀ (f : Fin 8) (hf_mem_I0 : f ∈ I0) (k : Fin 3), ⟪X f, wh k⟫ ≤ 1 / (3 * r) := by
    intro f hfi k
    have hfa_ne : f ≠ ![a₀, a₁, a₂] k := by
      intro heq
      have hfu : ⟪X f, u⟫ = 0 := (Finset.mem_filter.mp hfi).2
      have hau : ⟪X (![a₀, a₁, a₂] k), u⟫ = h := by
        fin_cases k <;> simp [ha0_u, ha1_u, ha2_u]
      rw [heq, hau] at hfu
      linarith
    have hle := hMax_ne hfa_ne
    have hxk : X (![a₀, a₁, a₂] k) = r • wh k + h • u := by
      fin_cases k <;> (dsimp [wh, w]; rw [smul_inv_smul₀ hr_pos.ne']; module)
    have hfu : ⟪X f, u⟫ = 0 := (Finset.mem_filter.mp hfi).2
    rw [hxk] at hle
    simp only [inner_add_right, real_inner_smul_right, hfu, mul_zero, add_zero] at hle
    rw [le_div_iff₀ (by positivity), show ⟪X f, wh k⟫ * (3 * r) = 3 * (r * ⟪X f, wh k⟫) by ring]
    linarith only [hle]
  have hsum_eq : ∑ i : Fin 8, X i = v₀ + v₁ + (2 * r) • (wh 0 + wh 1 + wh 2) := by
    have hI0_sum : ∑ i ∈ I0, X i = v₀ + v₁ := by
      rw [hI0_eq, Finset.sum_pair hf_ne]
    have hIp_sum : ∑ i ∈ Ip, (X i + X (σ i)) = (2 * r) • (wh 0 + wh 1 + wh 2) := by
      have hpair : ∀ i ∈ Ip, X i + X (σ i) = (2 : ℝ) • (X i - h • u) := fun i hi => by
        have hiu : ⟪X i, u⟫ = h := (Finset.mem_filter.mp hi).2
        rw [hσ_spec, reflection, hiu]
        module
      rw [Finset.sum_congr rfl hpair, hIp_eq, Finset.sum_insert (by simp [ha01, ha02]),
        Finset.sum_pair ha12]
      have hw0 : X a₀ - h • u = r • wh 0 := by dsimp [wh, w]; rw [smul_inv_smul₀ hr_pos.ne']
      have hw1 : X a₁ - h • u = r • wh 1 := by dsimp [wh, w]; rw [smul_inv_smul₀ hr_pos.ne']
      have hw2 : X a₂ - h • u = r • wh 2 := by dsimp [wh, w]; rw [smul_inv_smul₀ hr_pos.ne']
      rw [hw0, hw1, hw2]
      module
    have hpart : ∑ i : Fin 8, X i = ∑ i ∈ I0, X i + (∑ i ∈ Ip, X i + ∑ i ∈ Im, X i) := by
      rw [← hunion, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd0m, hdpm⟩),
        Finset.sum_union hd0p]
      abel
    have hIm_sum : ∑ i ∈ Im, X i = ∑ i ∈ Ip, X (σ i) := by
      rw [← hσ_img, Finset.sum_image (fun x _ y _ h => hσ_inj h)]
    rw [hpart, hIm_sum, ← Finset.sum_add_distrib, hI0_sum, hIp_sum]
  obtain ⟨e₀, w₀, hframe⟩ := complete_from_one u (by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow])
  let th : Fin 3 → ℝ := fun k => ang e₀ w₀ (wh k)
  have hth_mem : ∀ k, th k ∈ Set.Ico 0 (2 * Real.pi) := fun k =>
    (ang_spec hframe (hwh_norm k) (hwh_u k)).2.2
  have hth_ne : ∀ {k l : Fin 3}, k ≠ l → th k ≠ th l := fun {k l} hkl heq => by
    have h1 := hwh_dot hkl
    rw [inner_eq_cos_sub hframe (hwh_norm k) (hwh_u k) (hwh_norm l) (hwh_u l)] at h1
    change Real.cos (th k - th l) ≤ 1 - 2 / (3 * R) at h1
    rw [heq, sub_self, Real.cos_zero] at h1
    have : (0 : ℝ) < 2 / (3 * R) := by positivity
    linarith
  have h01_ne : th 0 ≠ th 1 := hth_ne (by decide)
  have h02_ne : th 0 ≠ th 2 := hth_ne (by decide)
  have h12_ne : th 1 ≠ th 2 := hth_ne (by decide)
  have hsort : ∃ p₀ p₁ p₂ : Fin 3,
      p₀ ≠ p₁ ∧ p₀ ≠ p₂ ∧ p₁ ≠ p₂ ∧
      th p₀ < th p₁ ∧ th p₁ < th p₂ ∧
      wh p₀ + wh p₁ + wh p₂ = wh 0 + wh 1 + wh 2 := by
    rcases lt_or_gt_of_ne h01_ne with h01 | h10
    · rcases lt_or_gt_of_ne h02_ne with h02 | h20
      · rcases lt_or_gt_of_ne h12_ne with h12 | h21
        · exact ⟨0, 1, 2, by decide, by decide, by decide, h01, h12, rfl⟩
        · exact ⟨0, 2, 1, by decide, by decide, by decide, h02, h21, by abel⟩
      · exact ⟨2, 0, 1, by decide, by decide, by decide, h20, h01, by abel⟩
    · rcases lt_or_gt_of_ne h12_ne with h12 | h21
      · rcases lt_or_gt_of_ne h02_ne with h02 | h20
        · exact ⟨1, 0, 2, by decide, by decide, by decide, h10, h02, by abel⟩
        · exact ⟨1, 2, 0, by decide, by decide, by decide, h12, h20, by abel⟩
      · exact ⟨2, 1, 0, by decide, by decide, by decide, h21, h10, by abel⟩
  obtain ⟨p₀, p₁, p₂, hp01, hp02, hp12, hlt01, hlt12, hwh_sum⟩ := hsort
  rw [← hwh_sum] at hsum_eq
  rw [hsum_eq]
  let q₀ := wh p₀
  let q₁ := wh p₁
  let q₂ := wh p₂
  let θ₀ := th p₀
  let θ₁ := th p₁
  let θ₂ := th p₂
  have hθ0 : θ₀ ∈ Set.Ico 0 (2 * Real.pi) := hth_mem p₀
  have hθ1 : θ₁ ∈ Set.Ico 0 (2 * Real.pi) := hth_mem p₁
  have hθ2 : θ₂ ∈ Set.Ico 0 (2 * Real.pi) := hth_mem p₂
  let g₀ := θ₁ - θ₀
  let g₁ := θ₂ - θ₁
  let g₂ := 2 * Real.pi + θ₀ - θ₂
  have hg_sum : g₀ + g₁ + g₂ = 2 * Real.pi := by dsimp [g₀, g₁, g₂]; ring
  have hg0_pos : 0 < g₀ := sub_pos.mpr hlt01
  have hg1_pos : 0 < g₁ := sub_pos.mpr hlt12
  have hg2_pos : 0 < g₂ := by dsimp [g₂]; linarith [hθ0.1, hθ2.2]
  have hcos_g0 : Real.cos g₀ = ⟪q₁, q₀⟫ := by
    rw [inner_eq_cos_sub hframe (hwh_norm p₁) (hwh_u p₁) (hwh_norm p₀) (hwh_u p₀)]
  have hcos_g1 : Real.cos g₁ = ⟪q₂, q₁⟫ := by
    rw [inner_eq_cos_sub hframe (hwh_norm p₂) (hwh_u p₂) (hwh_norm p₁) (hwh_u p₁)]
  have hcos_g2 : Real.cos g₂ = ⟪q₀, q₂⟫ := by
    change Real.cos g₂ = ⟪wh p₀, wh p₂⟫
    dsimp [g₂]
    rw [show 2 * Real.pi + θ₀ - θ₂ = 2 * Real.pi + (θ₀ - θ₂) by ring, cos_two_pi_add]
    exact (inner_eq_cos_sub hframe (hwh_norm p₀) (hwh_u p₀) (hwh_norm p₂) (hwh_u p₂)).symm
  have hcα_lo : -1 ≤ 1 - 2 / (3 * R) := by
    have : 2 / (3 * R) ≤ 3 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hcα_hi : 1 - 2 / (3 * R) ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ (by linarith)]; linarith
  let α := Real.arccos (1 - 2 / (3 * R))
  have hcosα : Real.cos α = 1 - 2 / (3 * R) := Real.cos_arccos hcα_lo (hcα_hi.trans (by norm_num))
  have hα_ge : Real.pi / 2 ≤ α := (arccos_nonpos_ge_pi_div_two hcα_lo hcα_hi).1
  have hα_mem : α ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hq01_dot : ⟪q₁, q₀⟫ ≤ 1 - 2 / (3 * R) := hwh_dot hp01.symm
  have hq12_dot : ⟪q₂, q₁⟫ ≤ 1 - 2 / (3 * R) := hwh_dot hp12.symm
  have hq20_dot : ⟪q₀, q₂⟫ ≤ 1 - 2 / (3 * R) := hwh_dot hp02
  have hg0_lo : Real.pi / 2 ≤ g₀ :=
    le_trans hα_ge (arc_ge_of_cos_le ⟨hg0_pos.le, by linarith [hθ0.1, hθ1.2]⟩ hα_mem
      (by rw [hcos_g0, hcosα]; exact hq01_dot)).1
  have hg1_lo : Real.pi / 2 ≤ g₁ :=
    le_trans hα_ge (arc_ge_of_cos_le ⟨hg1_pos.le, by linarith [hθ1.1, hθ2.2]⟩ hα_mem
      (by rw [hcos_g1, hcosα]; exact hq12_dot)).1
  have hg2_lo : Real.pi / 2 ≤ g₂ :=
    le_trans hα_ge (arc_ge_of_cos_le ⟨hg2_pos.le, by linarith [hθ0.2, hθ2.1]⟩ hα_mem
      (by rw [hcos_g2, hcosα]; exact hq20_dot)).1
  have hg0_le : g₀ ≤ Real.pi := by linarith
  have hg1_le : g₁ ≤ Real.pi := by linarith
  have hg2_le : g₂ ≤ Real.pi := by linarith
  have hv0_0 : ⟪v₀, q₀⟫ ≤ 1 / (3 * r) := hv_wh f₀ (by rw [hI0_eq]; simp) p₀
  have hv0_1 : ⟪v₀, q₁⟫ ≤ 1 / (3 * r) := hv_wh f₀ (by rw [hI0_eq]; simp) p₁
  have hv0_2 : ⟪v₀, q₂⟫ ≤ 1 / (3 * r) := hv_wh f₀ (by rw [hI0_eq]; simp) p₂
  have hv1_0 : ⟪v₁, q₀⟫ ≤ 1 / (3 * r) := hv_wh f₁ (by rw [hI0_eq]; simp) p₀
  have hv1_1 : ⟪v₁, q₁⟫ ≤ 1 / (3 * r) := hv_wh f₁ (by rw [hI0_eq]; simp) p₁
  have hv1_2 : ⟪v₁, q₂⟫ ≤ 1 / (3 * r) := hv_wh f₁ (by rw [hI0_eq]; simp) p₂
  have hr_ge : (2 : ℝ) / 3 ≤ r := Real.le_sqrt_of_sq_le (by linarith)
  have h13r_lt1 : 1 / (3 * r) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  let t₀ := ang e₀ w₀ v₀
  let t₁ := ang e₀ w₀ v₁
  have ht0_mem : t₀ ∈ Set.Ico 0 (2 * Real.pi) := ang_spec hframe hv0_n hf0_u |>.2.2
  have ht1_mem : t₁ ∈ Set.Ico 0 (2 * Real.pi) := ang_spec hframe hv1_n hf1_u |>.2.2
  have hv_ne_θ : ∀ (v : E) (hv_n : ‖v‖ = 1) (hv_u : ⟪v, u⟫ = 0) (k : Fin 3),
      ⟪v, wh k⟫ ≤ 1 / (3 * r) → ang e₀ w₀ v ≠ th k := by
    intro v hvn hvu k hdot heq
    rw [inner_eq_cos_sub hframe hvn hvu (hwh_norm k) (hwh_u k)] at hdot
    change Real.cos (ang e₀ w₀ v - th k) ≤ 1 / (3 * r) at hdot
    rw [heq, sub_self, Real.cos_zero] at hdot
    linarith
  have ht0_ne0 : t₀ ≠ θ₀ := hv_ne_θ v₀ hv0_n hf0_u p₀ hv0_0
  have ht0_ne1 : t₀ ≠ θ₁ := hv_ne_θ v₀ hv0_n hf0_u p₁ hv0_1
  have ht0_ne2 : t₀ ≠ θ₂ := hv_ne_θ v₀ hv0_n hf0_u p₂ hv0_2
  have ht1_ne0 : t₁ ≠ θ₀ := hv_ne_θ v₁ hv1_n hf1_u p₀ hv1_0
  have ht1_ne1 : t₁ ≠ θ₁ := hv_ne_θ v₁ hv1_n hf1_u p₁ hv1_1
  have ht1_ne2 : t₁ ≠ θ₂ := hv_ne_θ v₁ hv1_n hf1_u p₂ hv1_2
  -- Partition of [0, 2π) \ {θ₀, θ₁, θ₂} into 3 open arcs
  let arcOf (t : ℝ) : Fin 3 :=
    if θ₀ < t ∧ t < θ₁ then 0
    else if θ₁ < t ∧ t < θ₂ then 1
    else 2
  have harc_mem : ∀ (t : ℝ), t ∈ Set.Ico 0 (2 * Real.pi) → t ≠ θ₀ → t ≠ θ₁ → t ≠ θ₂ →
      (arcOf t = 0 → θ₀ < t ∧ t < θ₁) ∧
      (arcOf t = 1 → θ₁ < t ∧ t < θ₂) ∧
      (arcOf t = 2 → t < θ₀ ∨ θ₂ < t) := by
    intro t ht hne0 hne1 hne2
    dsimp only [arcOf]
    split_ifs with h01 h12
    · exact ⟨fun _ => h01, fun h => by simp at h, fun h => by simp at h⟩
    · exact ⟨fun h => by simp at h, fun _ => h12, fun h => by simp at h⟩
    · refine ⟨fun h => by simp at h, fun h => by simp at h, fun _ => ?_⟩
      rcases lt_or_gt_of_ne hne0 with ht0 | h0t
      · exact Or.inl ht0
      · rcases lt_or_gt_of_ne hne1 with ht1 | h1t
        · exact absurd ⟨h0t, ht1⟩ h01
        · rcases lt_or_gt_of_ne hne2 with ht2 | h2t
          · exact absurd ⟨h1t, ht2⟩ h12
          · exact Or.inr h2t
  have hcos_v0 : ∀ k : Fin 3, Real.cos (t₀ - th k) = ⟪v₀, wh k⟫ := fun k =>
    (inner_eq_cos_sub hframe hv0_n hf0_u (hwh_norm k) (hwh_u k)).symm
  have hcos_v1 : ∀ k : Fin 3, Real.cos (t₁ - th k) = ⟪v₁, wh k⟫ := fun k =>
    (inner_eq_cos_sub hframe hv1_n hf1_u (hwh_norm k) (hwh_u k)).symm
  have hcos_v01 : Real.cos (t₁ - t₀) = ⟪v₀, v₁⟫ := by
    rw [real_inner_comm]
    exact (inner_eq_cos_sub hframe hv1_n hf1_u hv0_n hf0_u).symm
  have fin3_cases : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := fun a => by fin_cases a <;> simp
  have harc_ne : arcOf t₀ ≠ arcOf t₁ := by
    intro heq
    have hm0 := harc_mem t₀ ht0_mem ht0_ne0 ht0_ne1 ht0_ne2
    have hm1 := harc_mem t₁ ht1_mem ht1_ne0 ht1_ne1 ht1_ne2
    rcases fin3_cases (arcOf t₀) with h | h | h
    · obtain ⟨h0a, h0b⟩ := hm0.1 h
      obtain ⟨h1a, h1b⟩ := hm1.1 (heq.symm.trans h)
      refine not_both_in_arc hR_lo hg0_le (⟨sub_pos.mpr h0a, by dsimp [g₀]; linarith⟩)
        (⟨sub_pos.mpr h1a, by dsimp [g₀]; linarith⟩) ?_ ?_ ?_ ?_ ?_
      · rw [hcos_v0 p₀]; exact hv0_0
      · rw [show g₀ - (t₀ - θ₀) = -(t₀ - θ₁) by dsimp [g₀]; ring, Real.cos_neg, hcos_v0 p₁]; exact hv0_1
      · rw [hcos_v1 p₀]; exact hv1_0
      · rw [show g₀ - (t₁ - θ₀) = -(t₁ - θ₁) by dsimp [g₀]; ring, Real.cos_neg, hcos_v1 p₁]; exact hv1_1
      · rw [show (t₁ - θ₀) - (t₀ - θ₀) = t₁ - t₀ by ring, hcos_v01]; exact hv_dot
    · obtain ⟨h0a, h0b⟩ := hm0.2.1 h
      obtain ⟨h1a, h1b⟩ := hm1.2.1 (heq.symm.trans h)
      refine not_both_in_arc hR_lo hg1_le (⟨sub_pos.mpr h0a, by dsimp [g₁]; linarith⟩)
        (⟨sub_pos.mpr h1a, by dsimp [g₁]; linarith⟩) ?_ ?_ ?_ ?_ ?_
      · rw [hcos_v0 p₁]; exact hv0_1
      · rw [show g₁ - (t₀ - θ₁) = -(t₀ - θ₂) by dsimp [g₁]; ring, Real.cos_neg, hcos_v0 p₂]; exact hv0_2
      · rw [hcos_v1 p₁]; exact hv1_1
      · rw [show g₁ - (t₁ - θ₁) = -(t₁ - θ₂) by dsimp [g₁]; ring, Real.cos_neg, hcos_v1 p₂]; exact hv1_2
      · rw [show (t₁ - θ₁) - (t₀ - θ₁) = t₁ - t₀ by ring, hcos_v01]; exact hv_dot
    · have h0c := hm0.2.2 h
      have h1c := hm1.2.2 (heq.symm.trans h)
      let δ₀ := if θ₂ < t₀ then t₀ - θ₂ else 2 * Real.pi + t₀ - θ₂
      let δ₁ := if θ₂ < t₁ then t₁ - θ₂ else 2 * Real.pi + t₁ - θ₂
      have hδ0_mem : δ₀ ∈ Set.Ioo 0 g₂ := by
        dsimp [δ₀, g₂]
        split_ifs with hlt
        · exact ⟨sub_pos.mpr hlt, by linarith only [ht0_mem.2, hθ0.1]⟩
        · rcases h0c with ht0 | h2t
          · exact ⟨by linarith only [ht0_mem.1, hθ2.2], by linarith only [ht0]⟩
          · exact absurd h2t hlt
      have hδ1_mem : δ₁ ∈ Set.Ioo 0 g₂ := by
        dsimp [δ₁, g₂]
        split_ifs with hlt
        · exact ⟨sub_pos.mpr hlt, by linarith only [ht1_mem.2, hθ0.1]⟩
        · rcases h1c with ht1 | h2t
          · exact ⟨by linarith only [ht1_mem.1, hθ2.2], by linarith only [ht1]⟩
          · exact absurd h2t hlt
      have hc0L : Real.cos δ₀ ≤ 1 / (3 * Real.sqrt R) := by
        change Real.cos δ₀ ≤ 1 / (3 * r); dsimp [δ₀]
        split_ifs
        · rw [hcos_v0 p₂]; exact hv0_2
        · rw [show 2 * Real.pi + t₀ - θ₂ = 2 * Real.pi + (t₀ - θ₂) by ring, cos_two_pi_add, hcos_v0 p₂]
          exact hv0_2
      have hc0R : Real.cos (g₂ - δ₀) ≤ 1 / (3 * Real.sqrt R) := by
        change Real.cos (g₂ - δ₀) ≤ 1 / (3 * r); dsimp [δ₀, g₂]
        split_ifs
        · rw [show 2 * Real.pi + θ₀ - θ₂ - (t₀ - θ₂) = 2 * Real.pi + (θ₀ - t₀) by ring, cos_two_pi_add,
            ← Real.cos_neg (θ₀ - t₀), show -(θ₀ - t₀) = t₀ - θ₀ by ring, hcos_v0 p₀]
          exact hv0_0
        · rw [show 2 * Real.pi + θ₀ - θ₂ - (2 * Real.pi + t₀ - θ₂) = -(t₀ - θ₀) by ring,
            Real.cos_neg, hcos_v0 p₀]
          exact hv0_0
      have hc1L : Real.cos δ₁ ≤ 1 / (3 * Real.sqrt R) := by
        change Real.cos δ₁ ≤ 1 / (3 * r); dsimp [δ₁]
        split_ifs
        · rw [hcos_v1 p₂]; exact hv1_2
        · rw [show 2 * Real.pi + t₁ - θ₂ = 2 * Real.pi + (t₁ - θ₂) by ring, cos_two_pi_add, hcos_v1 p₂]
          exact hv1_2
      have hc1R : Real.cos (g₂ - δ₁) ≤ 1 / (3 * Real.sqrt R) := by
        change Real.cos (g₂ - δ₁) ≤ 1 / (3 * r); dsimp [δ₁, g₂]
        split_ifs
        · rw [show 2 * Real.pi + θ₀ - θ₂ - (t₁ - θ₂) = 2 * Real.pi + (θ₀ - t₁) by ring, cos_two_pi_add,
            ← Real.cos_neg (θ₀ - t₁), show -(θ₀ - t₁) = t₁ - θ₀ by ring, hcos_v1 p₀]
          exact hv1_0
        · rw [show 2 * Real.pi + θ₀ - θ₂ - (2 * Real.pi + t₁ - θ₂) = -(t₁ - θ₀) by ring,
            Real.cos_neg, hcos_v1 p₀]
          exact hv1_0
      have hcdiff : Real.cos (δ₁ - δ₀) ≤ 1 / 3 := by
        dsimp [δ₀, δ₁]
        split_ifs
        · rw [show t₁ - θ₂ - (t₀ - θ₂) = t₁ - t₀ by ring, hcos_v01]; exact hv_dot
        · rw [show t₁ - θ₂ - (2 * Real.pi + t₀ - θ₂) = -(2 * Real.pi + (t₀ - t₁)) by ring,
            Real.cos_neg, cos_two_pi_add, ← Real.cos_neg (t₀ - t₁), show -(t₀ - t₁) = t₁ - t₀ by ring,
            hcos_v01]
          exact hv_dot
        · rw [show 2 * Real.pi + t₁ - θ₂ - (t₀ - θ₂) = 2 * Real.pi + (t₁ - t₀) by ring,
            cos_two_pi_add, hcos_v01]; exact hv_dot
        · rw [show 2 * Real.pi + t₁ - θ₂ - (2 * Real.pi + t₀ - θ₂) = t₁ - t₀ by ring, hcos_v01]
          exact hv_dot
      exact not_both_in_arc hR_lo hg2_le hδ0_mem hδ1_mem hc0L hc0R hc1L hc1R hcdiff
  -- Apply empty_middle_bound by identifying the empty arc among {0, 1, 2}
  have hm0 := harc_mem t₀ ht0_mem ht0_ne0 ht0_ne1 ht0_ne2
  have hm1 := harc_mem t₁ ht1_mem ht1_ne0 ht1_ne1 ht1_ne2
  have hcos_p01 : Real.cos g₀ = ⟪q₁, q₀⟫ := hcos_g0
  have hcos_p12 : Real.cos g₁ = ⟪q₂, q₁⟫ := hcos_g1
  have hcos_p20 : Real.cos g₂ = ⟪q₀, q₂⟫ := hcos_g2
  have hg0_mem : g₀ ∈ Set.Icc 0 (2 * Real.pi) := ⟨hg0_pos.le, by linarith only [hg0_le, Real.pi_pos]⟩
  have hg1_mem : g₁ ∈ Set.Icc 0 (2 * Real.pi) := ⟨hg1_pos.le, by linarith only [hg1_le, Real.pi_pos]⟩
  have hg2_mem : g₂ ∈ Set.Icc 0 (2 * Real.pi) := ⟨hg2_pos.le, by linarith only [hg2_le, Real.pi_pos]⟩
  have hg_sum102 : g₁ + g₀ + g₂ = 2 * Real.pi := by linarith only [hg_sum]
  have hg_sum021 : g₀ + g₂ + g₁ = 2 * Real.pi := by linarith only [hg_sum]
  have hg_sum210 : g₂ + g₁ + g₀ = 2 * Real.pi := by linarith only [hg_sum]
  rcases fin3_cases (arcOf t₀) with ha | ha | ha <;> rcases fin3_cases (arcOf t₁) with hb | hb | hb
  · exact absurd (ha.trans hb.symm) harc_ne
  · -- Arc 0 has v₀, Arc 1 has v₁ -> Arc 2 is empty, common apex q₁
    obtain ⟨h0a, h0b⟩ := hm0.1 ha
    obtain ⟨h1a, h1b⟩ := hm1.2.1 hb
    rw [add_comm v₀ v₁, show q₀ + q₁ + q₂ = q₁ + q₂ + q₀ by abel]
    exact empty_middle_bound hframe hR_lo hR_hi rfl (hwh_norm p₁) (hwh_u p₁) (hwh_norm p₂) (hwh_u p₂)
      (hwh_norm p₀) (hwh_u p₀) hv1_n hf1_u hv0_n hf0_u (by rw [real_inner_comm]; exact hq20_dot)
      hv1_1 hv1_2 hv0_1 hv0_0
      hg1_le hg0_le hg2_mem hg_sum102
      (by rw [real_inner_comm]; exact hcos_p20) hcos_p12 (by rw [real_inner_comm]; exact hcos_p01)
      ⟨sub_pos.mpr h1a, by dsimp [g₁]; linarith only [h1b]⟩ (hcos_v1 p₁)
      (by rw [show g₁ - (t₁ - θ₁) = -(t₁ - θ₂) by dsimp [g₁]; ring, Real.cos_neg]; exact hcos_v1 p₂)
      ⟨sub_pos.mpr h0b, by dsimp [g₀]; linarith only [h0a]⟩
      (by rw [← Real.cos_neg (θ₁ - t₀), show -(θ₁ - t₀) = t₀ - θ₁ by ring]; exact hcos_v0 p₁)
      (by rw [show g₀ - (θ₁ - t₀) = t₀ - θ₀ by dsimp [g₀]; ring]; exact hcos_v0 p₀)
  · -- Arc 0 has v₀, Arc 2 has v₁ -> Arc 1 is empty, common apex q₀
    obtain ⟨h0a, h0b⟩ := hm0.1 ha
    have h1c := hm1.2.2 hb
    let ψ₂ := if θ₂ < t₁ then 2 * Real.pi + θ₀ - t₁ else θ₀ - t₁
    have hψ2_mem : ψ₂ ∈ Set.Ioo 0 g₂ := by
      dsimp [ψ₂, g₂]
      split_ifs with hlt
      · exact ⟨by linarith only [ht1_mem.2, hθ0.1], by linarith only [hlt]⟩
      · rcases h1c with ht1 | h2t
        · exact ⟨sub_pos.mpr ht1, by linarith only [ht1_mem.1, hθ2.2]⟩
        · exact absurd h2t hlt
    have hcos_ψ2 : Real.cos ψ₂ = ⟪v₁, q₀⟫ := by
      dsimp [ψ₂]
      split_ifs
      · rw [show 2 * Real.pi + θ₀ - t₁ = 2 * Real.pi + (θ₀ - t₁) by ring, cos_two_pi_add,
          ← Real.cos_neg (θ₀ - t₁), show -(θ₀ - t₁) = t₁ - θ₀ by ring]; exact hcos_v1 p₀
      · rw [← Real.cos_neg (θ₀ - t₁), show -(θ₀ - t₁) = t₁ - θ₀ by ring]; exact hcos_v1 p₀
    have hcos_φ2_ψ2 : Real.cos (g₂ - ψ₂) = ⟪v₁, q₂⟫ := by
      dsimp [ψ₂, g₂]
      split_ifs
      · rw [show 2 * Real.pi + θ₀ - θ₂ - (2 * Real.pi + θ₀ - t₁) = t₁ - θ₂ by ring]; exact hcos_v1 p₂
      · rw [show 2 * Real.pi + θ₀ - θ₂ - (θ₀ - t₁) = 2 * Real.pi + (t₁ - θ₂) by ring,
          cos_two_pi_add]; exact hcos_v1 p₂
    exact empty_middle_bound hframe hR_lo hR_hi rfl (hwh_norm p₀) (hwh_u p₀) (hwh_norm p₁) (hwh_u p₁)
      (hwh_norm p₂) (hwh_u p₂) hv0_n hf0_u hv1_n hf1_u (by rw [real_inner_comm]; exact hq12_dot)
      hv0_0 hv0_1 hv1_0 hv1_2
      hg0_le hg2_le hg1_mem hg_sum021
      (by rw [real_inner_comm]; exact hcos_p12) hcos_p01 (by rw [real_inner_comm]; exact hcos_p20)
      ⟨sub_pos.mpr h0a, by dsimp [g₀]; linarith only [h0b]⟩ (hcos_v0 p₀)
      (by rw [show g₀ - (t₀ - θ₀) = -(t₀ - θ₁) by dsimp [g₀]; ring, Real.cos_neg]; exact hcos_v0 p₁)
      hψ2_mem hcos_ψ2 hcos_φ2_ψ2
  · -- Arc 1 has v₀, Arc 0 has v₁ -> Arc 2 is empty, common apex q₁
    obtain ⟨h0a, h0b⟩ := hm0.2.1 ha
    obtain ⟨h1a, h1b⟩ := hm1.1 hb
    rw [show q₀ + q₁ + q₂ = q₁ + q₂ + q₀ by abel]
    exact empty_middle_bound hframe hR_lo hR_hi rfl (hwh_norm p₁) (hwh_u p₁) (hwh_norm p₂) (hwh_u p₂)
      (hwh_norm p₀) (hwh_u p₀) hv0_n hf0_u hv1_n hf1_u (by rw [real_inner_comm]; exact hq20_dot)
      hv0_1 hv0_2 hv1_1 hv1_0
      hg1_le hg0_le hg2_mem hg_sum102
      (by rw [real_inner_comm]; exact hcos_p20) hcos_p12 (by rw [real_inner_comm]; exact hcos_p01)
      ⟨sub_pos.mpr h0a, by dsimp [g₁]; linarith only [h0b]⟩ (hcos_v0 p₁)
      (by rw [show g₁ - (t₀ - θ₁) = -(t₀ - θ₂) by dsimp [g₁]; ring, Real.cos_neg]; exact hcos_v0 p₂)
      ⟨sub_pos.mpr h1b, by dsimp [g₀]; linarith only [h1a]⟩
      (by rw [← Real.cos_neg (θ₁ - t₁), show -(θ₁ - t₁) = t₁ - θ₁ by ring]; exact hcos_v1 p₁)
      (by rw [show g₀ - (θ₁ - t₁) = t₁ - θ₀ by dsimp [g₀]; ring]; exact hcos_v1 p₀)
  · exact absurd (ha.trans hb.symm) harc_ne
  · -- Arc 1 has v₀, Arc 2 has v₁ -> Arc 0 is empty, common apex q₂
    obtain ⟨h0a, h0b⟩ := hm0.2.1 ha
    have h1c := hm1.2.2 hb
    let ψ₁ := if θ₂ < t₁ then t₁ - θ₂ else 2 * Real.pi + t₁ - θ₂
    have hψ1_mem : ψ₁ ∈ Set.Ioo 0 g₂ := by
      dsimp [ψ₁, g₂]
      split_ifs with hlt
      · exact ⟨sub_pos.mpr hlt, by linarith only [ht1_mem.2, hθ0.1]⟩
      · rcases h1c with ht1 | h2t
        · exact ⟨by linarith only [ht1_mem.1, hθ2.2], by linarith only [ht1]⟩
        · exact absurd h2t hlt
    have hcos_ψ1 : Real.cos ψ₁ = ⟪v₁, q₂⟫ := by
      dsimp [ψ₁]
      split_ifs
      · exact hcos_v1 p₂
      · rw [show 2 * Real.pi + t₁ - θ₂ = 2 * Real.pi + (t₁ - θ₂) by ring, cos_two_pi_add]; exact hcos_v1 p₂
    have hcos_φ1_ψ1 : Real.cos (g₂ - ψ₁) = ⟪v₁, q₀⟫ := by
      dsimp [ψ₁, g₂]
      split_ifs
      · rw [show 2 * Real.pi + θ₀ - θ₂ - (t₁ - θ₂) = 2 * Real.pi + (θ₀ - t₁) by ring, cos_two_pi_add,
          ← Real.cos_neg (θ₀ - t₁), show -(θ₀ - t₁) = t₁ - θ₀ by ring]; exact hcos_v1 p₀
      · rw [show 2 * Real.pi + θ₀ - θ₂ - (2 * Real.pi + t₁ - θ₂) = -(t₁ - θ₀) by ring,
          Real.cos_neg]; exact hcos_v1 p₀
    rw [add_comm v₀ v₁, show q₀ + q₁ + q₂ = q₂ + q₀ + q₁ by abel]
    exact empty_middle_bound hframe hR_lo hR_hi rfl (hwh_norm p₂) (hwh_u p₂) (hwh_norm p₀) (hwh_u p₀)
      (hwh_norm p₁) (hwh_u p₁) hv1_n hf1_u hv0_n hf0_u (by rw [real_inner_comm]; exact hq01_dot)
      hv1_2 hv1_0 hv0_2 hv0_1
      hg2_le hg1_le hg0_mem hg_sum210
      (by rw [real_inner_comm]; exact hcos_p01) hcos_p20 (by rw [real_inner_comm]; exact hcos_p12)
      hψ1_mem hcos_ψ1 hcos_φ1_ψ1
      ⟨sub_pos.mpr h0b, by dsimp [g₁]; linarith only [h0a]⟩
      (by rw [← Real.cos_neg (θ₂ - t₀), show -(θ₂ - t₀) = t₀ - θ₂ by ring]; exact hcos_v0 p₂)
      (by rw [show g₁ - (θ₂ - t₀) = t₀ - θ₁ by dsimp [g₁]; ring]; exact hcos_v0 p₁)
  · -- Arc 2 has v₀, Arc 0 has v₁ -> Arc 1 is empty, common apex q₀
    have h0c := hm0.2.2 ha
    obtain ⟨h1a, h1b⟩ := hm1.1 hb
    let ψ₂ := if θ₂ < t₀ then 2 * Real.pi + θ₀ - t₀ else θ₀ - t₀
    have hψ2_mem : ψ₂ ∈ Set.Ioo 0 g₂ := by
      dsimp [ψ₂, g₂]
      split_ifs with hlt
      · exact ⟨by linarith only [ht0_mem.2, hθ0.1], by linarith only [hlt]⟩
      · rcases h0c with ht0 | h2t
        · exact ⟨sub_pos.mpr ht0, by linarith only [ht0_mem.1, hθ2.2]⟩
        · exact absurd h2t hlt
    have hcos_ψ2 : Real.cos ψ₂ = ⟪v₀, q₀⟫ := by
      dsimp [ψ₂]
      split_ifs
      · rw [show 2 * Real.pi + θ₀ - t₀ = 2 * Real.pi + (θ₀ - t₀) by ring, cos_two_pi_add,
          ← Real.cos_neg (θ₀ - t₀), show -(θ₀ - t₀) = t₀ - θ₀ by ring]; exact hcos_v0 p₀
      · rw [← Real.cos_neg (θ₀ - t₀), show -(θ₀ - t₀) = t₀ - θ₀ by ring]; exact hcos_v0 p₀
    have hcos_φ2_ψ2 : Real.cos (g₂ - ψ₂) = ⟪v₀, q₂⟫ := by
      dsimp [ψ₂, g₂]
      split_ifs
      · rw [show 2 * Real.pi + θ₀ - θ₂ - (2 * Real.pi + θ₀ - t₀) = t₀ - θ₂ by ring]; exact hcos_v0 p₂
      · rw [show 2 * Real.pi + θ₀ - θ₂ - (θ₀ - t₀) = 2 * Real.pi + (t₀ - θ₂) by ring,
          cos_two_pi_add]; exact hcos_v0 p₂
    rw [add_comm v₀ v₁]
    exact empty_middle_bound hframe hR_lo hR_hi rfl (hwh_norm p₀) (hwh_u p₀) (hwh_norm p₁) (hwh_u p₁)
      (hwh_norm p₂) (hwh_u p₂) hv1_n hf1_u hv0_n hf0_u (by rw [real_inner_comm]; exact hq12_dot)
      hv1_0 hv1_1 hv0_0 hv0_2
      hg0_le hg2_le hg1_mem hg_sum021
      (by rw [real_inner_comm]; exact hcos_p12) hcos_p01 (by rw [real_inner_comm]; exact hcos_p20)
      ⟨sub_pos.mpr h1a, by dsimp [g₀]; linarith only [h1b]⟩ (hcos_v1 p₀)
      (by rw [show g₀ - (t₁ - θ₀) = -(t₁ - θ₁) by dsimp [g₀]; ring, Real.cos_neg]; exact hcos_v1 p₁)
      hψ2_mem hcos_ψ2 hcos_φ2_ψ2
  · -- Arc 2 has v₀, Arc 1 has v₁ -> Arc 0 is empty, common apex q₂
    have h0c := hm0.2.2 ha
    obtain ⟨h1a, h1b⟩ := hm1.2.1 hb
    let ψ₁ := if θ₂ < t₀ then t₀ - θ₂ else 2 * Real.pi + t₀ - θ₂
    have hψ1_mem : ψ₁ ∈ Set.Ioo 0 g₂ := by
      dsimp [ψ₁, g₂]
      split_ifs with hlt
      · exact ⟨sub_pos.mpr hlt, by linarith only [ht0_mem.2, hθ0.1]⟩
      · rcases h0c with ht0 | h2t
        · exact ⟨by linarith only [ht0_mem.1, hθ2.2], by linarith only [ht0]⟩
        · exact absurd h2t hlt
    have hcos_ψ1 : Real.cos ψ₁ = ⟪v₀, q₂⟫ := by
      dsimp [ψ₁]
      split_ifs
      · exact hcos_v0 p₂
      · rw [show 2 * Real.pi + t₀ - θ₂ = 2 * Real.pi + (t₀ - θ₂) by ring, cos_two_pi_add]; exact hcos_v0 p₂
    have hcos_φ1_ψ1 : Real.cos (g₂ - ψ₁) = ⟪v₀, q₀⟫ := by
      dsimp [ψ₁, g₂]
      split_ifs
      · rw [show 2 * Real.pi + θ₀ - θ₂ - (t₀ - θ₂) = 2 * Real.pi + (θ₀ - t₀) by ring, cos_two_pi_add,
          ← Real.cos_neg (θ₀ - t₀), show -(θ₀ - t₀) = t₀ - θ₀ by ring]; exact hcos_v0 p₀
      · rw [show 2 * Real.pi + θ₀ - θ₂ - (2 * Real.pi + t₀ - θ₂) = -(t₀ - θ₀) by ring,
          Real.cos_neg]; exact hcos_v0 p₀
    rw [show q₀ + q₁ + q₂ = q₂ + q₀ + q₁ by abel]
    exact empty_middle_bound hframe hR_lo hR_hi rfl (hwh_norm p₂) (hwh_u p₂) (hwh_norm p₀) (hwh_u p₀)
      (hwh_norm p₁) (hwh_u p₁) hv0_n hf0_u hv1_n hf1_u (by rw [real_inner_comm]; exact hq01_dot)
      hv0_2 hv0_0 hv1_2 hv1_1
      hg2_le hg1_le hg0_mem hg_sum210
      (by rw [real_inner_comm]; exact hcos_p01) hcos_p20 (by rw [real_inner_comm]; exact hcos_p12)
      hψ1_mem hcos_ψ1 hcos_φ1_ψ1
      ⟨sub_pos.mpr h1b, by dsimp [g₁]; linarith only [h1a]⟩
      (by rw [← Real.cos_neg (θ₂ - t₁), show -(θ₂ - t₁) = t₁ - θ₂ by ring]; exact hcos_v1 p₂)
      (by rw [show g₁ - (θ₂ - t₁) = t₁ - θ₁ by dsimp [g₁]; ring]; exact hcos_v1 p₁)
  · exact absurd (ha.trans hb.symm) harc_ne

end Sphere.Proofs
