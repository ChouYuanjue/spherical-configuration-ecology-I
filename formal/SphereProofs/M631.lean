import SphereTasks.Part6
import SphereWork.M631.Tree
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

noncomputable section

open scoped RealInnerProductSpace BigOperators

namespace Sphere.Proofs

open Sphere Sphere.Tasks Sphere.Work.M631

namespace M631Work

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

private lemma OrthoFrame.neg_w {u e w : E} (hf : OrthoFrame u e w) : OrthoFrame u e (-w) where
  n0 := hf.n0
  n1 := hf.n1
  n2 := by rw [inner_neg_left, inner_neg_right, neg_neg, hf.n2]
  o01 := hf.o01
  o02 := by simp [hf.o02]
  o12 := by simp [hf.o12]
  parseval x y := by simp only [inner_neg_left, mul_neg, neg_mul, neg_neg]; exact hf.parseval x y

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
    · simp only [inner_fin3, xyz0, xyz1, xyz2]; ring
    · simp only [inner_fin3, xyz0, xyz1, xyz2]
      field_simp [hr_pos.ne']; ring_nf; rw [hr_sq]; ring
    · simp only [inner_fin3, xyz0, xyz1, xyz2]; ring
    · simp only [inner_fin3, xyz0, xyz1, xyz2]
      field_simp [hr_pos.ne']
      ring_nf
      rw [hr_sq]
      ring_nf
      rw [show x 2 ^ 2 = 1 - x 0 ^ 2 - x 1 ^ 2 by linarith]
      rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr_sq]
      ring

private lemma rotate_frame {u a₁ a₂ e : E} (hf : OrthoFrame u a₁ a₂)
    (he_n : ‖e‖ = 1) (he_u : ⟪e, u⟫ = 0) :
    ∃ w : E, OrthoFrame u e w ∧ ∀ q : E, ⟪q, u⟫ = 0 →
      ⟪q, e⟫ = ⟪e, a₁⟫ * ⟪q, a₁⟫ + ⟪e, a₂⟫ * ⟪q, a₂⟫ ∧
      ⟪q, w⟫ = ⟪e, a₁⟫ * ⟪q, a₂⟫ - ⟪e, a₂⟫ * ⟪q, a₁⟫ := by
  let c : ℝ := ⟪e, a₁⟫
  let s : ℝ := ⟪e, a₂⟫
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he_n, one_pow]
  have hue : ⟪u, e⟫ = 0 := by rw [real_inner_comm]; exact he_u
  have ha1e : ⟪a₁, e⟫ = c := real_inner_comm e a₁
  have ha2e : ⟪a₂, e⟫ = s := real_inner_comm e a₂
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have hp := hf.parseval e e
    rw [hue, ha1e, ha2e, hee, zero_mul, zero_add] at hp
    linarith
  have he_decomp : e = c • a₁ + s • a₂ := by
    rw [← sub_eq_zero]
    apply norm_eq_zero.mp
    rw [← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq]
    have hp1 : ⟪e, c • a₁ + s • a₂⟫ = 1 := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      change c * c + s * s = 1
      linarith
    have hp2 : ⟪c • a₁ + s • a₂, c • a₁ + s • a₂⟫ = 1 := by
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        hf.n1, hf.n2, hf.o12, show ⟪a₂, a₁⟫ = 0 by rw [real_inner_comm]; exact hf.o12]
      linarith
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hee, hp2, hp1,
      show ⟪c • a₁ + s • a₂, e⟫ = 1 by rw [real_inner_comm, hp1]]
    ring
  let w : E := (-s) • a₁ + c • a₂
  have hwu : ⟪u, w⟫ = 0 := by
    dsimp [w]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hf.o01, hf.o02]; ring
  have hww : ⟪w, w⟫ = 1 := by
    dsimp [w]
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      hf.n1, hf.n2, hf.o12, show ⟪a₂, a₁⟫ = 0 by rw [real_inner_comm]; exact hf.o12]
    linarith
  have hew : ⟪e, w⟫ = 0 := by
    rw [he_decomp]
    dsimp [w]
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      hf.n1, hf.n2, hf.o12, show ⟪a₂, a₁⟫ = 0 by rw [real_inner_comm]; exact hf.o12]
    ring
  have hframe : OrthoFrame u e w := by
    refine ⟨hf.n0, hee, hww, hue, hwu, hew, fun x y => ?_⟩
    have hx_e : ⟪e, x⟫ = c * ⟪a₁, x⟫ + s * ⟪a₂, x⟫ := by
      rw [he_decomp, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hy_e : ⟪e, y⟫ = c * ⟪a₁, y⟫ + s * ⟪a₂, y⟫ := by
      rw [he_decomp, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hx_w : ⟪w, x⟫ = (-s) * ⟪a₁, x⟫ + c * ⟪a₂, x⟫ := by
      dsimp [w]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hy_w : ⟪w, y⟫ = (-s) * ⟪a₁, y⟫ + c * ⟪a₂, y⟫ := by
      dsimp [w]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rw [hx_e, hy_e, hx_w, hy_w, ← hf.parseval x y]
    calc ⟪u, x⟫ * ⟪u, y⟫ +
          (c * ⟪a₁, x⟫ + s * ⟪a₂, x⟫) * (c * ⟪a₁, y⟫ + s * ⟪a₂, y⟫) +
          (-s * ⟪a₁, x⟫ + c * ⟪a₂, x⟫) * (-s * ⟪a₁, y⟫ + c * ⟪a₂, y⟫)
        = ⟪u, x⟫ * ⟪u, y⟫ + (c ^ 2 + s ^ 2) * (⟪a₁, x⟫ * ⟪a₁, y⟫ + ⟪a₂, x⟫ * ⟪a₂, y⟫) := by ring
      _ = ⟪u, x⟫ * ⟪u, y⟫ + ⟪a₁, x⟫ * ⟪a₁, y⟫ + ⟪a₂, x⟫ * ⟪a₂, y⟫ := by rw [hcs]; ring
  have hq_ret : ∀ q : E, ⟪q, u⟫ = 0 →
      ⟪q, e⟫ = ⟪e, a₁⟫ * ⟪q, a₁⟫ + ⟪e, a₂⟫ * ⟪q, a₂⟫ ∧
      ⟪q, w⟫ = ⟪e, a₁⟫ * ⟪q, a₂⟫ - ⟪e, a₂⟫ * ⟪q, a₁⟫ := by
    intro q _
    constructor
    · conv_lhs => rw [he_decomp]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    · dsimp [w, c, s]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring
  exact ⟨w, hframe, hq_ret⟩

private lemma cos_two_pi_sub (θ : ℝ) : Real.cos (2 * Real.pi - θ) = Real.cos θ := by
  rw [Real.cos_sub, show 2 * Real.pi = Real.pi + Real.pi by ring, Real.cos_add, Real.sin_add,
    Real.cos_pi, Real.sin_pi]; ring

private lemma sin_two_pi_sub (θ : ℝ) : Real.sin (2 * Real.pi - θ) = -Real.sin θ := by
  rw [Real.sin_sub, show 2 * Real.pi = Real.pi + Real.pi by ring, Real.cos_add, Real.sin_add,
    Real.cos_pi, Real.sin_pi]; ring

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
    rw [← hpp, ← hpar]; ring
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

private lemma ang_self {u e₀ w₀ : E} (hf : OrthoFrame u e₀ w₀) : ang e₀ w₀ e₀ = 0 := by
  have hew : ⟪e₀, w₀⟫ = 0 := hf.o12
  dsimp [ang]
  rw [hew]
  split_ifs with h
  · rw [hf.n1, Real.arccos_one]
  · exact absurd le_rfl h

private lemma ang_pos_of_lt_one {u e₀ w₀ p : E} (hf : OrthoFrame u e₀ w₀)
    (hp_n : ‖p‖ = 1) (hpu : ⟪p, u⟫ = 0) (hlt : ⟪p, e₀⟫ < 1) :
    0 < ang e₀ w₀ p := by
  have hsp := ang_spec hf hp_n hpu
  refine lt_of_le_of_ne hsp.2.2.1 ?_
  intro h0
  have : ⟪p, e₀⟫ = 1 := by rw [← hsp.1, ← h0, Real.cos_zero]
  linarith

private lemma ang_neg_w {u e₀ w₀ p : E} (hf : OrthoFrame u e₀ w₀)
    (hp_n : ‖p‖ = 1) (hpu : ⟪p, u⟫ = 0) (hlt : ⟪p, e₀⟫ < 1) :
    ang e₀ (-w₀) p = 2 * Real.pi - ang e₀ w₀ p := by
  have hnorm : ⟪p, e₀⟫ ^ 2 + ⟪p, w₀⟫ ^ 2 = 1 := by
    have hpar := hf.parseval p p
    have hpp : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp_n, one_pow]
    have hup : ⟪u, p⟫ = 0 := by rw [real_inner_comm]; exact hpu
    rw [hup, real_inner_comm p e₀, real_inner_comm p w₀, zero_mul, zero_add] at hpar
    linarith
  dsimp only [ang]
  rw [inner_neg_right]
  rcases lt_trichotomy ⟪p, w₀⟫ 0 with hn | hz | hp
  · split_ifs with h1 h2 <;> linarith
  · rw [hz] at hnorm ⊢
    have hneg1 : ⟪p, e₀⟫ = -1 := by nlinarith
    rw [neg_zero]
    split_ifs with h1
    · rw [hneg1, Real.arccos_neg_one]; ring
    · exact absurd le_rfl h1
  · split_ifs with h1 h2 <;> linarith

private lemma eq_of_cos_eq_sin_eq {α β : ℝ}
    (hα : α ∈ Set.Ico 0 (2 * Real.pi)) (hβ : β ∈ Set.Ico 0 (2 * Real.pi))
    (hc : Real.cos α = Real.cos β) (hs : Real.sin α = Real.sin β) : α = β := by
  have hzero_case : ∀ x y : ℝ, x ∈ Set.Icc 0 Real.pi → y ∈ Set.Ioo Real.pi (2 * Real.pi) →
      Real.cos x = Real.cos y → Real.sin x = Real.sin y → False := by
    intro x y hx hy hcx hsy
    have hy' : 2 * Real.pi - y ∈ Set.Icc 0 Real.pi := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hce : Real.cos x = Real.cos (2 * Real.pi - y) := by rw [cos_two_pi_sub, hcx]
    have hxy : x = 2 * Real.pi - y := Real.strictAntiOn_cos.injOn hx hy' hce
    have hsx : Real.sin x = -Real.sin y := by
      rw [hxy, Real.sin_two_pi_sub]
    have hs0 : Real.sin x = 0 := by linarith
    have hcsq : Real.cos x ^ 2 = 1 := by nlinarith [Real.cos_sq_add_sin_sq x]
    rcases eq_or_eq_neg_of_sq_eq_sq (Real.cos x) 1 (by linarith) with hc1 | hcm1
    · have hx0 : x = 0 := Real.strictAntiOn_cos.injOn hx ⟨le_rfl, Real.pi_pos.le⟩ (by simp [hc1])
      linarith [hy.2]
    · have hxpi : x = Real.pi := Real.strictAntiOn_cos.injOn hx ⟨Real.pi_pos.le, le_rfl⟩ (by simp [hcm1])
      linarith [hy.1]
  rcases le_or_gt α Real.pi with hα1 | hα2 <;> rcases le_or_gt β Real.pi with hβ1 | hβ2
  · exact Real.strictAntiOn_cos.injOn ⟨hα.1, hα1⟩ ⟨hβ.1, hβ1⟩ hc
  · exact False.elim (hzero_case α β ⟨hα.1, hα1⟩ ⟨hβ2, hβ.2⟩ hc hs)
  · exact False.elim (hzero_case β α ⟨hβ.1, hβ1⟩ ⟨hα2, hα.2⟩ hc.symm hs.symm)
  · have h2α : 2 * Real.pi - α ∈ Set.Icc 0 Real.pi := ⟨by linarith [hα.2], by linarith⟩
    have h2β : 2 * Real.pi - β ∈ Set.Icc 0 Real.pi := ⟨by linarith [hβ.2], by linarith⟩
    have hce : Real.cos (2 * Real.pi - α) = Real.cos (2 * Real.pi - β) := by
      rw [cos_two_pi_sub, cos_two_pi_sub, hc]
    have heq := Real.strictAntiOn_cos.injOn h2α h2β hce
    linarith

private lemma inner_eq_cos_sub {u e₀ w₀ p q : E} (hf : OrthoFrame u e₀ w₀)
    (hp_norm : ‖p‖ = 1) (hpu : ⟪p, u⟫ = 0)
    (hq_norm : ‖q‖ = 1) (hqu : ⟪q, u⟫ = 0) :
    ⟪p, q⟫ = Real.cos (ang e₀ w₀ p - ang e₀ w₀ q) := by
  obtain ⟨hcp, hsp, _⟩ := ang_spec hf hp_norm hpu
  obtain ⟨hcq, hsq, _⟩ := ang_spec hf hq_norm hqu
  rw [Real.cos_sub, hcp, hsp, hcq, hsq]
  have hpar := hf.parseval p q
  have hup : ⟪u, p⟫ = 0 := by rw [real_inner_comm]; exact hpu
  rw [← hpar, hup, real_inner_comm e₀ p, real_inner_comm w₀ p,
    real_inner_comm e₀ q, real_inner_comm w₀ q, zero_mul, zero_add]

private lemma refl_inner {u x : E} (hu : ‖u‖ = 1) :
    ⟪reflection u x, u⟫ = -⟪x, u⟫ := by
  dsimp [reflection]
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]; ring

private lemma refl_invol {u x : E} (hu : ‖u‖ = 1) :
    reflection u (reflection u x) = x := by
  dsimp only [reflection]
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow]; module

private lemma refl_eq_self_iff {u x : E} (hu : ‖u‖ = 1) :
    reflection u x = x ↔ ⟪x, u⟫ = 0 := by
  constructor
  · intro h
    have hi : ⟪reflection u x, u⟫ = ⟪x, u⟫ := congrArg (⟪·, u⟫) h
    rw [refl_inner hu] at hi; linarith
  · intro h0
    dsimp [reflection]; rw [h0, mul_zero, zero_smul, sub_zero]

private lemma pair_sum_symm_7 (X : Points 7) (hu : UnitPoints X) (F : ℝ → ℝ) :
    (∑ i : Fin 7, ∑ j : Fin 7, F ⟪X i, X j⟫) =
      7 * F 1 + 2 * ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j), F ⟪X i, X j⟫ := by
  have hs : ∀ i j : Fin 7, F ⟪X i, X j⟫ = F ⟪X j, X i⟫ := fun i j => by rw [real_inner_comm]
  have hd : ∀ i : Fin 7, F ⟪X i, X i⟫ = F 1 := fun i => by
    rw [real_inner_self_eq_norm_sq, hu i, one_pow]
  have hsp : ∀ i : Fin 7, (∑ j : Fin 7, F ⟪X i, X j⟫) =
      F 1 + (∑ j ∈ Finset.univ.filter (fun j => i < j), F ⟪X i, X j⟫) +
      (∑ j ∈ Finset.univ.filter (fun j => j < i), F ⟪X j, X i⟫) := by
    intro i
    rw [← Finset.add_sum_erase Finset.univ (fun j => F ⟪X i, X j⟫) (Finset.mem_univ i), hd i]
    have hsplit : (Finset.univ.erase i : Finset (Fin 7)) =
        Finset.univ.filter (fun j => i < j) ∪ Finset.univ.filter (fun j => j < i) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter, true_and]
      exact ⟨fun h => lt_or_gt_of_ne h.symm, fun h => by rcases h with h | h; exact h.ne'; exact h.ne⟩
    have hdisj2 : Disjoint (Finset.univ.filter (fun j => i < j)) (Finset.univ.filter (fun j => j < i)) := by
      rw [Finset.disjoint_filter]; intro j _ h1 h2; exact lt_asymm h1 h2
    rw [hsplit, Finset.sum_union hdisj2]
    have hswap : ∑ j ∈ Finset.univ.filter (fun j => j < i), F ⟪X i, X j⟫ =
        ∑ j ∈ Finset.univ.filter (fun j => j < i), F ⟪X j, X i⟫ :=
      Finset.sum_congr rfl fun j _ => hs i j
    rw [hswap]; ring
  simp_rw [hsp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have htr : ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => j < i), F ⟪X j, X i⟫ =
      ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j), F ⟪X i, X j⟫ := by
    simp only [Finset.sum_filter]; rw [Finset.sum_comm]
  rw [htr]; norm_num; ring

private lemma bl_sq_le_cut : ((bl_val : ℝ) / S_val) ^ 2 ≤ (1 - sevenCut) / 2 := by
  unfold bl_val S_val sevenCut; norm_num

private lemma b1_contradict_of_gt_bh {b0 b1 : ℝ}
    (hb0 : (bl_val : ℝ) / S_val ≤ b0) (hb1 : (bh_val : ℝ) / S_val < b1)
    (hb1_le : b1 ≤ 1)
    (hcs : (b0 * b1 - sevenCut) ^ 2 ≤ (1 - b0 ^ 2) * (1 - b1 ^ 2)) : False := by
  have hbl0 : 0 < (bl_val : ℝ) / S_val := by unfold bl_val S_val; norm_num
  have hbh0 : 0 < (bh_val : ℝ) / S_val := by unfold bh_val S_val; norm_num
  have h1 : (bl_val : ℝ) / S_val * ((bh_val : ℝ) / S_val) < b0 * b1 :=
    mul_lt_mul' hb0 hb1 hbh0.le (lt_of_lt_of_le hbl0 hb0)
  have hcut : sevenCut < (bl_val : ℝ) / S_val * ((bh_val : ℝ) / S_val) := by
    unfold bl_val bh_val S_val sevenCut; norm_num
  have hl : ((bl_val : ℝ) / S_val * ((bh_val : ℝ) / S_val) - sevenCut) ^ 2 < (b0 * b1 - sevenCut) ^ 2 :=
    pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
  have hr : (1 - b0 ^ 2) * (1 - b1 ^ 2) ≤ (1 - ((bl_val : ℝ) / S_val) ^ 2) * (1 - ((bh_val : ℝ) / S_val) ^ 2) := by
    have h0sq : ((bl_val : ℝ) / S_val) ^ 2 ≤ b0 ^ 2 := by nlinarith [hbl0, hb0]
    have h1sq : ((bh_val : ℝ) / S_val) ^ 2 ≤ b1 ^ 2 := by nlinarith [hbh0, hb1]
    have hnn1 : 0 ≤ 1 - b1 ^ 2 := by nlinarith [hb1_le, hbh0, hb1]
    have hnn2 : 0 ≤ 1 - ((bl_val : ℝ) / S_val) ^ 2 := by unfold bl_val S_val; norm_num
    nlinarith
  have hnum : (1 - ((bl_val : ℝ) / S_val) ^ 2) * (1 - ((bh_val : ℝ) / S_val) ^ 2) <
      ((bl_val : ℝ) / S_val * ((bh_val : ℝ) / S_val) - sevenCut) ^ 2 := by
    unfold bl_val bh_val S_val sevenCut; norm_num
  linarith

private lemma same_dir_gt_sevenCut {bi bj ri rj b1 : ℝ}
    (hbi0 : 0 ≤ bi) (hbi1 : bi ≤ b1) (hbj0 : 0 ≤ bj) (hbj1 : bj ≤ b1)
    (hri0 : 0 ≤ ri) (hrj0 : 0 ≤ rj)
    (hi : bi ^ 2 + ri ^ 2 = 1) (hj : bj ^ 2 + rj ^ 2 = 1)
    (hb1 : b1 ≤ (bh_val : ℝ) / S_val) :
    sevenCut < bi * bj + ri * rj := by
  have hri1 : ri ≤ 1 := by nlinarith [hi]
  have hrj1 : rj ≤ 1 := by nlinarith [hj]
  have hdiff_le : (bi * rj - ri * bj) ^ 2 ≤ b1 ^ 2 := by
    have h1 : 0 ≤ bi * rj := mul_nonneg hbi0 hrj0
    have h2 : 0 ≤ ri * bj := mul_nonneg hri0 hbj0
    have h1u : bi * rj ≤ b1 := by nlinarith
    have h2u : ri * bj ≤ b1 := by nlinarith
    nlinarith
  have hid : (bi * bj + ri * rj) ^ 2 + (bi * rj - ri * bj) ^ 2 = (bi ^ 2 + ri ^ 2) * (bj ^ 2 + rj ^ 2) := by ring
  rw [hi, hj, mul_one] at hid
  have hsq_ge : 1 - ((bh_val : ℝ) / S_val) ^ 2 ≤ (bi * bj + ri * rj) ^ 2 := by
    have hb1_sq : b1 ^ 2 ≤ ((bh_val : ℝ) / S_val) ^ 2 :=
      pow_le_pow_left₀ (le_trans hbi0 hbi1) hb1 2
    linarith
  have hcut_sq : sevenCut ^ 2 < 1 - ((bh_val : ℝ) / S_val) ^ 2 := by
    unfold bh_val S_val sevenCut; norm_num
  have hpos : 0 ≤ bi * bj + ri * rj := by positivity
  nlinarith [show 0 ≤ sevenCut by unfold sevenCut; norm_num]

private lemma sort_three (θ : Fin 3 → ℝ) (h01 : θ 0 ≠ θ 1) (h02 : θ 0 ≠ θ 2) (h12 : θ 1 ≠ θ 2) :
    ∃ (k₀ k₁ k₂ : Fin 3), k₀ ≠ k₁ ∧ k₀ ≠ k₂ ∧ k₁ ≠ k₂ ∧ θ k₀ < θ k₁ ∧ θ k₁ < θ k₂ := by
  rcases lt_or_gt_of_ne h01 with a | a <;>
  rcases lt_or_gt_of_ne h02 with b | b <;>
  rcases lt_or_gt_of_ne h12 with c | c
  · exact ⟨0, 1, 2, by decide, by decide, by decide, a, c⟩
  · exact ⟨0, 2, 1, by decide, by decide, by decide, b, c⟩
  · exfalso; linarith
  · exact ⟨2, 0, 1, by decide, by decide, by decide, b, a⟩
  · exact ⟨1, 0, 2, by decide, by decide, by decide, a, b⟩
  · exfalso; linarith
  · exact ⟨1, 2, 0, by decide, by decide, by decide, c, b⟩
  · exact ⟨2, 1, 0, by decide, by decide, by decide, c, a⟩

private lemma fin3_mem_of_ne {k₀ k₁ k₂ k : Fin 3}
    (h01 : k₀ ≠ k₁) (h02 : k₀ ≠ k₂) (h12 : k₁ ≠ k₂) : k = k₀ ∨ k = k₁ ∨ k = k₂ := by
  fin_cases k₀ <;> fin_cases k₁ <;> fin_cases k₂ <;> fin_cases k <;>
    simp only [ne_eq, not_true_eq_false, or_true, true_or] at h01 h02 h12 ⊢

private lemma nodup_list_inj {α : Type*} (L : List α) (hL : L.Nodup) :
    ∀ i j : Fin L.length, L[i] = L[j] → i = j := fun _ _ hij =>
  List.nodup_iff_injective_getElem.mp hL hij

private lemma symm_sum_perm7 (f : Fin 7 → Fin 7 → ℝ) (g : Fin 7 ≃ Fin 7)
    (hsym : ∀ a b : Fin 7, f a b = f b a)
    (hdiag : ∀ a : Fin 7, f a a = f 0 0)
    (s0 s1 s2 p0 sp0 p1 sp1 : Fin 7)
    (hg0 : g 0 = s0) (hg1 : g 1 = s1) (hg2 : g 2 = s2)
    (hg3 : g 3 = p0) (hg4 : g 4 = sp0) (hg5 : g 5 = p1) (hg6 : g 6 = sp1)
    (h_sp0 : f s0 sp0 = f s0 p0) (h_sp1 : f s1 sp0 = f s1 p0) (h_sp2 : f s2 sp0 = f s2 p0)
    (h_sp0' : f s0 sp1 = f s0 p1) (h_sp1' : f s1 sp1 = f s1 p1) (h_sp2' : f s2 sp1 = f s2 p1)
    (h_pp_ss : f sp0 sp1 = f p0 p1) (h_ps_sp : f sp0 p1 = f p0 sp1) :
    (∑ i : Fin 7, ∑ j : Fin 7, f i j) =
      7 * f 0 0 + 2 * (f p0 sp0 + f p1 sp1 +
        f s0 s1 + f s0 s2 + f s1 s2 +
        (2 * f s0 p0 + 2 * f s1 p0 + 2 * f s2 p0) +
        (2 * f s0 p1 + 2 * f s1 p1 + 2 * f s2 p1) +
        (2 * f p0 p1 + 2 * f p0 sp1)) := by
  have htot : (∑ i : Fin 7, ∑ j : Fin 7, f i j) =
      ∑ a : Fin 7, ∑ b : Fin 7, f (g a) (g b) := by
    rw [← g.sum_comp]
    refine Finset.sum_congr rfl fun a _ => (g.sum_comp (fun j => f (g a) j)).symm
  rw [htot]
  simp only [Fin.sum_univ_seven, hg0, hg1, hg2, hg3, hg4, hg5, hg6,
    hdiag, h_sp0, h_sp1, h_sp2, h_sp0', h_sp1', h_sp2', h_pp_ss, h_ps_sp]
  rw [hsym s1 s0, hsym s2 s0, hsym s2 s1,
    hsym p0 s0, hsym p0 s1, hsym p0 s2,
    hsym sp0 s0, hsym sp0 s1, hsym sp0 s2,
    hsym p1 s0, hsym p1 s1, hsym p1 s2,
    hsym sp1 s0, hsym sp1 s1, hsym sp1 s2,
    hsym p1 p0, hsym sp1 p0, hsym p1 sp0, hsym sp1 sp0,
    hsym sp0 p0, hsym sp1 p1,
    h_sp0, h_sp1, h_sp2, h_sp0', h_sp1', h_sp2', h_pp_ss, h_ps_sp]
  ring

private lemma m631_hpi_dif (x y : ℝ) (hpi : Real.pi ≠ 0) :
    Real.pi * (x / Real.pi - y / Real.pi) = x - y := by
  rw [mul_sub, mul_div_cancel₀ _ hpi, mul_div_cancel₀ _ hpi]

private lemma sum_univ_10 (f : Fin 10 → ℝ) :
    (∑ i : Fin 10, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  have h : (Finset.univ : Finset (Fin 10)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
  rw [h]; simp [Finset.sum_insert, Finset.sum_singleton, add_assoc]

private lemma final_of_seq_work
    (X : Points 7) (hUnit : ∀ i : Fin 7, ‖X i‖ = 1)
    (hMax_ne : ∀ {i j : Fin 7}, i ≠ j → ⟪X i, X j⟫ ≤ sevenCut)
    (u : E) (σ : Fin 7 → Fin 7) (hσ_inner : ∀ i, ⟪X (σ i), u⟫ = -⟪X i, u⟫)
    (f₀ f₁ f₂ p₀ p₁ : Fin 7) (b0 b1 : ℝ)
    (hb0_eq : b0 = ⟪X p₀, u⟫) (hb1_eq : b1 = ⟪X p₁, u⟫)
    (hb0_pos : 0 < b0) (hb01 : b0 ≤ b1)
    (hb0_lo : (bl_val : ℝ) ≤ (S_val : ℝ) * b0) (hb1_hi : (S_val : ℝ) * b1 ≤ (bh_val : ℝ))
    (hp01 : p₀ ≠ p₁)
    (hp0_pair_ne : p₀ ≠ σ p₀) (hp1_pair_ne : p₁ ≠ σ p₁)
    (hp0_sp1_ne : p₀ ≠ σ p₁) (hp1_sp0_ne : p₁ ≠ σ p₀) (hsp0_sp1_ne : σ p₀ ≠ σ p₁)
    (hf_u : ∀ f ∈ ({f₀, f₁, f₂} : Finset (Fin 7)), ⟪X f, u⟫ = 0)
    (hpair_dot : ∀ (i : Fin 7) (b : ℝ), ⟪X i, u⟫ = b → ⟪X i, X (σ i)⟫ = 1 - 2 * b ^ 2)
    (hdot_split : ∀ i j : Fin 7,
      ⟪X i, X j⟫ = ⟪X i - ⟪X i, u⟫ • u, X j - ⟪X j, u⟫ • u⟫ + ⟪X i, u⟫ * ⟪X j, u⟫)
    (hdot_spair : ∀ i j : Fin 7,
      ⟪X i, X (σ j)⟫ = ⟪X i - ⟪X i, u⟫ • u, X j - ⟪X j, u⟫ • u⟫ - ⟪X i, u⟫ * ⟪X j, u⟫)
    (hdot_spair2 : ∀ i j : Fin 7,
      ⟪X (σ i), X (σ j)⟫ = ⟪X i - ⟪X i, u⟫ • u, X j - ⟪X j, u⟫ • u⟫ + ⟪X i, u⟫ * ⟪X j, u⟫)
    (wh : Fin 7 → E)
    (hwh_props : ∀ i ∈ ({f₀, f₁, f₂, p₀, p₁} : Finset (Fin 7)),
      ‖wh i‖ = 1 ∧ ⟪wh i, u⟫ = 0 ∧
      X i - ⟪X i, u⟫ • u = Real.sqrt (1 - ⟪X i, u⟫ ^ 2) • wh i)
    (oi : Fin 2) (e₀ w₁ : E) (hf₁ : OrthoFrame u e₀ w₁) (seq : Fin 5 → Fin 7)
    (hseq_inj : Function.Injective seq)
    (hF : ∀ m : Fin 5, orderPIdx oi m = none → seq m ∈ ({f₀, f₁, f₂} : Finset (Fin 7)))
    (hP0 : ∀ m : Fin 5, orderPIdx oi m = some 0 → seq m = p₀)
    (hP1 : ∀ m : Fin 5, orderPIdx oi m = some 1 → seq m = p₁)
    (h0 : ang e₀ w₁ (wh (seq 0)) = 0)
    (hmono : Monotone (fun m => ang e₀ w₁ (wh (seq m)) / Real.pi))
    (h4 : ang e₀ w₁ (wh (seq 4)) / Real.pi ≤ 2) :
    sevenBudget < Energy (dot softSeven) X := by
  have hpi_pos := Real.pi_pos
  let φ : Fin 5 → ℝ := fun m => ang e₀ w₁ (wh (seq m)) / Real.pi
  have hseq_mem : ∀ m : Fin 5, seq m ∈ ({f₀, f₁, f₂, p₀, p₁} : Finset (Fin 7)) := fun m => by
    rcases hpo : orderPIdx oi m with _ | pm
    · have := hF m hpo
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with h | h | h <;> simp [h]
    · fin_cases pm
      · simp [hP0 m hpo]
      · simp [hP1 m hpo]
  have horderB_eq : ∀ m : Fin 5, orderB oi b0 b1 m = ⟪X (seq m), u⟫ := fun m => by
    unfold orderB
    rcases hpo : orderPIdx oi m with _ | pm
    · simp only; exact (hf_u (seq m) (hF m hpo)).symm
    · fin_cases pm
      · simp [hP0 m hpo, hb0_eq]
      · simp [hP1 m hpo, hb1_eq]
  have hvc : ValidMirrorConfig oi b0 b1 φ := by
    refine ⟨hb0_lo, hb01, hb1_hi, by simp [φ, h0], hmono, h4, fun e => ?_⟩
    dsimp only
    let m1 := edgeI1 e
    let m2 := edgeI2 e
    have hm12 : m1 < m2 := by fin_cases e <;> simp [m1, m2, edgeI1, edgeI2]
    have hseq12 : seq m1 ≠ seq m2 := fun h => hm12.ne (hseq_inj h)
    have hsp1 := hwh_props (seq m1) (hseq_mem m1)
    have hsp2 := hwh_props (seq m2) (hseq_mem m2)
    have hpi_dif : Real.pi * (φ m2 - φ m1) = ang e₀ w₁ (wh (seq m2)) - ang e₀ w₁ (wh (seq m1)) :=
      m631_hpi_dif _ _ hpi_pos.ne'
    rw [hpi_dif, ← inner_eq_cos_sub hf₁ hsp2.1 hsp2.2.1 hsp1.1 hsp1.2.1, real_inner_comm (wh (seq m1)) (wh (seq m2))]
    rw [horderB_eq m1, horderB_eq m2]
    have hdot := hMax_ne hseq12
    rw [hdot_split (seq m1) (seq m2), hsp1.2.2, hsp2.2.2, real_inner_smul_left, real_inner_smul_right] at hdot
    linarith
  have hsound : sevenBudget < orbitEnergy oi b0 b1 φ := by
    fin_cases oi
    · exact m631_root0_sound ⟨hb0_lo, hb01, hb1_hi⟩ hvc
    · exact m631_root1_sound ⟨hb0_lo, hb01, hb1_hi⟩ hvc
  have henergy_eq : Energy (dot softSeven) X = orbitEnergy oi b0 b1 φ := by
    have hsum_X := pair_sum_symm_7 X hUnit softSeven
    have hperm_pair : ∀ (s0 s1 s2 : Fin 7)
        (hs0 : s0 ∈ ({f₀, f₁, f₂} : Finset (Fin 7)))
        (hs1 : s1 ∈ ({f₀, f₁, f₂} : Finset (Fin 7)))
        (hs2 : s2 ∈ ({f₀, f₁, f₂} : Finset (Fin 7)))
        (hs01 : s0 ≠ s1) (hs02 : s0 ≠ s2) (hs12 : s1 ≠ s2),
        Energy (dot softSeven) X =
          softSeven (1 - 2 * b0 ^ 2) + softSeven (1 - 2 * b1 ^ 2) +
          softSeven ⟪X s0, X s1⟫ + softSeven ⟪X s0, X s2⟫ + softSeven ⟪X s1, X s2⟫ +
          (2 * softSeven ⟪X s0, X p₀⟫ + 2 * softSeven ⟪X s1, X p₀⟫ + 2 * softSeven ⟪X s2, X p₀⟫) +
          (2 * softSeven ⟪X s0, X p₁⟫ + 2 * softSeven ⟪X s1, X p₁⟫ + 2 * softSeven ⟪X s2, X p₁⟫) +
          (2 * softSeven ⟪X p₀, X p₁⟫ + 2 * softSeven ⟪X p₀, X (σ p₁)⟫) := by
      intro s0 s1 s2 hs0 hs1 hs2 hs01 hs02 hs12
      let L : List (Fin 7) := [s0, s1, s2, p₀, σ p₀, p₁, σ p₁]
      have hlenL : L.length = 7 := rfl
      let g : Fin 7 → Fin 7 := fun a => L[a.1]'(by rw [hlenL]; exact a.2)
      have hnodup : L.Nodup := by
        have hus0 : ⟪X s0, u⟫ = 0 := hf_u s0 hs0
        have hus1 : ⟪X s1, u⟫ = 0 := hf_u s1 hs1
        have hus2 : ⟪X s2, u⟫ = 0 := hf_u s2 hs2
        have hn_p0 : ∀ s, ⟪X s, u⟫ = 0 → s ≠ p₀ := fun s hs heq => by rw [heq, ← hb0_eq] at hs; linarith
        have hn_p1 : ∀ s, ⟪X s, u⟫ = 0 → s ≠ p₁ := fun s hs heq => by rw [heq, ← hb1_eq] at hs; linarith
        have hn_sp0 : ∀ s, ⟪X s, u⟫ = 0 → s ≠ σ p₀ := fun s hs heq => by rw [heq, hσ_inner, ← hb0_eq] at hs; linarith
        have hn_sp1 : ∀ s, ⟪X s, u⟫ = 0 → s ≠ σ p₁ := fun s hs heq => by rw [heq, hσ_inner, ← hb1_eq] at hs; linarith
        simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          not_or, not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨hs01, hs02, hn_p0 s0 hus0, hn_sp0 s0 hus0, hn_p1 s0 hus0, hn_sp1 s0 hus0⟩,
          ⟨hs12, hn_p0 s1 hus1, hn_sp0 s1 hus1, hn_p1 s1 hus1, hn_sp1 s1 hus1⟩,
          ⟨hn_p0 s2 hus2, hn_sp0 s2 hus2, hn_p1 s2 hus2, hn_sp1 s2 hus2⟩,
          ⟨hp0_pair_ne, hp01, hp0_sp1_ne⟩,
          ⟨hp1_sp0_ne.symm, hsp0_sp1_ne⟩, hp1_pair_ne⟩
      have hg_inj : Function.Injective g := fun a b hab =>
        Fin.ext (Fin.val_eq_of_eq (nodup_list_inj L hnodup ⟨a.1, by rw [hlenL]; exact a.2⟩
          ⟨b.1, by rw [hlenL]; exact b.2⟩ hab))
      have hbij : Function.Bijective g := Finite.injective_iff_bijective.mp hg_inj
      let τ : Fin 7 ≃ Fin 7 := Equiv.ofBijective g hbij
      have hg0 : τ 0 = s0 := rfl
      have hg1 : τ 1 = s1 := rfl
      have hg2 : τ 2 = s2 := rfl
      have hg3 : τ 3 = p₀ := rfl
      have hg4 : τ 4 = σ p₀ := rfl
      have hg5 : τ 5 = p₁ := rfl
      have hg6 : τ 6 = σ p₁ := rfl
      have hsp_eq : ∀ (s p : Fin 7), ⟪X s, u⟫ = 0 → ⟪X s, X (σ p)⟫ = ⟪X s, X p⟫ := fun s p hsu => by
        rw [hdot_spair, hdot_split, hsu, zero_mul, sub_zero, add_zero]
      have hpp_ss : ⟪X (σ p₀), X (σ p₁)⟫ = ⟪X p₀, X p₁⟫ := by rw [hdot_spair2, hdot_split]
      have hps_sp : ⟪X (σ p₀), X p₁⟫ = ⟪X p₀, X (σ p₁)⟫ := by
        rw [real_inner_comm (X p₁) (X (σ p₀)), hdot_spair p₁ p₀, hdot_spair p₀ p₁,
          real_inner_comm (X p₀ - ⟪X p₀, u⟫ • u) (X p₁ - ⟪X p₁, u⟫ • u), mul_comm ⟪X p₁, u⟫]
      have hp0s : ⟪X p₀, X (σ p₀)⟫ = 1 - 2 * b0 ^ 2 := hpair_dot p₀ b0 hb0_eq.symm
      have hp1s : ⟪X p₁, X (σ p₁)⟫ = 1 - 2 * b1 ^ 2 := hpair_dot p₁ b1 hb1_eq.symm
      let f : Fin 7 → Fin 7 → ℝ := fun i j => softSeven ⟪X i, X j⟫
      have hsym_f : ∀ a b : Fin 7, f a b = f b a := fun a b => by dsimp [f]; rw [real_inner_comm]
      have hdiag_f : ∀ a : Fin 7, f a a = f 0 0 := fun a => by
        dsimp [f]; rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hUnit a, hUnit 0]
      have hsum_f := symm_sum_perm7 f τ hsym_f hdiag_f s0 s1 s2 p₀ (σ p₀) p₁ (σ p₁)
        hg0 hg1 hg2 hg3 hg4 hg5 hg6
        (by dsimp [f]; rw [hsp_eq s0 p₀ (hf_u s0 hs0)])
        (by dsimp [f]; rw [hsp_eq s1 p₀ (hf_u s1 hs1)])
        (by dsimp [f]; rw [hsp_eq s2 p₀ (hf_u s2 hs2)])
        (by dsimp [f]; rw [hsp_eq s0 p₁ (hf_u s0 hs0)])
        (by dsimp [f]; rw [hsp_eq s1 p₁ (hf_u s1 hs1)])
        (by dsimp [f]; rw [hsp_eq s2 p₁ (hf_u s2 hs2)])
        (by dsimp [f]; rw [hpp_ss])
        (by dsimp [f]; rw [hps_sp])
      dsimp [f] at hsum_f
      rw [hsum_f, show ⟪X (0 : Fin 7), X 0⟫ = 1 by rw [real_inner_self_eq_norm_sq, hUnit 0, one_pow],
        hp0s, hp1s] at hsum_X
      have hE : Energy (dot softSeven) X =
          ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j), softSeven ⟪X i, X j⟫ := rfl
      rw [← hE] at hsum_X
      linarith
    have h_orb_dot : ∀ i j : Fin 5,
        let bi := ⟪X (seq i), u⟫; let bj := ⟪X (seq j), u⟫
        let ri := Real.sqrt (1 - bi ^ 2); let rj := Real.sqrt (1 - bj ^ 2)
        let cs := Real.cos (Real.pi * (φ j - φ i))
        ⟪X (seq i), X (seq j)⟫ = ri * rj * cs + bi * bj ∧
        (i < j → ⟪X (seq i), X (σ (seq j))⟫ = ri * rj * cs - bi * bj) := fun i j => by
      intro bi bj ri rj cs
      have hsi := hwh_props (seq i) (hseq_mem i)
      have hsj := hwh_props (seq j) (hseq_mem j)
      have hcs : cs = ⟪wh (seq i), wh (seq j)⟫ := by
        dsimp [cs, φ]
        have hpi_dif : Real.pi * (ang e₀ w₁ (wh (seq j)) / Real.pi - ang e₀ w₁ (wh (seq i)) / Real.pi) =
            ang e₀ w₁ (wh (seq j)) - ang e₀ w₁ (wh (seq i)) := m631_hpi_dif _ _ hpi_pos.ne'
        rw [hpi_dif, ← inner_eq_cos_sub hf₁ hsj.1 hsj.2.1 hsi.1 hsi.2.1, real_inner_comm]
      have h1 : ⟪X (seq i), X (seq j)⟫ = ri * rj * cs + bi * bj := by
        rw [hdot_split, hsi.2.2, hsj.2.2, real_inner_smul_left, real_inner_smul_right, ← hcs]; ring
      refine ⟨h1, fun _ => ?_⟩
      rw [hdot_spair, hsi.2.2, hsj.2.2, real_inner_smul_left, real_inner_smul_right, ← hcs]; ring
    fin_cases oi
    · have h0F := hF 0 rfl; have h1F := hF 1 rfl; have h2F := hF 2 rfl
      have h3P := hP0 3 rfl; have h4P := hP1 4 rfl
      have h01 : seq 0 ≠ seq 1 := fun h => by exact (by decide : (0 : Fin 5) ≠ 1) (hseq_inj h)
      have h02 : seq 0 ≠ seq 2 := fun h => by exact (by decide : (0 : Fin 5) ≠ 2) (hseq_inj h)
      have h12 : seq 1 ≠ seq 2 := fun h => by exact (by decide : (1 : Fin 5) ≠ 2) (hseq_inj h)
      rw [hperm_pair (seq 0) (seq 1) (seq 2) h0F h1F h2F h01 h02 h12]
      unfold orbitEnergy
      rw [sum_univ_10]
      dsimp [edgeI1, edgeI2, orderB, orderPIdx, orderW, isP, epairR]
      simp only [Fin.reduceEq, ite_true, ite_false]
      have e01 := (h_orb_dot 0 1).1
      have e02 := (h_orb_dot 0 2).1
      have e12 := (h_orb_dot 1 2).1
      have e03 := (h_orb_dot 0 3).1
      have e13 := (h_orb_dot 1 3).1
      have e23 := (h_orb_dot 2 3).1
      have e04 := (h_orb_dot 0 4).1
      have e14 := (h_orb_dot 1 4).1
      have e24 := (h_orb_dot 2 4).1
      have e34 := h_orb_dot 3 4
      simp only [hf_u (seq 0) h0F, hf_u (seq 1) h1F, hf_u (seq 2) h2F, h3P, h4P, ← hb0_eq, ← hb1_eq] at e01 e02 e12 e03 e13 e23 e04 e14 e24 e34
      simp only [zero_pow (by decide : 2 ≠ 0), sub_zero, Real.sqrt_one, one_mul, mul_zero, add_zero, sub_zero] at e01 e02 e12 e03 e13 e23 e04 e14 e24
      rw [e01, e02, e12, e03, e13, e23, e04, e14, e24, e34.1, e34.2 (by decide)]
      norm_num [Real.sqrt_one]; ring
    · have h0F := hF 0 rfl; have h2F := hF 2 rfl; have h3F := hF 3 rfl
      have h1P := hP0 1 rfl; have h4P := hP1 4 rfl
      have h02 : seq 0 ≠ seq 2 := fun h => by exact (by decide : (0 : Fin 5) ≠ 2) (hseq_inj h)
      have h03 : seq 0 ≠ seq 3 := fun h => by exact (by decide : (0 : Fin 5) ≠ 3) (hseq_inj h)
      have h23 : seq 2 ≠ seq 3 := fun h => by exact (by decide : (2 : Fin 5) ≠ 3) (hseq_inj h)
      rw [hperm_pair (seq 0) (seq 2) (seq 3) h0F h2F h3F h02 h03 h23]
      unfold orbitEnergy
      rw [sum_univ_10]
      dsimp [edgeI1, edgeI2, orderB, orderPIdx, orderW, isP, epairR]
      simp only [Fin.reduceEq, ite_true, ite_false]
      have e02 := (h_orb_dot 0 2).1
      have e03 := (h_orb_dot 0 3).1
      have e23 := (h_orb_dot 2 3).1
      have e01 := (h_orb_dot 0 1).1
      have e12 := (h_orb_dot 1 2).1
      have e13 := (h_orb_dot 1 3).1
      have e04 := (h_orb_dot 0 4).1
      have e24 := (h_orb_dot 2 4).1
      have e34 := (h_orb_dot 3 4).1
      have e14 := h_orb_dot 1 4
      simp only [hf_u (seq 0) h0F, hf_u (seq 2) h2F, hf_u (seq 3) h3F, h1P, h4P, ← hb0_eq, ← hb1_eq] at e02 e03 e23 e01 e12 e13 e04 e24 e34 e14
      simp only [zero_pow (by decide : 2 ≠ 0), sub_zero, Real.sqrt_one, one_mul, mul_zero, add_zero, sub_zero] at e02 e03 e23 e01 e12 e13 e04 e24 e34
      rw [real_inner_comm (X p₀) (X (seq 2)), real_inner_comm (X p₀) (X (seq 3)),
        e02, e03, e23, e01, e12, e13, e04, e24, e34, e14.1, e14.2 (by decide),
        show Real.cos (Real.pi * (φ 2 - φ 1)) = Real.cos (Real.pi * (φ 1 - φ 2)) by
          rw [show Real.pi * (φ 2 - φ 1) = -(Real.pi * (φ 1 - φ 2)) by ring, Real.cos_neg],
        show Real.cos (Real.pi * (φ 3 - φ 1)) = Real.cos (Real.pi * (φ 1 - φ 3)) by
          rw [show Real.pi * (φ 3 - φ 1) = -(Real.pi * (φ 1 - φ 3)) by ring, Real.cos_neg]]
      norm_num [Real.sqrt_one]; ring
  rw [henergy_eq]; exact hsound

private def vec5 (x0 x1 x2 x3 x4 : ℝ) (m : Fin 5) : ℝ :=
  if m.1 = 0 then x0 else if m.1 = 1 then x1 else if m.1 = 2 then x2 else if m.1 = 3 then x3 else x4

private lemma mono5_of_le {x0 x1 x2 x3 x4 : ℝ}
    (h01 : x0 ≤ x1) (h12 : x1 ≤ x2) (h23 : x2 ≤ x3) (h34 : x3 ≤ x4) :
    Monotone (fun m : Fin 5 => vec5 x0 x1 x2 x3 x4 m / Real.pi) := fun i j hij => by
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  have hle : ∀ a b : ℕ, a ≤ b → ∀ ha : a < 5, ∀ hb : b < 5,
      vec5 x0 x1 x2 x3 x4 ⟨a, ha⟩ ≤ vec5 x0 x1 x2 x3 x4 ⟨b, hb⟩ := by
    intro a b hab
    induction hab with
    | refl => intro ha hb; exact le_rfl
    | @step b h ih =>
      intro ha hb
      refine le_trans (ih ha (by omega)) ?_
      rcases b with _ | _ | _ | _ | _ <;>
        first | exact h01 | exact h12 | exact h23 | exact h34 | omega
  exact hle i.1 j.1 hij i.2 j.2

private lemma mem5_p0 {a b c d e : Fin 7} : d ∈ ({a, b, c, d, e} : Finset (Fin 7)) := by simp
private lemma mem5_p1 {a b c d e : Fin 7} : e ∈ ({a, b, c, d, e} : Finset (Fin 7)) := by simp

private lemma case0_of_frame {P : Prop}
    (u : E) (f₀ f₁ f₂ p₀ p₁ : Fin 7) (hp01 : p₀ ≠ p₁)
    (wh : Fin 7 → E)
    (hwh_props : ∀ i ∈ ({f₀, f₁, f₂, p₀, p₁} : Finset (Fin 7)),
      ‖wh i‖ = 1 ∧ ⟪wh i, u⟫ = 0)
    (fs : Fin 3 → Fin 7)
    (hfs_mem : ∀ k : Fin 3, fs k ∈ ({f₀, f₁, f₂, p₀, p₁} : Finset (Fin 7)))
    (hfs_p0_ne : ∀ k : Fin 3, fs k ≠ p₀) (hfs_p1_ne : ∀ k : Fin 3, fs k ≠ p₁)
    (hfs_ne : ∀ {k l : Fin 3}, k ≠ l → fs k ≠ fs l)
    (hfs_u_mem : ∀ k, fs k ∈ ({f₀, f₁, f₂} : Finset (Fin 7)))
    (w₀ : E) (hf_w0 : OrthoFrame u (wh p₀) w₀)
    (k₀ k₁ k₂ : Fin 3) (hk01 : k₀ ≠ k₁) (hk02 : k₀ ≠ k₂) (hk12 : k₁ ≠ k₂)
    (hlt_f01 : ang (wh p₀) w₀ (wh (fs k₀)) < ang (wh p₀) w₀ (wh (fs k₁)))
    (hlt_f12 : ang (wh p₀) w₀ (wh (fs k₁)) < ang (wh p₀) w₀ (wh (fs k₂)))
    (hα1_pos : 0 < ang (wh p₀) w₀ (wh p₁))
    (hθf_pos : ∀ k, 0 < ang (wh p₀) w₀ (wh (fs k)))
    (hθf_lt : ∀ k, ang (wh p₀) w₀ (wh (fs k)) < 2 * Real.pi)
    (hne_f_p1 : ∀ k, ang (wh p₀) w₀ (wh (fs k)) ≠ ang (wh p₀) w₀ (wh p₁))
    (hrot_ang : ∀ {δ : E}, ‖δ‖ = 1 → ⟪δ, u⟫ = 0 →
      ∃ w₁ : E, OrthoFrame u δ w₁ ∧ ∀ {q : E}, ‖q‖ = 1 → ⟪q, u⟫ = 0 →
        ang δ w₁ q = if ang (wh p₀) w₀ δ ≤ ang (wh p₀) w₀ q
          then ang (wh p₀) w₀ q - ang (wh p₀) w₀ δ
          else 2 * Real.pi + ang (wh p₀) w₀ q - ang (wh p₀) w₀ δ)
    (hfinal_of_seq : ∀ (oi : Fin 2) (e₀ w₁ : E), OrthoFrame u e₀ w₁ → ∀ (seq : Fin 5 → Fin 7),
      Function.Injective seq →
      (∀ m : Fin 5, orderPIdx oi m = none → seq m ∈ ({f₀, f₁, f₂} : Finset (Fin 7))) →
      (∀ m : Fin 5, orderPIdx oi m = some 0 → seq m = p₀) →
      (∀ m : Fin 5, orderPIdx oi m = some 1 → seq m = p₁) →
      ang e₀ w₁ (wh (seq 0)) = 0 →
      Monotone (fun m => ang e₀ w₁ (wh (seq m)) / Real.pi) →
      ang e₀ w₁ (wh (seq 4)) / Real.pi ≤ 2 → P)
    (hA0 : (Finset.univ.filter (fun k : Fin 3 =>
      ang (wh p₀) w₀ (wh (fs k)) < ang (wh p₀) w₀ (wh p₁))).card = 0) : P := by
  let θ_f : Fin 3 → ℝ := fun k => ang (wh p₀) w₀ (wh (fs k))
  let α₁ : ℝ := ang (wh p₀) w₀ (wh p₁)
  have hpi_pos := Real.pi_pos
  have h_all_gt : ∀ k : Fin 3, α₁ < θ_f k := fun k => by
    have hnot : k ∉ Finset.univ.filter (fun k : Fin 3 => ang (wh p₀) w₀ (wh (fs k)) < α₁) := by
      rw [Finset.card_eq_zero.mp hA0]; simp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    exact lt_of_le_of_ne hnot (hne_f_p1 k).symm
  obtain ⟨w₁, hf₁, hrot⟩ := hrot_ang (hwh_props (fs k₀) (hfs_mem k₀)).1 (hwh_props (fs k₀) (hfs_mem k₀)).2
  let L : List (Fin 7) := [fs k₀, fs k₁, fs k₂, p₀, p₁]
  have hlenL : L.length = 5 := rfl
  let seq : Fin 5 → Fin 7 := fun m => L[m.1]'(by rw [hlenL]; exact m.2)
  have hnodup : L.Nodup := by
    simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hfs_ne hk01, hfs_ne hk02, hfs_p0_ne k₀, hfs_p1_ne k₀⟩,
      ⟨hfs_ne hk12, hfs_p0_ne k₁, hfs_p1_ne k₁⟩,
      ⟨hfs_p0_ne k₂, hfs_p1_ne k₂⟩, hp01⟩
  have hseq_inj : Function.Injective seq := fun a b hab =>
    Fin.ext (Fin.val_eq_of_eq (nodup_list_inj L hnodup ⟨a.1, by rw [hlenL]; exact a.2⟩
      ⟨b.1, by rw [hlenL]; exact b.2⟩ hab))
  have h0 : ang (wh (fs k₀)) w₁ (wh (seq 0)) = 0 := by
    change ang (wh (fs k₀)) w₁ (wh (fs k₀)) = 0; exact ang_self hf₁
  have h_a1 : ang (wh (fs k₀)) w₁ (wh (fs k₁)) = θ_f k₁ - θ_f k₀ := by
    have hp1 := hwh_props (fs k₁) (hfs_mem k₁)
    rw [hrot hp1.1 hp1.2]
    split_ifs with h
    · rfl
    · exact absurd hlt_f01.le h
  have h_a2 : ang (wh (fs k₀)) w₁ (wh (fs k₂)) = θ_f k₂ - θ_f k₀ := by
    have hp2 := hwh_props (fs k₂) (hfs_mem k₂)
    rw [hrot hp2.1 hp2.2]
    split_ifs with h
    · rfl
    · exact absurd (lt_trans hlt_f01 hlt_f12).le h
  have h_a3 : ang (wh (fs k₀)) w₁ (wh p₀) = 2 * Real.pi - θ_f k₀ := by
    have hp3 := hwh_props p₀ mem5_p0
    rw [hrot hp3.1 hp3.2, ang_self hf_w0]
    split_ifs with h
    · exact absurd h (not_le.mpr (hθf_pos k₀))
    · dsimp only [θ_f]; ring
  have h_a4 : ang (wh (fs k₀)) w₁ (wh p₁) = 2 * Real.pi + α₁ - θ_f k₀ := by
    have hp4 := hwh_props p₁ mem5_p1
    rw [hrot hp4.1 hp4.2]
    split_ifs with h
    · exact absurd h (not_le.mpr (h_all_gt k₀))
    · rfl
  have hmono : Monotone (fun m => ang (wh (fs k₀)) w₁ (wh (seq m)) / Real.pi) := by
    have hm := mono5_of_le (x0 := 0) (x1 := θ_f k₁ - θ_f k₀) (x2 := θ_f k₂ - θ_f k₀)
      (x3 := 2 * Real.pi - θ_f k₀) (x4 := 2 * Real.pi + α₁ - θ_f k₀)
      (by linarith) (by linarith) (by linarith [hθf_lt k₂]) (by linarith [hα1_pos])
    have hval : ∀ m : Fin 5,
        ang (wh (fs k₀)) w₁ (wh (seq m)) =
          vec5 0 (θ_f k₁ - θ_f k₀) (θ_f k₂ - θ_f k₀) (2 * Real.pi - θ_f k₀) (2 * Real.pi + α₁ - θ_f k₀) m := by
      intro m
      fin_cases m <;> [exact h0; exact h_a1; exact h_a2; exact h_a3; exact h_a4]
    intro a b hab
    dsimp only
    rw [hval a, hval b]
    exact hm hab
  have h4 : ang (wh (fs k₀)) w₁ (wh (seq 4)) / Real.pi ≤ 2 := by
    change ang (wh (fs k₀)) w₁ (wh p₁) / Real.pi ≤ 2
    rw [div_le_iff₀ hpi_pos]
    linarith [h_a4, h_all_gt k₀]
  exact hfinal_of_seq 0 (wh (fs k₀)) w₁ hf₁ seq hseq_inj
    (fun m hm => by fin_cases m <;> first | exact hfs_u_mem _ | exact absurd hm (by decide))
    (fun m hm => by fin_cases m <;> first | rfl | exact absurd hm (by decide))
    (fun m hm => by fin_cases m <;> first | rfl | exact absurd hm (by decide))
    h0 hmono h4

private lemma case2_of_frame {P : Prop}
    (u : E) (f₀ f₁ f₂ p₀ p₁ : Fin 7) (hp01 : p₀ ≠ p₁)
    (wh : Fin 7 → E)
    (hwh_props : ∀ i ∈ ({f₀, f₁, f₂, p₀, p₁} : Finset (Fin 7)),
      ‖wh i‖ = 1 ∧ ⟪wh i, u⟫ = 0)
    (fs : Fin 3 → Fin 7)
    (hfs_mem : ∀ k : Fin 3, fs k ∈ ({f₀, f₁, f₂, p₀, p₁} : Finset (Fin 7)))
    (hfs_p0_ne : ∀ k : Fin 3, fs k ≠ p₀) (hfs_p1_ne : ∀ k : Fin 3, fs k ≠ p₁)
    (hfs_ne : ∀ {k l : Fin 3}, k ≠ l → fs k ≠ fs l)
    (hfs_u_mem : ∀ k, fs k ∈ ({f₀, f₁, f₂} : Finset (Fin 7)))
    (w₀ : E) (hf_w0 : OrthoFrame u (wh p₀) w₀)
    (k₀ k₁ k₂ : Fin 3) (hk01 : k₀ ≠ k₁) (hk02 : k₀ ≠ k₂) (hk12 : k₁ ≠ k₂)
    (hlt_f01 : ang (wh p₀) w₀ (wh (fs k₀)) < ang (wh p₀) w₀ (wh (fs k₁)))
    (hlt_f12 : ang (wh p₀) w₀ (wh (fs k₁)) < ang (wh p₀) w₀ (wh (fs k₂)))
    (hθf_pos : ∀ k, 0 < ang (wh p₀) w₀ (wh (fs k)))
    (hθf_lt : ∀ k, ang (wh p₀) w₀ (wh (fs k)) < 2 * Real.pi)
    (hne_f_p1 : ∀ k, ang (wh p₀) w₀ (wh (fs k)) ≠ ang (wh p₀) w₀ (wh p₁))
    (hrot_ang : ∀ {δ : E}, ‖δ‖ = 1 → ⟪δ, u⟫ = 0 →
      ∃ w₁ : E, OrthoFrame u δ w₁ ∧ ∀ {q : E}, ‖q‖ = 1 → ⟪q, u⟫ = 0 →
        ang δ w₁ q = if ang (wh p₀) w₀ δ ≤ ang (wh p₀) w₀ q
          then ang (wh p₀) w₀ q - ang (wh p₀) w₀ δ
          else 2 * Real.pi + ang (wh p₀) w₀ q - ang (wh p₀) w₀ δ)
    (hfinal_of_seq : ∀ (oi : Fin 2) (e₀ w₁ : E), OrthoFrame u e₀ w₁ → ∀ (seq : Fin 5 → Fin 7),
      Function.Injective seq →
      (∀ m : Fin 5, orderPIdx oi m = none → seq m ∈ ({f₀, f₁, f₂} : Finset (Fin 7))) →
      (∀ m : Fin 5, orderPIdx oi m = some 0 → seq m = p₀) →
      (∀ m : Fin 5, orderPIdx oi m = some 1 → seq m = p₁) →
      ang e₀ w₁ (wh (seq 0)) = 0 →
      Monotone (fun m => ang e₀ w₁ (wh (seq m)) / Real.pi) →
      ang e₀ w₁ (wh (seq 4)) / Real.pi ≤ 2 → P)
    (hA2 : (Finset.univ.filter (fun k : Fin 3 =>
      ang (wh p₀) w₀ (wh (fs k)) < ang (wh p₀) w₀ (wh p₁))).card = 2) : P := by
  let θ_f : Fin 3 → ℝ := fun k => ang (wh p₀) w₀ (wh (fs k))
  let α₁ : ℝ := ang (wh p₀) w₀ (wh p₁)
  have hpi_pos := Real.pi_pos
  have hk_bounds : θ_f k₀ < α₁ ∧ θ_f k₁ < α₁ ∧ α₁ < θ_f k₂ := by
    let A := Finset.univ.filter (fun k : Fin 3 => θ_f k < α₁)
    have hA_card2 : A.card = 2 := hA2
    have h_le2 : θ_f k₂ < α₁ → A = Finset.univ := fun h => by
      rw [Finset.eq_univ_iff_forall]; intro k
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases fin3_mem_of_ne hk01 hk02 hk12 (k := k) with rfl | rfl | rfl <;> linarith [hlt_f01, hlt_f12]
    have hk2_gt : α₁ < θ_f k₂ := by
      by_contra hle
      have hlt2 : θ_f k₂ < α₁ := lt_of_le_of_ne (not_lt.mp hle) (hne_f_p1 k₂)
      have hAu := congrArg Finset.card (h_le2 hlt2)
      rw [hA_card2, Finset.card_univ, Fintype.card_fin] at hAu; omega
    have hk0_lt : θ_f k₀ < α₁ := by
      by_contra hge
      have hk0_gt : α₁ < θ_f k₀ := lt_of_le_of_ne (not_lt.mp hge) (hne_f_p1 k₀).symm
      obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rcases fin3_mem_of_ne hk01 hk02 hk12 (k := k) with rfl | rfl | rfl <;> linarith [hlt_f01, hlt_f12]
    have hk1_lt : θ_f k₁ < α₁ := by
      by_contra hge
      have hk1_gt : α₁ < θ_f k₁ := lt_of_le_of_ne (not_lt.mp hge) (hne_f_p1 k₁).symm
      have hAs : A = {k₀} := by
        ext k; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hk
          rcases fin3_mem_of_ne hk01 hk02 hk12 (k := k) with rfl | rfl | rfl; rfl; linarith; linarith
        · rintro rfl; exact hk0_lt
      rw [hAs, Finset.card_singleton] at hA_card2; omega
    exact ⟨hk0_lt, hk1_lt, hk2_gt⟩
  obtain ⟨w₁, hf₁, hrot⟩ := hrot_ang (hwh_props (fs k₂) (hfs_mem k₂)).1 (hwh_props (fs k₂) (hfs_mem k₂)).2
  let L : List (Fin 7) := [fs k₂, p₀, fs k₀, fs k₁, p₁]
  have hlenL : L.length = 5 := rfl
  let seq : Fin 5 → Fin 7 := fun m => L[m.1]'(by rw [hlenL]; exact m.2)
  have hnodup : L.Nodup := by
    simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hfs_p0_ne k₂, (hfs_ne hk02).symm, (hfs_ne hk12).symm, hfs_p1_ne k₂⟩,
      ⟨(hfs_p0_ne k₀).symm, (hfs_p0_ne k₁).symm, hp01⟩,
      ⟨hfs_ne hk01, hfs_p1_ne k₀⟩, hfs_p1_ne k₁⟩
  have hseq_inj : Function.Injective seq := fun a b hab =>
    Fin.ext (Fin.val_eq_of_eq (nodup_list_inj L hnodup ⟨a.1, by rw [hlenL]; exact a.2⟩
      ⟨b.1, by rw [hlenL]; exact b.2⟩ hab))
  have h0 : ang (wh (fs k₂)) w₁ (wh (seq 0)) = 0 := by
    change ang (wh (fs k₂)) w₁ (wh (fs k₂)) = 0; exact ang_self hf₁
  have h_a1 : ang (wh (fs k₂)) w₁ (wh p₀) = 2 * Real.pi - θ_f k₂ := by
    have hp1 := hwh_props p₀ mem5_p0
    rw [hrot hp1.1 hp1.2, ang_self hf_w0]
    split_ifs with h
    · exact absurd h (not_le.mpr (hθf_pos k₂))
    · dsimp only [θ_f]; ring
  have h_a2 : ang (wh (fs k₂)) w₁ (wh (fs k₀)) = 2 * Real.pi + θ_f k₀ - θ_f k₂ := by
    have hp2 := hwh_props (fs k₀) (hfs_mem k₀)
    rw [hrot hp2.1 hp2.2]
    split_ifs with h
    · exact absurd h (not_le.mpr (lt_trans hlt_f01 hlt_f12))
    · rfl
  have h_a3 : ang (wh (fs k₂)) w₁ (wh (fs k₁)) = 2 * Real.pi + θ_f k₁ - θ_f k₂ := by
    have hp3 := hwh_props (fs k₁) (hfs_mem k₁)
    rw [hrot hp3.1 hp3.2]
    split_ifs with h
    · exact absurd h (not_le.mpr hlt_f12)
    · rfl
  have h_a4 : ang (wh (fs k₂)) w₁ (wh p₁) = 2 * Real.pi + α₁ - θ_f k₂ := by
    have hp4 := hwh_props p₁ mem5_p1
    rw [hrot hp4.1 hp4.2]
    split_ifs with h
    · exact absurd h (not_le.mpr hk_bounds.2.2)
    · rfl
  have hmono : Monotone (fun m => ang (wh (fs k₂)) w₁ (wh (seq m)) / Real.pi) := by
    have hm := mono5_of_le (x0 := 0) (x1 := 2 * Real.pi - θ_f k₂)
      (x2 := 2 * Real.pi + θ_f k₀ - θ_f k₂) (x3 := 2 * Real.pi + θ_f k₁ - θ_f k₂)
      (x4 := 2 * Real.pi + α₁ - θ_f k₂)
      (by linarith [hθf_lt k₂]) (by linarith [hθf_pos k₀]) (by linarith) (by linarith [hk_bounds.2.1])
    have hval : ∀ m : Fin 5,
        ang (wh (fs k₂)) w₁ (wh (seq m)) =
          vec5 0 (2 * Real.pi - θ_f k₂) (2 * Real.pi + θ_f k₀ - θ_f k₂)
            (2 * Real.pi + θ_f k₁ - θ_f k₂) (2 * Real.pi + α₁ - θ_f k₂) m := by
      intro m
      fin_cases m <;> [exact h0; exact h_a1; exact h_a2; exact h_a3; exact h_a4]
    intro a b hab
    dsimp only
    rw [hval a, hval b]
    exact hm hab
  have h4 : ang (wh (fs k₂)) w₁ (wh (seq 4)) / Real.pi ≤ 2 := by
    change ang (wh (fs k₂)) w₁ (wh p₁) / Real.pi ≤ 2
    rw [div_le_iff₀ hpi_pos]
    linarith [h_a4, hk_bounds.2.2]
  exact hfinal_of_seq 1 (wh (fs k₂)) w₁ hf₁ seq hseq_inj
    (fun m hm => by fin_cases m <;> first | exact hfs_u_mem _ | exact absurd hm (by decide))
    (fun m hm => by fin_cases m <;> first | rfl | exact absurd hm (by decide))
    (fun m hm => by fin_cases m <;> first | rfl | exact absurd hm (by decide))
    h0 hmono h4

end M631Work

open M631Work

theorem verifiedM631 : M631 := by
  intro X hCfg hMax hSeven
  rcases hCfg with ⟨hInj, hUnit⟩
  rcases hSeven with ⟨u, hMir, hFixed3⟩
  rcases hMir with ⟨hu_norm, hPres⟩
  have hMax_ne : ∀ {i j : Fin 7}, i ≠ j → ⟪X i, X j⟫ ≤ sevenCut := fun {i j} hij => by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hMax i j hlt
    · rw [real_inner_comm]; exact hMax j i hgt
  have hσ_ex : ∀ i : Fin 7, ∃ j : Fin 7, X j = reflection u (X i) := fun i => by
    have hmem : reflection u (X i) ∈ Set.range X := by
      rw [← hPres]; exact ⟨X i, ⟨i, rfl⟩, rfl⟩
    exact hmem
  let σ : Fin 7 → Fin 7 := fun i => Classical.choose (hσ_ex i)
  have hσ_spec : ∀ i, X (σ i) = reflection u (X i) := fun i => Classical.choose_spec (hσ_ex i)
  have hσ_invol : ∀ i, σ (σ i) = i := fun i => hInj (by rw [hσ_spec, hσ_spec, refl_invol hu_norm])
  have hσ_inj : Function.Injective σ := fun i j hij => by
    have := congrArg σ hij; rwa [hσ_invol, hσ_invol] at this
  have hσ_inner : ∀ i, ⟪X (σ i), u⟫ = -⟪X i, u⟫ := fun i => by
    rw [hσ_spec, refl_inner hu_norm]
  let I0 := Finset.univ.filter (fun i : Fin 7 => ⟪X i, u⟫ = 0)
  let Ip := Finset.univ.filter (fun i : Fin 7 => 0 < ⟪X i, u⟫)
  let Im := Finset.univ.filter (fun i : Fin 7 => ⟪X i, u⟫ < 0)
  have hI0_set : fixed X u = X '' (I0 : Set (Fin 7)) := by
    ext x
    simp only [fixed, Set.mem_ofPred_eq, Set.mem_range, Set.mem_image, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_univ, true_and, I0]
    constructor
    · rintro ⟨⟨i, rfl⟩, hfix⟩; exact ⟨i, (refl_eq_self_iff hu_norm).mp hfix, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, rfl⟩, (refl_eq_self_iff hu_norm).mpr hi⟩
  have hI0_card : I0.card = 3 := by
    have hnc := congrArg Set.ncard hI0_set
    rw [hFixed3, Set.ncard_image_of_injective _ hInj, Set.ncard_coe_finset] at hnc
    exact hnc.symm
  have hσ_img : Ip.image σ = Im := by
    ext j
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Ip, Im]
    constructor
    · rintro ⟨i, hi, rfl⟩; rw [hσ_inner]; linarith
    · intro hj; refine ⟨σ j, ?_, hσ_invol j⟩; rw [hσ_inner]; linarith
  have hIp_eq_Im : Ip.card = Im.card := by
    rw [← hσ_img, Finset.card_image_of_injective _ hσ_inj]
  have hd0p : Disjoint I0 Ip := Finset.disjoint_filter.mpr fun i _ h0 hp => by linarith
  have hd0m : Disjoint I0 Im := Finset.disjoint_filter.mpr fun i _ h0 hm => by linarith
  have hdpm : Disjoint Ip Im := Finset.disjoint_filter.mpr fun i _ hp hm => by linarith
  have hunion : I0 ∪ Ip ∪ Im = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, I0, Ip, Im]
    rcases lt_trichotomy ⟪X i, u⟫ 0 with hn | hz | hp
    · exact Or.inr hn
    · exact Or.inl (Or.inl hz)
    · exact Or.inl (Or.inr hp)
  have hcard_sum : I0.card + Ip.card + Im.card = 7 := by
    rw [← Finset.card_union_of_disjoint hd0p,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd0m, hdpm⟩),
      hunion, Finset.card_univ, Fintype.card_fin]
  have hIp_card : Ip.card = 2 := by omega
  obtain ⟨f₀, f₁, f₂, hf01, hf02, hf12, hI0_eq⟩ := Finset.card_eq_three.mp hI0_card
  obtain ⟨a₀, a₁, ha01, hIp_eq⟩ := Finset.card_eq_two.mp hIp_card
  have hf_u : ∀ f ∈ ({f₀, f₁, f₂} : Finset (Fin 7)), ⟪X f, u⟫ = 0 := fun f hf => by
    have : f ∈ I0 := by rw [hI0_eq]; exact hf
    exact (Finset.mem_filter.mp this).2
  have ha0_pos : 0 < ⟪X a₀, u⟫ := (Finset.mem_filter.mp (by rw [hIp_eq]; simp : a₀ ∈ Ip)).2
  have ha1_pos : 0 < ⟪X a₁, u⟫ := (Finset.mem_filter.mp (by rw [hIp_eq]; simp : a₁ ∈ Ip)).2
  have hpair_ord : ∃ p₀ p₁ : Fin 7, p₀ ≠ p₁ ∧ 0 < ⟪X p₀, u⟫ ∧ ⟪X p₀, u⟫ ≤ ⟪X p₁, u⟫ ∧ Ip = {p₀, p₁} := by
    rcases le_or_gt ⟪X a₀, u⟫ ⟪X a₁, u⟫ with hle | hgt
    · exact ⟨a₀, a₁, ha01, ha0_pos, hle, hIp_eq⟩
    · refine ⟨a₁, a₀, ha01.symm, ha1_pos, hgt.le, ?_⟩
      rw [hIp_eq, Finset.pair_comm]
  obtain ⟨p₀, p₁, hp01, hb0_pos, hb01, hIp_eq2⟩ := hpair_ord
  let b0 := ⟪X p₀, u⟫
  let b1 := ⟪X p₁, u⟫
  have hb0_le1 : b0 ≤ 1 := by
    have h := abs_real_inner_le_norm (X p₀) u
    rw [hUnit p₀, hu_norm, mul_one] at h; exact (abs_le.mp h).2
  have hb1_le1 : b1 ≤ 1 := by
    have h := abs_real_inner_le_norm (X p₁) u
    rw [hUnit p₁, hu_norm, mul_one] at h; exact (abs_le.mp h).2
  have hS := S_posR
  have hp0_pair_ne : p₀ ≠ σ p₀ := fun h => by
    have hi := hσ_inner p₀; rw [← h] at hi; linarith [hb0_pos]
  have hp1_pair_ne : p₁ ≠ σ p₁ := fun h => by
    have hi := hσ_inner p₁; rw [← h] at hi; linarith [hb0_pos, hb01]
  have hp0_sp1_ne : p₀ ≠ σ p₁ := fun h => by
    have hi := hσ_inner p₁; rw [← h] at hi; linarith [hb0_pos, hb01]
  have hp1_sp0_ne : p₁ ≠ σ p₀ := fun h => by
    have hi := hσ_inner p₀; rw [← h] at hi; linarith [hb0_pos, hb01]
  have hsp0_sp1_ne : σ p₀ ≠ σ p₁ := fun h => hp01 (hσ_inj h)
  have h_proj : ∀ i : Fin 7,
      ‖X i - ⟪X i, u⟫ • u‖ ^ 2 = 1 - ⟪X i, u⟫ ^ 2 ∧ ⟪X i - ⟪X i, u⟫ • u, u⟫ = 0 := fun i => by
    have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
    have hxx : ⟪X i, X i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hUnit i, one_pow]
    have hxu := real_inner_comm u (X i)
    constructor
    · rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        hxx, huu, hxu]; ring
    · rw [inner_sub_left, real_inner_smul_left, huu, mul_one, sub_self]
  have hpair_dot : ∀ (i : Fin 7) (b : ℝ), ⟪X i, u⟫ = b → ⟪X i, X (σ i)⟫ = 1 - 2 * b ^ 2 := fun i b hbi => by
    rw [hσ_spec, reflection, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hUnit i, one_pow, hbi]; ring
  have hb0_lo : (bl_val : ℝ) ≤ (S_val : ℝ) * b0 := by
    have hdot : 1 - 2 * b0 ^ 2 ≤ sevenCut := by
      rw [← hpair_dot p₀ b0 rfl]; exact hMax_ne hp0_pair_ne
    have hblR : (bl_val : ℝ) / S_val ≤ b0 := by
      have hbl_sq := bl_sq_le_cut
      have hbl0 : 0 ≤ (bl_val : ℝ) / S_val := by unfold bl_val S_val; norm_num
      have hsq : ((bl_val : ℝ) / S_val) ^ 2 ≤ b0 ^ 2 := by linarith
      by_contra hlt
      push Not at hlt
      have hdiff : 0 < ((bl_val : ℝ) / S_val - b0) * ((bl_val : ℝ) / S_val + b0) :=
        mul_pos (sub_pos.mpr hlt) (by linarith [hb0_pos])
      nlinarith
    rw [mul_comm]
    exact (div_le_iff₀ hS).mp hblR
  have hdot_split : ∀ i j : Fin 7,
      ⟪X i, X j⟫ = ⟪X i - ⟪X i, u⟫ • u, X j - ⟪X j, u⟫ • u⟫ + ⟪X i, u⟫ * ⟪X j, u⟫ := fun i j => by
    have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, huu, real_inner_comm u (X j)]; ring
  have hdot_spair : ∀ i j : Fin 7,
      ⟪X i, X (σ j)⟫ = ⟪X i - ⟪X i, u⟫ • u, X j - ⟪X j, u⟫ • u⟫ - ⟪X i, u⟫ * ⟪X j, u⟫ := fun i j => by
    have h1 := hdot_split i (σ j)
    have hdiff : X (σ j) - ⟪X (σ j), u⟫ • u = X j - ⟪X j, u⟫ • u := by
      rw [hσ_inner, hσ_spec, reflection]; module
    rw [hdiff, hσ_inner] at h1; linarith
  have hdot_spair2 : ∀ i j : Fin 7,
      ⟪X (σ i), X (σ j)⟫ = ⟪X i - ⟪X i, u⟫ • u, X j - ⟪X j, u⟫ • u⟫ + ⟪X i, u⟫ * ⟪X j, u⟫ := fun i j => by
    have h1 := hdot_split (σ i) (σ j)
    have di : X (σ i) - ⟪X (σ i), u⟫ • u = X i - ⟪X i, u⟫ • u := by rw [hσ_inner, hσ_spec, reflection]; module
    have dj : X (σ j) - ⟪X (σ j), u⟫ • u = X j - ⟪X j, u⟫ • u := by rw [hσ_inner, hσ_spec, reflection]; module
    rw [di, dj, hσ_inner, hσ_inner] at h1; linarith
  have hb1_hi : (S_val : ℝ) * b1 ≤ (bh_val : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hb0R : (bl_val : ℝ) / S_val ≤ b0 := (div_le_iff₀ hS).mpr (by linarith [hb0_lo])
    have hb1R : (bh_val : ℝ) / S_val < b1 := (div_lt_iff₀ hS).mpr (by linarith [hlt])
    have hcs_dot := hMax_ne hp01
    rw [hdot_split p₀ p₁] at hcs_dot
    have hnorm_in := real_inner_le_norm (-(X p₀ - b0 • u)) (X p₁ - b1 • u)
    rw [norm_neg, inner_neg_left] at hnorm_in
    have hbl0 : 0 < (bl_val : ℝ) / S_val := by unfold bl_val S_val; norm_num
    have hbh0 : 0 < (bh_val : ℝ) / S_val := by unfold bh_val S_val; norm_num
    have hpos_lhs : 0 ≤ b0 * b1 - sevenCut := by
      have : (bl_val : ℝ) / S_val * ((bh_val : ℝ) / S_val) < b0 * b1 :=
        mul_lt_mul' hb0R hb1R hbh0.le (lt_of_lt_of_le hbl0 hb0R)
      have : sevenCut < (bl_val : ℝ) / S_val * ((bh_val : ℝ) / S_val) := by
        unfold bl_val bh_val S_val sevenCut; norm_num
      linarith
    have hsq : (b0 * b1 - sevenCut) ^ 2 ≤ (1 - b0 ^ 2) * (1 - b1 ^ 2) := by
      have h1 : b0 * b1 - sevenCut ≤ ‖X p₀ - b0 • u‖ * ‖X p₁ - b1 • u‖ := by linarith
      have h2 := pow_le_pow_left₀ hpos_lhs h1 2
      rw [mul_pow, (h_proj p₀).1, (h_proj p₁).1] at h2
      exact h2
    exact b1_contradict_of_gt_bh hb0R hb1R hb1_le1 hsq
  have hb1_lt1 : b1 < 1 := by
    have h1 : b1 ≤ (bh_val : ℝ) / S_val := (le_div_iff₀ hS).mpr (by linarith [hb1_hi])
    have h2 : (bh_val : ℝ) / S_val < 1 := by unfold bh_val S_val; norm_num
    linarith
  have hr0_pos : 0 < Real.sqrt (1 - b0 ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hb0_pos, hb01, hb1_lt1])
  have hr1_pos : 0 < Real.sqrt (1 - b1 ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hb0_pos, hb01, hb1_lt1])
  let wh : Fin 7 → E := fun i =>
    if ⟪X i, u⟫ = 0 then X i else (Real.sqrt (1 - ⟪X i, u⟫ ^ 2))⁻¹ • (X i - ⟪X i, u⟫ • u)
  have hb_lt1_of : ∀ i ∈ ({f₀, f₁, f₂, p₀, p₁} : Finset (Fin 7)), 0 ≤ ⟪X i, u⟫ ∧ ⟪X i, u⟫ ≤ b1 := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with h | h | h | h | h
    · rw [h, hf_u f₀ (by simp)]; exact ⟨le_rfl, le_trans hb0_pos.le hb01⟩
    · rw [h, hf_u f₁ (by simp)]; exact ⟨le_rfl, le_trans hb0_pos.le hb01⟩
    · rw [h, hf_u f₂ (by simp)]; exact ⟨le_rfl, le_trans hb0_pos.le hb01⟩
    · rw [h]; exact ⟨hb0_pos.le, hb01⟩
    · rw [h]; exact ⟨le_trans hb0_pos.le hb01, le_rfl⟩
  have hwh_props : ∀ i ∈ ({f₀, f₁, f₂, p₀, p₁} : Finset (Fin 7)),
      ‖wh i‖ = 1 ∧ ⟪wh i, u⟫ = 0 ∧
      X i - ⟪X i, u⟫ • u = Real.sqrt (1 - ⟪X i, u⟫ ^ 2) • wh i := by
    intro i hi
    have hbi := hb_lt1_of i hi
    have hr_pos : 0 < Real.sqrt (1 - ⟪X i, u⟫ ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith [hbi.1, hbi.2, hb1_lt1])
    by_cases hz : ⟪X i, u⟫ = 0
    · have hw : wh i = X i := by dsimp [wh]; split_ifs; rfl
      rw [hw, hz, zero_pow (by decide), sub_zero, Real.sqrt_one, one_smul, zero_smul, sub_zero]
      exact ⟨hUnit i, rfl, rfl⟩
    · have hw : wh i = (Real.sqrt (1 - ⟪X i, u⟫ ^ 2))⁻¹ • (X i - ⟪X i, u⟫ • u) := by
        dsimp [wh]; split_ifs; rfl
      rw [hw]
      have hnw : ‖X i - ⟪X i, u⟫ • u‖ = Real.sqrt (1 - ⟪X i, u⟫ ^ 2) := by
        have h1 : ‖X i - ⟪X i, u⟫ • u‖ ^ 2 = Real.sqrt (1 - ⟪X i, u⟫ ^ 2) ^ 2 := by
          rw [(h_proj i).1, Real.sq_sqrt (by nlinarith [hbi.1, hbi.2, hb1_lt1])]
        nlinarith [norm_nonneg (X i - ⟪X i, u⟫ • u), hr_pos]
      refine ⟨?_, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), hnw, inv_mul_cancel₀ hr_pos.ne']
      · rw [real_inner_smul_left, (h_proj i).2, mul_zero]
      · rw [smul_inv_smul₀ hr_pos.ne']
  have hwh_ne : ∀ {i j : Fin 7},
      i ∈ ({f₀, f₁, f₂, p₀, p₁} : Finset (Fin 7)) →
      j ∈ ({f₀, f₁, f₂, p₀, p₁} : Finset (Fin 7)) →
      i ≠ j → ⟪wh i, wh j⟫ < 1 := by
    intro i j hi hj hij
    have hbi := hb_lt1_of i hi
    have hbj := hb_lt1_of j hj
    have hwi := hwh_props i hi
    have hwj := hwh_props j hj
    have hnorm := abs_real_inner_le_norm (wh i) (wh j)
    rw [hwi.1, hwj.1, mul_one] at hnorm
    have hle1 : ⟪wh i, wh j⟫ ≤ 1 := (abs_le.mp hnorm).2
    refine lt_of_le_of_ne hle1 ?_
    intro heq
    have hdot := hMax_ne hij
    rw [hdot_split i j, hwi.2.2, hwj.2.2, real_inner_smul_left, real_inner_smul_right, heq, mul_one] at hdot
    have hri_sq : ⟪X i, u⟫ ^ 2 + Real.sqrt (1 - ⟪X i, u⟫ ^ 2) ^ 2 = 1 := by
      rw [Real.sq_sqrt (by nlinarith [hbi.1, hbi.2, hb1_lt1])]; ring
    have hrj_sq : ⟪X j, u⟫ ^ 2 + Real.sqrt (1 - ⟪X j, u⟫ ^ 2) ^ 2 = 1 := by
      rw [Real.sq_sqrt (by nlinarith [hbj.1, hbj.2, hb1_lt1])]; ring
    have hgt := same_dir_gt_sevenCut hbi.1 hbi.2 hbj.1 hbj.2
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hri_sq hrj_sq ((le_div_iff₀ hS).mpr (by linarith [hb1_hi]))
    linarith
  obtain ⟨u₁, u₂, hf_init⟩ := complete_from_one u (by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow])
  obtain ⟨w_init, hf_p0, _⟩ := rotate_frame hf_init
    (hwh_props p₀ (by simp)).1 (hwh_props p₀ (by simp)).2.1
  let fs : Fin 3 → Fin 7 := ![f₀, f₁, f₂]
  have hfs_mem : ∀ k : Fin 3, fs k ∈ ({f₀, f₁, f₂, p₀, p₁} : Finset (Fin 7)) := fun k => by
    fin_cases k <;> simp [fs]
  have hfs_p0_ne : ∀ k : Fin 3, fs k ≠ p₀ := fun k heq => by
    have := hf_u (fs k) (by fin_cases k <;> simp [fs])
    rw [heq] at this; linarith [hb0_pos]
  have hfs_p1_ne : ∀ k : Fin 3, fs k ≠ p₁ := fun k heq => by
    have := hf_u (fs k) (by fin_cases k <;> simp [fs])
    rw [heq] at this; linarith [hb0_pos, hb01]
  have hfs_ne : ∀ {k l : Fin 3}, k ≠ l → fs k ≠ fs l := fun {k l} hkl => by
    fin_cases k <;> fin_cases l <;>
      first | exact absurd rfl hkl | exact hf01 | exact hf02 | exact hf12 |
        exact hf01.symm | exact hf02.symm | exact hf12.symm
  have h_ang_ne_of_frame : ∀ (w' : E), OrthoFrame u (wh p₀) w' →
      ∀ {i j : Fin 7}, i ∈ ({f₀, f₁, f₂, p₀, p₁} : Finset (Fin 7)) →
      j ∈ ({f₀, f₁, f₂, p₀, p₁} : Finset (Fin 7)) →
      i ≠ j → ang (wh p₀) w' (wh i) ≠ ang (wh p₀) w' (wh j) := by
    intro w' hf' i j hi hj hij heq
    have hi_sp := hwh_props i hi
    have hj_sp := hwh_props j hj
    have hd := hwh_ne hi hj hij
    rw [inner_eq_cos_sub hf' hi_sp.1 hi_sp.2.1 hj_sp.1 hj_sp.2.1, heq, sub_self, Real.cos_zero] at hd
    linarith
  let α_init := ang (wh p₀) w_init (wh p₁)
  let A_init := Finset.univ.filter (fun k : Fin 3 => ang (wh p₀) w_init (wh (fs k)) < α_init)
  have hchoose_w : ∃ w₀ : E, OrthoFrame u (wh p₀) w₀ ∧
      let A := Finset.univ.filter (fun k : Fin 3 => ang (wh p₀) w₀ (wh (fs k)) < ang (wh p₀) w₀ (wh p₁))
      (A.card = 0 ∨ A.card = 2) := by
    by_cases hc : A_init.card = 0 ∨ A_init.card = 2
    · exact ⟨w_init, hf_p0, hc⟩
    · refine ⟨-w_init, hf_p0.neg_w, ?_⟩
      have hcard_lt : A_init.card ≤ 3 :=
        le_trans (Finset.card_le_univ _) (by simp)
      have hA_flip : Finset.univ.filter (fun k : Fin 3 =>
          ang (wh p₀) (-w_init) (wh (fs k)) < ang (wh p₀) (-w_init) (wh p₁)) =
          Finset.univ \ A_init := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, A_init]
        have hk := hwh_props (fs k) (hfs_mem k)
        have hp := hwh_props p₁ (by simp)
        have hlt_k : ⟪wh (fs k), wh p₀⟫ < 1 := hwh_ne (hfs_mem k) (by simp) (hfs_p0_ne k)
        have hlt_p : ⟪wh p₁, wh p₀⟫ < 1 := hwh_ne (by simp) (by simp) hp01.symm
        rw [ang_neg_w hf_p0 hk.1 hk.2.1 hlt_k, ang_neg_w hf_p0 hp.1 hp.2.1 hlt_p]
        have hne_ap : ang (wh p₀) w_init (wh (fs k)) ≠ α_init :=
          h_ang_ne_of_frame w_init hf_p0 (hfs_mem k) (by simp) (hfs_p1_ne k)
        constructor
        · intro h hlt; linarith
        · intro hnle
          have : α_init < ang (wh p₀) w_init (wh (fs k)) :=
            lt_of_le_of_ne (not_lt.mp hnle) hne_ap.symm
          linarith
      rw [hA_flip]
      dsimp only
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
  obtain ⟨w₀, hf_w0, hA_card⟩ := hchoose_w
  let θ_f : Fin 3 → ℝ := fun k => ang (wh p₀) w₀ (wh (fs k))
  let α₁ : ℝ := ang (wh p₀) w₀ (wh p₁)
  have hα1_pos : 0 < α₁ :=
    ang_pos_of_lt_one hf_w0 (hwh_props p₁ (by simp)).1 (hwh_props p₁ (by simp)).2.1
      (hwh_ne (by simp) (by simp) hp01.symm)
  have hα1_lt : α₁ < 2 * Real.pi :=
    (ang_spec hf_w0 (hwh_props p₁ (by simp)).1 (hwh_props p₁ (by simp)).2.1).2.2.2
  have hθf_pos : ∀ k, 0 < θ_f k := fun k =>
    ang_pos_of_lt_one hf_w0 (hwh_props (fs k) (hfs_mem k)).1 (hwh_props (fs k) (hfs_mem k)).2.1
      (hwh_ne (hfs_mem k) (by simp) (hfs_p0_ne k))
  have hθf_lt : ∀ k, θ_f k < 2 * Real.pi := fun k =>
    (ang_spec hf_w0 (hwh_props (fs k) (hfs_mem k)).1 (hwh_props (fs k) (hfs_mem k)).2.1).2.2.2
  have h01f : θ_f 0 ≠ θ_f 1 :=
    h_ang_ne_of_frame w₀ hf_w0 (hfs_mem 0) (hfs_mem 1) (hfs_ne (by decide))
  have h02f : θ_f 0 ≠ θ_f 2 :=
    h_ang_ne_of_frame w₀ hf_w0 (hfs_mem 0) (hfs_mem 2) (hfs_ne (by decide))
  have h12f : θ_f 1 ≠ θ_f 2 :=
    h_ang_ne_of_frame w₀ hf_w0 (hfs_mem 1) (hfs_mem 2) (hfs_ne (by decide))
  obtain ⟨k₀, k₁, k₂, hk01, hk02, hk12, hlt_f01, hlt_f12⟩ := sort_three θ_f h01f h02f h12f
  have hne_f_p1 : ∀ k, θ_f k ≠ α₁ := fun k =>
    h_ang_ne_of_frame w₀ hf_w0 (hfs_mem k) (by simp) (hfs_p1_ne k)
  have hrot_ang : ∀ {δ : E} (hδ_n : ‖δ‖ = 1) (hδ_u : ⟪δ, u⟫ = 0),
      ∃ w₁ : E, OrthoFrame u δ w₁ ∧ ∀ {q : E}, ‖q‖ = 1 → ⟪q, u⟫ = 0 →
        ang δ w₁ q = if ang (wh p₀) w₀ δ ≤ ang (wh p₀) w₀ q
          then ang (wh p₀) w₀ q - ang (wh p₀) w₀ δ
          else 2 * Real.pi + ang (wh p₀) w₀ q - ang (wh p₀) w₀ δ := by
    intro δ hδ_n hδ_u
    obtain ⟨w₁, hf_r, hproj⟩ := rotate_frame hf_w0 hδ_n hδ_u
    refine ⟨w₁, hf_r, fun {q} hq_n hq_u => ?_⟩
    obtain ⟨hcδ, hsδ, hδ_mem⟩ := ang_spec hf_w0 hδ_n hδ_u
    obtain ⟨hcq, hsq, hq_mem⟩ := ang_spec hf_w0 hq_n hq_u
    obtain ⟨hc_fin, hs_fin, hfin_mem⟩ := ang_spec hf_r hq_n hq_u
    have hcos_eq : Real.cos (ang δ w₁ q) = Real.cos (ang (wh p₀) w₀ q - ang (wh p₀) w₀ δ) := by
      rw [hc_fin, (hproj q hq_u).1, ← hcδ, ← hsδ, ← hcq, ← hsq, Real.cos_sub]; ring
    have hsin_eq : Real.sin (ang δ w₁ q) = Real.sin (ang (wh p₀) w₀ q - ang (wh p₀) w₀ δ) := by
      rw [hs_fin, (hproj q hq_u).2, ← hcδ, ← hsδ, ← hcq, ← hsq, Real.sin_sub]; ring
    split_ifs with hle
    · refine eq_of_cos_eq_sin_eq hfin_mem ⟨by linarith, by linarith [hδ_mem.1, hq_mem.2]⟩ hcos_eq hsin_eq
    · refine eq_of_cos_eq_sin_eq hfin_mem ⟨by linarith [hδ_mem.2, hq_mem.1], by linarith⟩ ?_ ?_
      · rw [hcos_eq, show 2 * Real.pi + ang (wh p₀) w₀ q - ang (wh p₀) w₀ δ =
          (ang (wh p₀) w₀ q - ang (wh p₀) w₀ δ) + 2 * Real.pi by ring, Real.cos_add_two_pi]
      · rw [hsin_eq, show 2 * Real.pi + ang (wh p₀) w₀ q - ang (wh p₀) w₀ δ =
          (ang (wh p₀) w₀ q - ang (wh p₀) w₀ δ) + 2 * Real.pi by ring, Real.sin_add_two_pi]
  have hf0_pair_ne : ∀ k, fs k ≠ σ p₀ := fun k h => by
    have hu0 := hf_u (fs k) (by fin_cases k <;> simp [fs])
    rw [h, hσ_inner] at hu0; linarith [hb0_pos]
  have hf1_pair_ne : ∀ k, fs k ≠ σ p₁ := fun k h => by
    have hu0 := hf_u (fs k) (by fin_cases k <;> simp [fs])
    rw [h, hσ_inner] at hu0; linarith [hb0_pos, hb01]
  have hpi_pos := Real.pi_pos
  have hfinal_of_seq : ∀ (oi : Fin 2) (e₀ w₁ : E) (hf₁ : OrthoFrame u e₀ w₁) (seq : Fin 5 → Fin 7),
      Function.Injective seq →
      (∀ m : Fin 5, orderPIdx oi m = none → seq m ∈ ({f₀, f₁, f₂} : Finset (Fin 7))) →
      (∀ m : Fin 5, orderPIdx oi m = some 0 → seq m = p₀) →
      (∀ m : Fin 5, orderPIdx oi m = some 1 → seq m = p₁) →
      ang e₀ w₁ (wh (seq 0)) = 0 →
      Monotone (fun m => ang e₀ w₁ (wh (seq m)) / Real.pi) →
      ang e₀ w₁ (wh (seq 4)) / Real.pi ≤ 2 →
      sevenBudget < Energy (dot softSeven) X :=
    final_of_seq_work X hUnit hMax_ne u σ hσ_inner f₀ f₁ f₂ p₀ p₁ b0 b1 rfl rfl hb0_pos hb01 hb0_lo hb1_hi
      hp01 hp0_pair_ne hp1_pair_ne hp0_sp1_ne hp1_sp0_ne hsp0_sp1_ne hf_u hpair_dot hdot_split hdot_spair
      hdot_spair2 wh hwh_props
  have hfs_u_mem : ∀ k, fs k ∈ ({f₀, f₁, f₂} : Finset (Fin 7)) := fun k => by fin_cases k <;> simp [fs]
  rcases hA_card with hA0 | hA2
  · exact case0_of_frame u f₀ f₁ f₂ p₀ p₁ hp01 wh (fun i hi => ⟨(hwh_props i hi).1, (hwh_props i hi).2.1⟩)
      fs hfs_mem hfs_p0_ne hfs_p1_ne hfs_ne
      hfs_u_mem w₀ hf_w0 k₀ k₁ k₂ hk01 hk02 hk12 hlt_f01 hlt_f12 hα1_pos hθf_pos hθf_lt
      hne_f_p1 hrot_ang hfinal_of_seq hA0
  · exact case2_of_frame u f₀ f₁ f₂ p₀ p₁ hp01 wh (fun i hi => ⟨(hwh_props i hi).1, (hwh_props i hi).2.1⟩)
      fs hfs_mem hfs_p0_ne hfs_p1_ne hfs_ne
      hfs_u_mem w₀ hf_w0 k₀ k₁ k₂ hk01 hk02 hk12 hlt_f01 hlt_f12 hθf_pos hθf_lt
      hne_f_p1 hrot_ang hfinal_of_seq hA2

end Sphere.Proofs
