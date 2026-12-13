import SphereTasks.Part1TamBase
import SphereTasks.Part1TamLocal

noncomputable section
namespace Sphere.Proofs
open Sphere.Tasks Sphere.Tasks.Coding
open scoped RealInnerProductSpace BigOperators

namespace M155Work

private lemma inner_fin3 (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [RCLike.inner_apply, mul_comm]

private lemma xyz0 (a b c : ℝ) : (xyz a b c) 0 = a := rfl
private lemma xyz1 (a b c : ℝ) : (xyz a b c) 1 = b := rfl
private lemma xyz2 (a b c : ℝ) : (xyz a b c) 2 = c := rfl

private def cross (a b : E) : E :=
  xyz (a 1 * b 2 - a 2 * b 1) (a 2 * b 0 - a 0 * b 2) (a 0 * b 1 - a 1 * b 0)

private lemma turnDet_eq_inner_cross (a b c : E) : turnDet a b c = ⟪cross a b, c⟫ := by
  simp only [turnDet, inner_fin3, cross, xyz0, xyz1, xyz2]
  ring

private lemma binet_cauchy (a b c d : E) :
    ⟪cross a b, cross c d⟫ = ⟪a, c⟫ * ⟪b, d⟫ - ⟪a, d⟫ * ⟪b, c⟫ := by
  simp only [inner_fin3, cross, xyz0, xyz1, xyz2]
  ring

private lemma norm_cross_sq (a b : E) :
    ‖cross a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, binet_cauchy, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm b a]
  ring

private lemma bac_cab (a b c : E) :
    cross a (cross b c) = ⟪a, c⟫ • b - ⟪a, b⟫ • c := by
  ext k
  fin_cases k <;> simp [cross, inner_fin3, xyz] <;> ring

private lemma cramer_vec (a b c y : E) :
    turnDet a b c • y =
      ⟪y, cross b c⟫ • a + ⟪y, cross c a⟫ • b + ⟪y, cross a b⟫ • c := by
  ext k
  fin_cases k <;> simp [turnDet, inner_fin3, cross, xyz] <;> ring

private lemma codeQ_lt_one : codeQ < 1 := by
  have hs : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  dsimp only [codeQ]
  rw [div_lt_one (by linarith)]
  linarith

private lemma contact_symm {n : ℕ} {X : Points n} {t : ℝ} {a b : Fin n}
    (h : contact X t a b) : contact X t b a :=
  ⟨h.1.symm, by rw [real_inner_comm]; exact h.2⟩

private lemma square_swap {n : ℕ} {X : Points n} {t : ℝ} {a b c d : Fin n}
    (h : SquareContact X t a b c d) : SquareContact X t c b a d :=
  ⟨h.1.symm, h.2.1, contact_symm h.2.2.2.1, contact_symm h.2.2.1,
    contact_symm h.2.2.2.2.2.1, contact_symm h.2.2.2.2.1,
    fun hca => h.2.2.2.2.2.2.1 (contact_symm hca), h.2.2.2.2.2.2.2⟩

private lemma inner_lt_one_of_ne {n : ℕ} {X : Points n} (hCfg : Configuration X)
    {i j : Fin n} (hij : i ≠ j) : ⟪X i, X j⟫ < 1 := by
  have hne : X i - X j ≠ 0 := sub_ne_zero.mpr (hCfg.1.ne hij)
  have hpos : 0 < ‖X i - X j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_self_eq_norm_sq, hCfg.2 i, real_inner_self_eq_norm_sq, hCfg.2 j,
    real_inner_comm (X i) (X j)] at hpos
  linarith

private lemma maxLe_symm {n : ℕ} {X : Points n} {t : ℝ} (hM : MaxEq X t)
    {i j : Fin n} (hij : i ≠ j) : ⟪X i, X j⟫ ≤ t := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact hM.1 i j h
  · rw [real_inner_comm]; exact hM.1 j i h

private lemma turnDet_sub_tangent (a y c : E) (r : ℝ) :
    turnDet (a - r • y) y (c - r • y) = turnDet a y c := by
  simp only [turnDet, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma turnDet_cyc2 (a b c : E) : turnDet a b c = turnDet c a b := by
  simp only [turnDet]; ring

private lemma diag_denom_pos {n : ℕ} {X : Points n} {t : ℝ} (hSt : Stable X t) (hM153 : M153)
    {a b c : Fin n} (hac : a ≠ c) (_hba : contact X t b a) (_hbc : contact X t b c)
    (hdiag : contact X t a c ∨ ∃ d, SquareContact X t a b c d) :
    0 < 1 + ⟪X a, X c⟫ - 2 * t ^ 2 := by
  have ht0 : 0 < t := hSt.pos
  have ht1 : t < 1 := lt_of_le_of_lt hSt.upper codeQ_lt_one
  rcases hdiag with hac_c | ⟨d, hsq⟩
  · rw [hac_c.2]; nlinarith
  · have hm := (hM153 X t hSt.config ht0 ht1 a c hac).2 b d hsq.2.1
      hsq.2.2.1 (contact_symm hsq.2.2.2.1) (contact_symm hsq.2.2.2.2.2.1) hsq.2.2.2.2.1
    have hac_ge : -1 ≤ ⟪X a, X c⟫ := by
      have hab := abs_real_inner_le_norm (X a) (X c)
      rw [hSt.config.2 a, hSt.config.2 c, mul_one] at hab
      exact (abs_le.mp hab).1
    have hbd_ge : -1 ≤ ⟪X b, X d⟫ := by
      have hab := abs_real_inner_le_norm (X b) (X d)
      rw [hSt.config.2 b, hSt.config.2 d, mul_one] at hab
      exact (abs_le.mp hab).1
    have hbd_lt : ⟪X b, X d⟫ < 1 := inner_lt_one_of_ne hSt.config hsq.2.1
    have hprod_pos : 0 < (1 + ⟪X a, X c⟫) * (1 + ⟪X b, X d⟫) := by
      rw [hm.2]; positivity
    have h1ac_pos : 0 < 1 + ⟪X a, X c⟫ := by nlinarith [hac_ge, hbd_ge, hprod_pos]
    nlinarith [hm.2, hbd_lt, h1ac_pos]

private lemma short_pos_case {n : ℕ} {X : Points n} {t : ℝ} (hSt : Stable X t) (hM153 : M153)
    {a b c : Fin n} (hac : a ≠ c) (hba : contact X t b a) (hbc : contact X t b c)
    (hdiag : contact X t a c ∨ ∃ d, SquareContact X t a b c d)
    (hpos : 0 < turnDet (X a) (X b) (X c)) :
    NextRay X t a b c := by
  have ht0 : 0 < t := hSt.pos
  have ht1 : t < 1 := lt_of_le_of_lt hSt.upper codeQ_lt_one
  refine ⟨hba, hbc, hpos, ?_⟩
  rintro ⟨k, hbk, hdet1, hdet2⟩
  let x : E := X a - t • X b
  let z : E := X c - t • X b
  let u : E := X k - t • X b
  have hbb : ⟪X b, X b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hSt.config.2 b, one_pow]
  have haa : ⟪X a, X a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hSt.config.2 a, one_pow]
  have hcc : ⟪X c, X c⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hSt.config.2 c, one_pow]
  have hkk : ⟪X k, X k⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hSt.config.2 k, one_pow]
  have hbx : ⟪X b, x⟫ = 0 := by
    dsimp only [x]
    rw [inner_sub_right, real_inner_smul_right, hba.2, hbb]; ring
  have hbz : ⟪X b, z⟫ = 0 := by
    dsimp only [z]
    rw [inner_sub_right, real_inner_smul_right, hbc.2, hbb]; ring
  have hbu : ⟪X b, u⟫ = 0 := by
    dsimp only [u]
    rw [inner_sub_right, real_inner_smul_right, hbk.2, hbb]; ring
  have hxx : ⟪x, x⟫ = 1 - t ^ 2 := by
    dsimp only [x]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      haa, hba.2, real_inner_comm (X b) (X a), hba.2, hbb]
    ring
  have hzz : ⟪z, z⟫ = 1 - t ^ 2 := by
    dsimp only [z]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      hcc, hbc.2, real_inner_comm (X b) (X c), hbc.2, hbb]
    ring
  have huu : ⟪u, u⟫ = 1 - t ^ 2 := by
    dsimp only [u]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      hkk, hbk.2, real_inner_comm (X b) (X k), hbk.2, hbb]
    ring
  have hxz : ⟪x, z⟫ = ⟪X a, X c⟫ - t ^ 2 := by
    dsimp only [x, z]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (X b) (X a), hba.2, hbc.2, hbb]
    ring
  let D : ℝ := turnDet x (X b) z
  let D1 : ℝ := turnDet u (X b) z
  let D2 : ℝ := turnDet x (X b) u
  have hD_eq : D = turnDet (X a) (X b) (X c) := turnDet_sub_tangent (X a) (X b) (X c) t
  have hD1_eq : D1 = turnDet (X k) (X b) (X c) := turnDet_sub_tangent (X k) (X b) (X c) t
  have hD2_eq : D2 = turnDet (X a) (X b) (X k) := turnDet_sub_tangent (X a) (X b) (X k) t
  have hD_pos : 0 < D := by rw [hD_eq]; exact hpos
  have hD1_pos : 0 < D1 := by rw [hD1_eq]; exact hdet2
  have hD2_pos : 0 < D2 := by rw [hD2_eq]; exact hdet1
  have hcr : D • u = D1 • x + ⟪u, cross z x⟫ • X b + D2 • z := by
    have hc0 := cramer_vec x (X b) z u
    have h1 : ⟪u, cross (X b) z⟫ = D1 := by
      rw [real_inner_comm, ← turnDet_eq_inner_cross]; exact turnDet_cyc2 _ _ _
    have h2 : ⟪u, cross x (X b)⟫ = D2 := by
      rw [real_inner_comm, ← turnDet_eq_inner_cross]
    rw [h1, h2] at hc0
    exact hc0
  have hzx : ⟪u, cross z x⟫ = 0 := by
    have hdot := congrArg (fun w => ⟪X b, w⟫) hcr
    rw [real_inner_smul_right, hbu, mul_zero,
      inner_add_right, inner_add_right,
      real_inner_smul_right, hbx, mul_zero,
      real_inner_smul_right, hbb, mul_one,
      real_inner_smul_right, hbz, mul_zero,
      zero_add, add_zero] at hdot
    exact hdot.symm
  rw [hzx, zero_smul, add_zero] at hcr
  let lam := D1 / D
  let mu := D2 / D
  have hlam : 0 < lam := div_pos hD1_pos hD_pos
  have hmu : 0 < mu := div_pos hD2_pos hD_pos
  have hu_lin : u = lam • x + mu • z := by
    apply smul_right_injective E hD_pos.ne'
    dsimp only
    rw [hcr, smul_add, smul_smul, smul_smul]
    have h1 : D * lam = D1 := mul_div_cancel₀ D1 hD_pos.ne'
    have h2 : D * mu = D2 := mul_div_cancel₀ D2 hD_pos.ne'
    rw [h1, h2]
  have hnorm_u : 1 - t ^ 2 = (lam ^ 2 + mu ^ 2) * (1 - t ^ 2) + 2 * lam * mu * ⟪x, z⟫ := by
    calc 1 - t ^ 2 = ⟪u, u⟫ := huu.symm
      _ = ⟪lam • x + mu • z, lam • x + mu • z⟫ := by rw [hu_lin]
      _ = (lam ^ 2 + mu ^ 2) * (1 - t ^ 2) + 2 * lam * mu * ⟪x, z⟫ := by
        rw [inner_add_left, inner_add_right, inner_add_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          hxx, hzz, real_inner_comm x z]
        ring
  have hac_lt : ⟪X a, X c⟫ < 1 := inner_lt_one_of_ne hSt.config hac
  have hxz_lt : ⟪x, z⟫ < 1 - t ^ 2 := by rw [hxz]; linarith
  have hsum_sq : 1 - t ^ 2 < (lam + mu) ^ 2 * (1 - t ^ 2) := by
    have h2lm : 0 < 2 * lam * mu := by positivity
    have hmul : 2 * lam * mu * ⟪x, z⟫ < 2 * lam * mu * (1 - t ^ 2) :=
      mul_lt_mul_of_pos_left hxz_lt h2lm
    linarith
  have hs2 : 0 < 1 - t ^ 2 := by nlinarith
  have hlam_mu_sq : 1 < (lam + mu) ^ 2 := by
    have h1 : 1 * (1 - t ^ 2) < (lam + mu) ^ 2 * (1 - t ^ 2) := by linarith
    exact lt_of_mul_lt_mul_right h1 hs2.le
  have hlam_mu : 1 < lam + mu := by
    nlinarith [hlam_mu_sq, hlam, hmu]
  have hden_pos : 0 < 1 + ⟪X a, X c⟫ - 2 * t ^ 2 :=
    diag_denom_pos hSt hM153 hac hba hbc hdiag
  have hxzu_alg : ⟪x + z, u⟫ = (lam + mu) * (1 + ⟪X a, X c⟫ - 2 * t ^ 2) := by
    rw [hu_lin, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      hxx, hzz, hxz, real_inner_comm x z, hxz]
    ring
  have hxzu_dir : ⟪x + z, u⟫ = ⟪X a, X k⟫ + ⟪X c, X k⟫ - 2 * t ^ 2 := by
    have hab' : ⟪X a, X b⟫ = t := (real_inner_comm (X b) (X a)).trans hba.2
    have hcb' : ⟪X c, X b⟫ = t := (real_inner_comm (X b) (X c)).trans hbc.2
    simp only [x, z, u, inner_add_left, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right,
      hab', hcb', hbk.2, hbb]
    ring
  have hsum_gt : 1 + ⟪X a, X c⟫ < ⟪X a, X k⟫ + ⟪X c, X k⟫ := by
    have hmul : 1 * (1 + ⟪X a, X c⟫ - 2 * t ^ 2) < (lam + mu) * (1 + ⟪X a, X c⟫ - 2 * t ^ 2) :=
      mul_lt_mul_of_pos_right hlam_mu hden_pos
    linarith
  have hka : k ≠ a := by
    intro h
    rw [h] at hdet1
    have h0 : turnDet (X a) (X b) (X a) = 0 := by simp only [turnDet]; ring
    linarith
  have hkc : k ≠ c := by
    intro h
    rw [h] at hdet2
    have h0 : turnDet (X c) (X b) (X c) = 0 := by simp only [turnDet]; ring
    linarith
  rcases hdiag with hac_c | ⟨d, hsq⟩
  · have h1 := maxLe_symm hSt.attained hka.symm
    have h2 := maxLe_symm hSt.attained hkc.symm
    rw [hac_c.2] at hsum_gt
    linarith
  · have hkd : k ≠ d := by
      intro h
      rw [h] at hbk
      exact hsq.2.2.2.2.2.2.2 hbk
    have hm := (hM153 X t hSt.config ht0 ht1 a c hac).2 b d hsq.2.1
      hsq.2.2.1 (contact_symm hsq.2.2.2.1) (contact_symm hsq.2.2.2.2.2.1) hsq.2.2.2.2.1
    have h1ac_pos : 0 < 1 + ⟪X a, X c⟫ := by nlinarith [hden_pos]
    have hcoef_pos : 0 < 2 * t / (1 + ⟪X a, X c⟫) := div_pos (by linarith) h1ac_pos
    have hdot := congrArg (fun w => ⟪w, X k⟫) hm.1
    rw [inner_add_left, real_inner_smul_left, inner_add_left, hbk.2] at hdot
    have hdk : ⟪X d, X k⟫ ≤ t := maxLe_symm hSt.attained hkd.symm
    have hrhs_gt : 2 * t < (2 * t / (1 + ⟪X a, X c⟫)) * (⟪X a, X k⟫ + ⟪X c, X k⟫) := by
      have hmul := mul_lt_mul_of_pos_left hsum_gt hcoef_pos
      have hid : (2 * t / (1 + ⟪X a, X c⟫)) * (1 + ⟪X a, X c⟫) = 2 * t :=
        div_mul_cancel₀ _ h1ac_pos.ne'
      linarith
    linarith

end M155Work
open M155Work

theorem verifiedM155 (hM153 : M153) : M155 := by
  intro n X t hSt a b c hac hba hbc hdiag
  have ht0 : 0 < t := hSt.pos
  have ht1 : t < 1 := lt_of_le_of_lt hSt.upper codeQ_lt_one
  let x : E := X a - t • X b
  let z : E := X c - t • X b
  have hbb : ‖X b‖ ^ 2 = 1 := by rw [hSt.config.2 b, one_pow]
  have haa : ‖X a‖ ^ 2 = 1 := by rw [hSt.config.2 a, one_pow]
  have hcc : ‖X c‖ ^ 2 = 1 := by rw [hSt.config.2 c, one_pow]
  have hbx : ⟪X b, x⟫ = 0 := by
    dsimp only [x]
    rw [inner_sub_right, real_inner_smul_right, hba.2, real_inner_self_eq_norm_sq, hbb]; ring
  have hbz : ⟪X b, z⟫ = 0 := by
    dsimp only [z]
    rw [inner_sub_right, real_inner_smul_right, hbc.2, real_inner_self_eq_norm_sq, hbb]; ring
  have hxx : ‖x‖ ^ 2 = 1 - t ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [x]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, haa, hba.2, real_inner_comm (X b) (X a), hba.2,
      real_inner_self_eq_norm_sq, hbb]
    ring
  have hzz : ‖z‖ ^ 2 = 1 - t ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [z]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hcc, hbc.2, real_inner_comm (X b) (X c), hbc.2,
      real_inner_self_eq_norm_sq, hbb]
    ring
  have hxz : ⟪x, z⟫ = ⟪X a, X c⟫ - t ^ 2 := by
    dsimp only [x, z]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (X b) (X a), hba.2, hbc.2, real_inner_self_eq_norm_sq, hbb]
    ring
  have hbcross0 : cross (X b) (cross x z) = 0 := by
    simp only [bac_cab, hbz, hbx, zero_smul, sub_self]
  have hdet_sq : turnDet (X a) (X b) (X c) ^ 2 =
      (1 - ⟪X a, X c⟫) * (1 + ⟪X a, X c⟫ - 2 * t ^ 2) := by
    have h0 : ‖cross (X b) (cross x z)‖ ^ 2 = 0 := by rw [hbcross0, norm_zero, zero_pow two_ne_zero]
    rw [norm_cross_sq, hbb, one_mul, norm_cross_sq, hxx, hzz, hxz] at h0
    have hinner_det : ⟪X b, cross x z⟫ ^ 2 = turnDet (X a) (X b) (X c) ^ 2 := by
      have hdet_eq : turnDet x z (X b) = -turnDet (X a) (X b) (X c) := by
        simp only [x, z, turnDet, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [real_inner_comm (cross x z) (X b), ← turnDet_eq_inner_cross, hdet_eq, neg_sq]
    rw [hinner_det] at h0
    linarith
  have hac_lt : ⟪X a, X c⟫ < 1 := inner_lt_one_of_ne hSt.config hac
  have hden_pos : 0 < 1 + ⟪X a, X c⟫ - 2 * t ^ 2 := diag_denom_pos hSt hM153 hac hba hbc hdiag
  have hsq_pos : 0 < turnDet (X a) (X b) (X c) ^ 2 := by
    rw [hdet_sq]
    exact mul_pos (sub_pos.mpr hac_lt) hden_pos
  have hne0 : turnDet (X a) (X b) (X c) ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hsq_pos
    exact lt_irrefl 0 hsq_pos
  rcases lt_or_gt_of_ne hne0 with hneg | hpos
  · right
    have hpos' : 0 < turnDet (X c) (X b) (X a) := by
      have hsw : turnDet (X c) (X b) (X a) = -turnDet (X a) (X b) (X c) := by
        simp only [turnDet]; ring
      linarith
    have hdiag' : contact X t c a ∨ ∃ d, SquareContact X t c b a d := by
      rcases hdiag with h | ⟨d, h⟩
      · exact Or.inl (contact_symm h)
      · exact Or.inr ⟨d, square_swap h⟩
    exact short_pos_case hSt hM153 hac.symm hbc hba hdiag' hpos'
  · left
    exact short_pos_case hSt hM153 hac hba hbc hdiag hpos

end Sphere.Proofs
