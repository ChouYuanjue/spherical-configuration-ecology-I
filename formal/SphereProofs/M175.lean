import SphereTasks.Part1TamAngles

namespace Sphere.Proofs
open Sphere.Tasks Sphere.Tasks.Coding
open scoped RealInnerProductSpace BigOperators

namespace M175Work

private lemma inner_eq_sum_fin3 (x y : E) : ⟪x, y⟫ = ∑ b : Fin 3, x b * y b := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma inner_fin3 (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [inner_eq_sum_fin3, Fin.sum_univ_three]

private lemma xyz0 (a b c : ℝ) : (xyz a b c) 0 = a := rfl
private lemma xyz1 (a b c : ℝ) : (xyz a b c) 1 = b := rfl
private lemma xyz2 (a b c : ℝ) : (xyz a b c) 2 = c := rfl

private def cross (a b : E) : E :=
  xyz (a 1 * b 2 - a 2 * b 1) (a 2 * b 0 - a 0 * b 2) (a 0 * b 1 - a 1 * b 0)

private lemma turnDet_eq_inner_cross (a b c : E) : turnDet a b c = ⟪a, cross b c⟫ := by
  simp only [turnDet, inner_fin3, cross, xyz0, xyz1, xyz2]

private lemma turnDet_cyc1 (a b c : E) : turnDet a b c = turnDet b c a := by
  simp only [turnDet]; ring

private lemma turnDet_cyc2 (a b c : E) : turnDet a b c = turnDet c a b := by
  simp only [turnDet]; ring

private lemma binet_cauchy (a b c d : E) :
    ⟪cross a b, cross c d⟫ = ⟪a, c⟫ * ⟪b, d⟫ - ⟪a, d⟫ * ⟪b, c⟫ := by
  simp only [inner_fin3, cross, xyz0, xyz1, xyz2]
  ring

private lemma cross_norm_pos_of_turnDet {a b c : E}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (ht : 0 < turnDet a b c) :
    0 < ‖cross a b‖ ∧ 0 < ‖cross b c‖ ∧ 0 < ‖cross c a‖ := by
  have hpos (x y z : E) (hx : ‖x‖ = 1) (hdet : 0 < turnDet x y z) : 0 < ‖cross y z‖ := by
    rw [turnDet_eq_inner_cross] at hdet
    have hcs := (le_abs_self ⟪x, cross y z⟫).trans (abs_real_inner_le_norm x (cross y z))
    rw [hx, one_mul] at hcs
    linarith
  exact ⟨hpos c a b hc (by rw [← turnDet_cyc2]; exact ht),
    hpos a b c ha ht,
    hpos b c a hb (by rw [← turnDet_cyc1]; exact ht)⟩

private lemma corner_eq_pi_sub {a b c : E}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (_hab : 0 < ‖cross a b‖) (_hbc : 0 < ‖cross b c‖) :
    let u : E := (1 / ‖cross a b‖) • cross a b
    let v : E := (1 / ‖cross b c‖) • cross b c
    corner a b c = Real.pi - Real.arccos ⟪u, v⟫ := by
  intro u v
  dsimp only [corner]
  have hba1 : ⟪b, a⟫ = ⟪a, b⟫ := real_inner_comm a b
  have hbb : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
  have haa : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
  have hcc : ⟪c, c⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hc, one_pow]
  have hup_sq : ‖a - ⟪b, a⟫ • b‖ ^ 2 = ‖cross a b‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, binet_cauchy]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      conj_trivial, haa, hbb, hba1]
    ring
  have hvp_sq : ‖c - ⟪b, c⟫ • b‖ ^ 2 = ‖cross b c‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, binet_cauchy]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      conj_trivial, hcc, hbb, real_inner_comm b c]
    ring
  have hup_norm : ‖a - ⟪b, a⟫ • b‖ = ‖cross a b‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hup_sq
  have hvp_norm : ‖c - ⟪b, c⟫ • b‖ = ‖cross b c‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hvp_sq
  have hdot : ⟪a - ⟪b, a⟫ • b, c - ⟪b, c⟫ • b⟫ = -⟪cross a b, cross b c⟫ := by
    rw [binet_cauchy]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      conj_trivial, hbb, real_inner_comm b a]
    ring
  have huv : ⟪u, v⟫ = ⟪cross a b, cross b c⟫ / (‖cross a b‖ * ‖cross b c‖) := by
    dsimp only [u, v]
    rw [inner_smul_left, inner_smul_right, conj_trivial]
    ring
  rw [hup_norm, hvp_norm, hdot, neg_div, ← huv, Real.arccos_neg]

private lemma spherical_triangle (x y z : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    Real.arccos ⟪x, z⟫ ≤ Real.arccos ⟪x, y⟫ + Real.arccos ⟪y, z⟫ := by
  by_cases hsum : Real.pi ≤ Real.arccos ⟪x, y⟫ + Real.arccos ⟪y, z⟫
  · exact (Real.arccos_le_pi _).trans hsum
  · push Not at hsum
    have hxy_b : -1 ≤ ⟪x, y⟫ ∧ ⟪x, y⟫ ≤ 1 := by
      have h := abs_real_inner_le_norm x y
      rw [hx, hy, mul_one] at h
      exact abs_le.mp h
    have hyz_b : -1 ≤ ⟪y, z⟫ ∧ ⟪y, z⟫ ≤ 1 := by
      have h := abs_real_inner_le_norm y z
      rw [hy, hz, mul_one] at h
      exact abs_le.mp h
    have hxz_b : -1 ≤ ⟪x, z⟫ ∧ ⟪x, z⟫ ≤ 1 := by
      have h := abs_real_inner_le_norm x z
      rw [hx, hz, mul_one] at h
      exact abs_le.mp h
    have hcos_xy : Real.cos (Real.arccos ⟪x, y⟫) = ⟪x, y⟫ := Real.cos_arccos hxy_b.1 hxy_b.2
    have hcos_yz : Real.cos (Real.arccos ⟪y, z⟫) = ⟪y, z⟫ := Real.cos_arccos hyz_b.1 hyz_b.2
    have hsin_xy : Real.sin (Real.arccos ⟪x, y⟫) = Real.sqrt (1 - ⟪x, y⟫ ^ 2) := Real.sin_arccos _
    have hsin_yz : Real.sin (Real.arccos ⟪y, z⟫) = Real.sqrt (1 - ⟪y, z⟫ ^ 2) := Real.sin_arccos _
    let xp : E := x - ⟪x, y⟫ • y
    let zp : E := z - ⟪y, z⟫ • y
    have hyy : ⟪y, y⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hy, one_pow]
    have hxx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
    have hzz : ⟪z, z⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hz, one_pow]
    have hxp_sq : ‖xp‖ ^ 2 = 1 - ⟪x, y⟫ ^ 2 := by
      dsimp only [xp]
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        conj_trivial, hxx, hyy, real_inner_comm y x]
      ring
    have hzp_sq : ‖zp‖ ^ 2 = 1 - ⟪y, z⟫ ^ 2 := by
      dsimp only [zp]
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        conj_trivial, hzz, hyy, real_inner_comm z y]
      ring
    have hxp_norm : ‖xp‖ = Real.sqrt (1 - ⟪x, y⟫ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg xp), hxp_sq]
    have hzp_norm : ‖zp‖ = Real.sqrt (1 - ⟪y, z⟫ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg zp), hzp_sq]
    have hdot_xpzp : ⟪xp, zp⟫ = ⟪x, z⟫ - ⟪x, y⟫ * ⟪y, z⟫ := by
      dsimp only [xp, zp]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        conj_trivial, hyy]
      ring
    have hcs : -(‖xp‖ * ‖zp‖) ≤ ⟪xp, zp⟫ :=
      (abs_le.mp (abs_real_inner_le_norm xp zp)).1
    rw [hdot_xpzp] at hcs
    have hcos_le : Real.cos (Real.arccos ⟪x, y⟫ + Real.arccos ⟪y, z⟫) ≤ ⟪x, z⟫ := by
      rw [Real.cos_add, hcos_xy, hcos_yz, hsin_xy, hsin_yz, ← hxp_norm, ← hzp_norm]
      linarith [hcs]
    have hanti := Real.arccos_le_arccos hcos_le
    rw [Real.arccos_cos (add_nonneg (Real.arccos_nonneg _) (Real.arccos_nonneg _)) hsum.le] at hanti
    exact hanti

end M175Work
open M175Work

theorem verifiedM175 : M175 := by
  intro a b c ha hb hc ht
  obtain ⟨hab, hbc, hca⟩ := cross_norm_pos_of_turnDet ha hb hc ht
  let u : E := (1 / ‖cross a b‖) • cross a b
  let v : E := (1 / ‖cross b c‖) • cross b c
  let w : E := (1 / ‖cross c a‖) • cross c a
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_cancel hab.ne']
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_cancel hbc.ne']
  have hw : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_cancel hca.ne']
  have h1 : corner c a b = Real.pi - Real.arccos ⟪w, u⟫ := corner_eq_pi_sub hc ha hb hca hab
  have h2 : corner a b c = Real.pi - Real.arccos ⟪u, v⟫ := corner_eq_pi_sub ha hb hc hab hbc
  have h3 : corner b c a = Real.pi - Real.arccos ⟪v, w⟫ := corner_eq_pi_sub hb hc ha hbc hca
  have htri := spherical_triangle u (-v) w hu (by simpa using hv) hw
  rw [inner_neg_right, inner_neg_left, Real.arccos_neg, Real.arccos_neg, real_inner_comm w u] at htri
  linarith

end Sphere.Proofs
