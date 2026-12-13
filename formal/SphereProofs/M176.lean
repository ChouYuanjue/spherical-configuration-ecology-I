import SphereTasks.Part1TamAngles

noncomputable section
namespace Sphere.Proofs
open Sphere.Tasks Sphere.Tasks.Coding
open scoped RealInnerProductSpace BigOperators

namespace M176Work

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

private lemma cross_add_left (a b c : E) : cross (a + b) c = cross a c + cross b c := by
  ext k
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl <;> simp only [cross, xyz0, xyz1, xyz2, PiLp.add_apply] <;> ring

private lemma cross_add_right (a b c : E) : cross a (b + c) = cross a b + cross a c := by
  ext k
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl <;> simp only [cross, xyz0, xyz1, xyz2, PiLp.add_apply] <;> ring

private lemma cross_smul_left (r : ℝ) (a b : E) : cross (r • a) b = r • cross a b := by
  ext k
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl <;>
    simp only [cross, xyz0, xyz1, xyz2, PiLp.smul_apply, smul_eq_mul] <;> ring

private lemma cross_smul_right (r : ℝ) (a b : E) : cross a (r • b) = r • cross a b := by
  ext k
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl <;>
    simp only [cross, xyz0, xyz1, xyz2, PiLp.smul_apply, smul_eq_mul] <;> ring

private lemma cross_self (a : E) : cross a a = 0 := by
  ext k
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl <;> simp only [cross, xyz0, xyz1, xyz2, PiLp.zero_apply] <;> ring

private lemma orth_basis_identity (e v z : E) :
    (⟪e, e⟫ * ⟪v, v⟫ - ⟪e, v⟫ ^ 2) • z =
      (⟪v, v⟫ * ⟪e, z⟫ - ⟪e, v⟫ * ⟪v, z⟫) • e +
      (⟪e, e⟫ * ⟪v, z⟫ - ⟪e, v⟫ * ⟪e, z⟫) • v +
      ⟪cross e v, z⟫ • cross e v := by
  ext k
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl <;>
    simp only [inner_fin3, cross, xyz0, xyz1, xyz2, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] <;>
    ring

private def tang (b x : E) : E := x - ⟪b, x⟫ • b

private lemma corner_symm (a b c : E) : corner a b c = corner c b a := by
  simp only [corner, real_inner_comm, mul_comm]

private lemma tang_inner_self_zero (b x : E) (hb : ‖b‖ = 1) : ⟪b, tang b x⟫ = 0 := by
  have hbb : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
  dsimp only [tang]
  rw [inner_sub_right, inner_smul_right, hbb, mul_one, sub_self]

private lemma tang_cross_inner (b x y : E) :
    ⟪cross (tang b x) (tang b y), b⟫ = turnDet x y b := by
  have h1 : ⟪cross x y, b⟫ = turnDet x y b := by
    rw [real_inner_comm, ← turnDet_eq_inner_cross, turnDet_cyc1]
  have h2 : ⟪cross x b, b⟫ = 0 := by
    rw [real_inner_comm, ← turnDet_eq_inner_cross]; simp only [turnDet]; ring
  have h3 : ⟪cross b y, b⟫ = 0 := by
    rw [real_inner_comm, ← turnDet_eq_inner_cross]; simp only [turnDet]; ring
  dsimp only [tang]
  simp only [sub_eq_add_neg, cross_add_left, cross_add_right, ← neg_smul,
    cross_smul_left, cross_smul_right, cross_self, smul_zero, add_zero,
    inner_add_left, inner_smul_left, h1, h2, h3]
  ring

private lemma tang_norm_pos {b x y : E} (hb : ‖b‖ = 1) (hdet : 0 < turnDet x y b) :
    0 < ‖tang b x‖ ∧ 0 < ‖tang b y‖ := by
  have hcross_pos : 0 < ‖cross (tang b x) (tang b y)‖ := by
    have hc : ⟪cross (tang b x) (tang b y), b⟫ = turnDet x y b := tang_cross_inner b x y
    have hcs := (le_abs_self _).trans (abs_real_inner_le_norm (cross (tang b x) (tang b y)) b)
    rw [hb, mul_one, hc] at hcs
    linarith
  have hx_pos : 0 < ‖tang b x‖ := by
    by_contra hle
    have h0 : tang b x = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg _))
    have hsq : ‖cross (tang b x) (tang b y)‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, binet_cauchy, h0]
      simp
    have hpos_sq : 0 < ‖cross (tang b x) (tang b y)‖ ^ 2 := sq_pos_of_pos hcross_pos
    linarith
  have hy_pos : 0 < ‖tang b y‖ := by
    by_contra hle
    have h0 : tang b y = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg _))
    have hsq : ‖cross (tang b x) (tang b y)‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, binet_cauchy, h0]
      simp
    have hpos_sq : 0 < ‖cross (tang b x) (tang b y)‖ ^ 2 := sq_pos_of_pos hcross_pos
    linarith
  exact ⟨hx_pos, hy_pos⟩

private lemma plane_arccos_add {e u v w : E}
    (he : ‖e‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (heu : ⟪e, u⟫ = 0) (hev : ⟪e, v⟫ = 0) (hew : ⟪e, w⟫ = 0)
    (huv : 0 < ⟪cross u v, e⟫) (hvw : 0 < ⟪cross v w, e⟫) (huw : 0 < ⟪cross u w, e⟫) :
    Real.arccos ⟪u, w⟫ = Real.arccos ⟪u, v⟫ + Real.arccos ⟪v, w⟫ := by
  let vp : E := cross e v
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hvp_sq : ⟪vp, vp⟫ = 1 := by
    dsimp only [vp]
    rw [binet_cauchy, hee, hvv, hev]
    ring
  have hvvp : ⟪v, vp⟫ = 0 := by
    dsimp only [vp]
    rw [← turnDet_eq_inner_cross]
    simp only [turnDet]; ring
  have hcvp : ⟪cross v vp, e⟫ = 1 := by
    have h1 : ⟪cross v vp, e⟫ = ⟪e, cross v vp⟫ := real_inner_comm _ _
    have h2 : ⟪e, cross v vp⟫ = ⟪cross e v, vp⟫ := by
      rw [← turnDet_eq_inner_cross, turnDet_cyc2, turnDet_eq_inner_cross, real_inner_comm]
    rw [h1, h2]
    exact hvp_sq
  have hcpv : ⟪cross vp v, e⟫ = -1 := by
    have h1 : cross vp v = (-1 : ℝ) • cross v vp := by
      ext k
      have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      rcases hk with rfl | rfl | rfl <;>
        simp only [cross, xyz0, xyz1, xyz2, PiLp.smul_apply, smul_eq_mul] <;> ring
    rw [h1, inner_smul_left, conj_trivial, hcvp]
    ring
  have hexpand (z : E) (hez : ⟪e, z⟫ = 0) : z = ⟪v, z⟫ • v + ⟪vp, z⟫ • vp := by
    have hid := orth_basis_identity e v z
    rw [hee, hvv, hev, hez] at hid
    simpa [vp] using hid
  have hu_exp : u = ⟪v, u⟫ • v + ⟪vp, u⟫ • vp := hexpand u heu
  have hw_exp : w = ⟪v, w⟫ • v + ⟪vp, w⟫ • vp := hexpand w hew
  have hu_sq : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hw_sq : ⟪w, w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
  have hnorm_u : ⟪v, u⟫ ^ 2 + ⟪vp, u⟫ ^ 2 = 1 := by
    have h1 : ⟪u, u⟫ = ⟪v, u⟫ ^ 2 + ⟪vp, u⟫ ^ 2 := by
      conv_lhs => rw [hu_exp]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, hvv, hvp_sq, real_inner_comm v vp, hvvp]
      ring
    linarith
  have hnorm_w : ⟪v, w⟫ ^ 2 + ⟪vp, w⟫ ^ 2 = 1 := by
    have h1 : ⟪w, w⟫ = ⟪v, w⟫ ^ 2 + ⟪vp, w⟫ ^ 2 := by
      conv_lhs => rw [hw_exp]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, hvv, hvp_sq, real_inner_comm v vp, hvvp]
      ring
    linarith
  have huv_eq : ⟪cross u v, e⟫ = -⟪vp, u⟫ := by
    conv_lhs => rw [hu_exp]
    simp only [cross_add_left, cross_smul_left, cross_self, smul_zero, zero_add,
      inner_smul_left, conj_trivial, hcpv]
    ring
  have hvw_eq : ⟪cross v w, e⟫ = ⟪vp, w⟫ := by
    conv_lhs => rw [hw_exp]
    simp only [cross_add_right, cross_smul_right, cross_self, smul_zero, zero_add,
      inner_smul_left, conj_trivial, hcvp]
    ring
  have hs1 : ⟪vp, u⟫ < 0 := by linarith
  have hs2 : 0 < ⟪vp, w⟫ := by linarith
  have hsqrt1 : Real.sqrt (1 - ⟪u, v⟫ ^ 2) = -⟪vp, u⟫ := by
    rw [real_inner_comm v u]
    have hsq : 1 - ⟪v, u⟫ ^ 2 = (-⟪vp, u⟫) ^ 2 := by linarith
    rw [hsq, Real.sqrt_sq (by linarith)]
  have hsqrt2 : Real.sqrt (1 - ⟪v, w⟫ ^ 2) = ⟪vp, w⟫ := by
    have hsq : 1 - ⟪v, w⟫ ^ 2 = ⟪vp, w⟫ ^ 2 := by linarith
    rw [hsq, Real.sqrt_sq hs2.le]
  have huv_b : -1 ≤ ⟪u, v⟫ ∧ ⟪u, v⟫ ≤ 1 := by
    have h := abs_real_inner_le_norm u v; rw [hu, hv, mul_one] at h; exact abs_le.mp h
  have hvw_b : -1 ≤ ⟪v, w⟫ ∧ ⟪v, w⟫ ≤ 1 := by
    have h := abs_real_inner_le_norm v w; rw [hv, hw, mul_one] at h; exact abs_le.mp h
  have hdot_uw : ⟪u, w⟫ = Real.cos (Real.arccos ⟪u, v⟫ + Real.arccos ⟪v, w⟫) := by
    have hcalc : ⟪u, w⟫ = ⟪u, v⟫ * ⟪v, w⟫ + ⟪vp, u⟫ * ⟪vp, w⟫ := by
      conv_lhs => rw [hu_exp, hw_exp]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, hvv, hvp_sq, real_inner_comm v vp, hvvp, real_inner_comm u v]
      ring
    rw [hcalc, Real.cos_add, Real.cos_arccos huv_b.1 huv_b.2, Real.cos_arccos hvw_b.1 hvw_b.2,
      Real.sin_arccos, Real.sin_arccos, hsqrt1, hsqrt2]
    ring
  have hcross_uw : 0 < Real.sin (Real.arccos ⟪u, v⟫ + Real.arccos ⟪v, w⟫) := by
    have hcalc : ⟪cross u w, e⟫ = ⟪u, v⟫ * ⟪vp, w⟫ - ⟪vp, u⟫ * ⟪v, w⟫ := by
      conv_lhs => rw [hu_exp, hw_exp]
      simp only [cross_add_left, cross_add_right, cross_smul_left, cross_smul_right,
        cross_self, smul_zero, zero_add, add_zero, inner_add_left, inner_smul_left,
        conj_trivial, hcvp, hcpv, real_inner_comm u v]
      ring
    rw [Real.sin_add, Real.sin_arccos, Real.sin_arccos, Real.cos_arccos huv_b.1 huv_b.2,
      Real.cos_arccos hvw_b.1 hvw_b.2, hsqrt1, hsqrt2]
    linarith
  have hle_pi : Real.arccos ⟪u, v⟫ + Real.arccos ⟪v, w⟫ ≤ Real.pi := by
    by_contra hgt
    rw [not_le] at hgt
    have hsub0 : 0 ≤ Real.arccos ⟪u, v⟫ + Real.arccos ⟪v, w⟫ - Real.pi := by linarith
    have hsubpi : Real.arccos ⟪u, v⟫ + Real.arccos ⟪v, w⟫ - Real.pi ≤ Real.pi := by
      linarith [Real.arccos_le_pi ⟪u, v⟫, Real.arccos_le_pi ⟪v, w⟫]
    have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi hsub0 hsubpi
    rw [Real.sin_sub_pi] at hsin_nn
    linarith
  have hge_0 : 0 ≤ Real.arccos ⟪u, v⟫ + Real.arccos ⟪v, w⟫ :=
    add_nonneg (Real.arccos_nonneg _) (Real.arccos_nonneg _)
  rw [hdot_uw, Real.arccos_cos hge_0 hle_pi]

private lemma corner_add {a b c d : E}
    (hb : ‖b‖ = 1)
    (hab : 0 < turnDet a c b) (hbc : 0 < turnDet c d b) (hac : 0 < turnDet a d b) :
    corner a b d = corner a b c + corner c b d := by
  obtain ⟨ha_pos, hc_pos⟩ := tang_norm_pos hb hab
  obtain ⟨_, hd_pos⟩ := tang_norm_pos hb hbc
  let u : E := (1 / ‖tang b a‖) • tang b a
  let v : E := (1 / ‖tang b c‖) • tang b c
  let w : E := (1 / ‖tang b d‖) • tang b d
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_cancel ha_pos.ne']
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_cancel hc_pos.ne']
  have hw : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_cancel hd_pos.ne']
  have heu : ⟪b, u⟫ = 0 := by
    dsimp only [u]; rw [inner_smul_right, tang_inner_self_zero b a hb, mul_zero]
  have hev : ⟪b, v⟫ = 0 := by
    dsimp only [v]; rw [inner_smul_right, tang_inner_self_zero b c hb, mul_zero]
  have hew : ⟪b, w⟫ = 0 := by
    dsimp only [w]; rw [inner_smul_right, tang_inner_self_zero b d hb, mul_zero]
  have huv_pos : 0 < ⟪cross u v, b⟫ := by
    dsimp only [u, v]
    rw [cross_smul_left, cross_smul_right, inner_smul_left, inner_smul_left,
      conj_trivial, conj_trivial, tang_cross_inner]
    positivity
  have hvw_pos : 0 < ⟪cross v w, b⟫ := by
    dsimp only [v, w]
    rw [cross_smul_left, cross_smul_right, inner_smul_left, inner_smul_left,
      conj_trivial, conj_trivial, tang_cross_inner]
    positivity
  have huw_pos : 0 < ⟪cross u w, b⟫ := by
    dsimp only [u, w]
    rw [cross_smul_left, cross_smul_right, inner_smul_left, inner_smul_left,
      conj_trivial, conj_trivial, tang_cross_inner]
    positivity
  have hplane := plane_arccos_add hb hu hv hw heu hev hew huv_pos hvw_pos huw_pos
  have hc1 : corner a b c = Real.arccos ⟪u, v⟫ := by
    dsimp only [corner, u, v, tang]
    congr 1
    rw [inner_smul_left, inner_smul_right, conj_trivial]
    ring
  have hc2 : corner c b d = Real.arccos ⟪v, w⟫ := by
    dsimp only [corner, v, w, tang]
    congr 1
    rw [inner_smul_left, inner_smul_right, conj_trivial]
    ring
  have hc3 : corner a b d = Real.arccos ⟪u, w⟫ := by
    dsimp only [corner, u, w, tang]
    congr 1
    rw [inner_smul_left, inner_smul_right, conj_trivial]
    ring
  linarith

end M176Work
open M176Work

theorem verifiedM176 (hM175 : M175) : M176 := by
  intro N hN hcyc
  have d012 : 0 < turnDet (N 0) (N 1) (N 2) := hcyc 0 1 2 (by decide) (by decide)
  have d013 : 0 < turnDet (N 0) (N 1) (N 3) := hcyc 0 1 3 (by decide) (by decide)
  have d014 : 0 < turnDet (N 0) (N 1) (N 4) := hcyc 0 1 4 (by decide) (by decide)
  have d023 : 0 < turnDet (N 0) (N 2) (N 3) := hcyc 0 2 3 (by decide) (by decide)
  have d024 : 0 < turnDet (N 0) (N 2) (N 4) := hcyc 0 2 4 (by decide) (by decide)
  have d034 : 0 < turnDet (N 0) (N 3) (N 4) := hcyc 0 3 4 (by decide) (by decide)
  have d123 : 0 < turnDet (N 1) (N 2) (N 3) := hcyc 1 2 3 (by decide) (by decide)
  have d234 : 0 < turnDet (N 2) (N 3) (N 4) := hcyc 2 3 4 (by decide) (by decide)
  have ht1 := hM175 (N 0) (N 1) (N 2) (hN 0) (hN 1) (hN 2) d012
  have ht2 := hM175 (N 0) (N 2) (N 3) (hN 0) (hN 2) (hN 3) d023
  have ht3 := hM175 (N 0) (N 3) (N 4) (hN 0) (hN 3) (hN 4) d034
  have hc2 : corner (N 3) (N 2) (N 1) = corner (N 3) (N 2) (N 0) + corner (N 0) (N 2) (N 1) :=
    corner_add (hN 2) (by rw [turnDet_cyc1]; exact d023) d012
      (by rw [turnDet_cyc1]; exact d123)
  have hc3 : corner (N 4) (N 3) (N 2) = corner (N 4) (N 3) (N 0) + corner (N 0) (N 3) (N 2) :=
    corner_add (hN 3) (by rw [turnDet_cyc1]; exact d034) d023
      (by rw [turnDet_cyc1]; exact d234)
  have hc0a : corner (N 1) (N 0) (N 3) = corner (N 1) (N 0) (N 2) + corner (N 2) (N 0) (N 3) :=
    corner_add (hN 0) (by rw [turnDet_cyc2]; exact d012) (by rw [turnDet_cyc2]; exact d023)
      (by rw [turnDet_cyc2]; exact d013)
  have hc0b : corner (N 1) (N 0) (N 4) = corner (N 1) (N 0) (N 3) + corner (N 3) (N 0) (N 4) :=
    corner_add (hN 0) (by rw [turnDet_cyc2]; exact d013) (by rw [turnDet_cyc2]; exact d034)
      (by rw [turnDet_cyc2]; exact d014)
  have hsum :
      ∑ i : Fin 5, corner (N i) (N (i + 1)) (N (i + 2)) =
        corner (N 0) (N 1) (N 2) + corner (N 1) (N 2) (N 3) + corner (N 2) (N 3) (N 4) +
        corner (N 3) (N 4) (N 0) + corner (N 4) (N 0) (N 1) := by
    rw [Fin.sum_univ_five]
    rfl
  linarith [ht1, ht2, ht3, hc2, hc3, hc0a, hc0b, hsum,
    corner_symm (N 1) (N 2) (N 3), corner_symm (N 2) (N 3) (N 4),
    corner_symm (N 4) (N 0) (N 1), corner_symm (N 0) (N 2) (N 3),
    corner_symm (N 0) (N 3) (N 4), corner_symm (N 1) (N 2) (N 0),
    corner_symm (N 2) (N 3) (N 0), corner_symm (N 2) (N 0) (N 1),
    corner_symm (N 3) (N 0) (N 2), corner_symm (N 4) (N 0) (N 3)]

end Sphere.Proofs
