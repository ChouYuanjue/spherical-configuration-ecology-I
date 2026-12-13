import SphereTasks.Part1TamLocal

noncomputable section
namespace Sphere.Proofs
open Sphere.Tasks Sphere.Tasks.Coding
open scoped RealInnerProductSpace BigOperators

namespace M149Work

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
  fin_cases k <;>
    simp [cross, inner_fin3, xyz] <;>
    ring

private lemma cross_anticomm (a b : E) : cross a b = -cross b a := by
  ext k
  fin_cases k <;> simp [cross, xyz] <;> ring

private lemma cramer_vec (a b c y : E) :
    turnDet a b c • y =
      ⟪y, cross b c⟫ • a + ⟪y, cross c a⟫ • b + ⟪y, cross a b⟫ • c := by
  ext k
  fin_cases k <;>
    simp [turnDet, inner_fin3, cross, xyz] <;> ring

private lemma codeQ_lt_one : codeQ < 1 := by
  have hs : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  dsimp only [codeQ]
  rw [div_lt_one (by linarith)]
  linarith

private lemma basis_expand {x e : E} (hx : ‖x‖ = 1) (he : ‖e‖ = 1) (hxe : ⟪x, e⟫ = 0)
    (y : E) :
    y = ⟪y, e⟫ • e + ⟪y, x⟫ • x + ⟪y, cross e x⟫ • cross e x := by
  let w := cross e x
  have hex : ⟪e, x⟫ = 0 := by rw [real_inner_comm]; exact hxe
  have hxx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hww : ⟪w, w⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_cross_sq, he, hx, hex]
    norm_num
  have hdet : turnDet e x w = 1 := by rw [turnDet_eq_inner_cross]; exact hww
  have hxw : cross x w = e := by
    dsimp only [w]
    rw [bac_cab, hxx, hxe, one_smul, zero_smul, sub_zero]
  have hwe : cross w e = x := by
    dsimp only [w]
    rw [cross_anticomm, bac_cab, hex, hee, neg_sub, one_smul, zero_smul, sub_zero]
  have hcr := cramer_vec e x w y
  rw [hdet, one_smul, hxw, hwe] at hcr
  exact hcr

private lemma exists_tangent_frame {x : E} (hx : ‖x‖ = 1) :
    ∃ e w : E, ‖e‖ = 1 ∧ ‖w‖ = 1 ∧ ⟪x, e⟫ = 0 ∧ ⟪x, w⟫ = 0 ∧ ⟪e, w⟫ = 0 ∧
      w = cross e x ∧ turnDet e x w = 1 := by
  have hxx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
    have h := real_inner_self_eq_norm_sq x
    rw [hx, one_pow, inner_fin3] at h
    nlinarith [h]
  have ⟨b, hb_norm, hxb_lt⟩ : ∃ b : E, ‖b‖ = 1 ∧ ⟪x, b⟫ ^ 2 < 1 := by
    by_cases h0 : x 0 ^ 2 < 1 / 2
    · refine ⟨xyz 1 0 0, ?_, ?_⟩
      · have hsq : ‖xyz (1 : ℝ) 0 0‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq, inner_fin3, xyz0, xyz1, xyz2]; norm_num
        nlinarith [norm_nonneg (xyz (1 : ℝ) 0 0)]
      · rw [inner_fin3, xyz0, xyz1, xyz2]; linarith
    · refine ⟨xyz 0 1 0, ?_, ?_⟩
      · have hsq : ‖xyz (0 : ℝ) 1 0‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq, inner_fin3, xyz0, xyz1, xyz2]; norm_num
        nlinarith [norm_nonneg (xyz (0 : ℝ) 1 0)]
      · rw [inner_fin3, xyz0, xyz1, xyz2]
        nlinarith [sq_nonneg (x 2)]
  let u : E := b - ⟪x, b⟫ • x
  have hxu : ⟪x, u⟫ = 0 := by
    dsimp only [u]
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx, one_pow, mul_one,
      sub_self]
  have hu2 : ‖u‖ ^ 2 = 1 - ⟪x, b⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [u]
    have hbb : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb_norm, one_pow]
    have hxx1 : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
    have hbx : ⟪b, x⟫ = ⟪x, b⟫ := real_inner_comm x b
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, hbb, hbx, hxx1]
    ring
  have hu_pos : 0 < ‖u‖ := by nlinarith [norm_nonneg u]
  let e : E := (1 / ‖u‖) • u
  have he_norm : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one hu_pos.le), one_div,
      inv_mul_cancel₀ hu_pos.ne']
  have hxe : ⟪x, e⟫ = 0 := by
    dsimp only [e]
    rw [real_inner_smul_right, hxu, mul_zero]
  let w : E := cross e x
  have hw_norm : ‖w‖ = 1 := by
    have hsq : ‖w‖ ^ 2 = 1 := by
      dsimp only [w]
      rw [norm_cross_sq, he_norm, hx, real_inner_comm x e, hxe]
      norm_num
    nlinarith [norm_nonneg w]
  have hxw : ⟪x, w⟫ = 0 := by
    dsimp only [w]
    rw [real_inner_comm, ← turnDet_eq_inner_cross, turnDet]
    ring
  have hew : ⟪e, w⟫ = 0 := by
    dsimp only [w]
    rw [real_inner_comm, ← turnDet_eq_inner_cross, turnDet]
    ring
  have hdet : turnDet e x w = 1 := by
    rw [turnDet_eq_inner_cross]
    change ⟪w, w⟫ = 1
    rw [real_inner_self_eq_norm_sq, hw_norm, one_pow]
  exact ⟨e, w, he_norm, hw_norm, hxe, hxw, hew, rfl, hdet⟩

private lemma turnDet_add_left (a b c d : E) :
    turnDet (a + b) c d = turnDet a c d + turnDet b c d := by
  simp only [turnDet, PiLp.add_apply]; ring

private lemma turnDet_add_right (a b c d : E) :
    turnDet a b (c + d) = turnDet a b c + turnDet a b d := by
  simp only [turnDet, PiLp.add_apply]; ring

private lemma turnDet_smul_left (r : ℝ) (a b c : E) :
    turnDet (r • a) b c = r * turnDet a b c := by
  simp only [turnDet, PiLp.smul_apply, smul_eq_mul]; ring

private lemma turnDet_smul_right (r : ℝ) (a b c : E) :
    turnDet a b (r • c) = r * turnDet a b c := by
  simp only [turnDet, PiLp.smul_apply, smul_eq_mul]; ring

private lemma cos_two_pi_sub_aux (θ : ℝ) : Real.cos (2 * Real.pi - θ) = Real.cos θ := by
  rw [Real.cos_sub, show 2 * Real.pi = Real.pi + Real.pi by ring, Real.cos_add, Real.sin_add,
    Real.cos_pi, Real.sin_pi]
  ring

private lemma sin_two_pi_sub_aux (θ : ℝ) : Real.sin (2 * Real.pi - θ) = -Real.sin θ := by
  rw [Real.sin_sub, show 2 * Real.pi = Real.pi + Real.pi by ring, Real.cos_add, Real.sin_add,
    Real.cos_pi, Real.sin_pi]
  ring

end M149Work
open M149Work

theorem verifiedM149 : M149 := by
  intro n X t hSt v hv
  have ht0 : 0 < t := hSt.pos
  have ht1 : t < 1 := lt_of_le_of_lt hSt.upper codeQ_lt_one
  have hs2 : 0 < 1 - t ^ 2 := by nlinarith
  let s := Real.sqrt (1 - t ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hs2
  have hs_sq : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hs2.le
  obtain ⟨e, w, he_norm, hw_norm, hxe, hxw, hew, hw_eq, hdet⟩ :=
    exists_tangent_frame (hSt.config.2 v)
  have hex : ⟪e, X v⟫ = 0 := by rw [real_inner_comm]; exact hxe
  have hwx : ⟪w, X v⟫ = 0 := by rw [real_inner_comm]; exact hxw
  have hwe : ⟪w, e⟫ = 0 := by rw [real_inner_comm]; exact hew
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he_norm, one_pow]
  have hww : ⟪w, w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hw_norm, one_pow]
  have hxx : ⟪X v, X v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hSt.config.2 v, one_pow]
  have hdet_wx : turnDet w (X v) e = -1 := by
    have hskew : turnDet w (X v) e = -turnDet e (X v) w := by simp only [turnDet]; ring
    rw [hskew, hdet]
  have hdet_ee : turnDet e (X v) e = 0 := by simp only [turnDet]; ring
  have hdet_ww : turnDet w (X v) w = 0 := by simp only [turnDet]; ring
  have hdet_xl : ∀ y : E, turnDet (X v) (X v) y = 0 := fun y => by simp only [turnDet]; ring
  have hdet_xr : ∀ y : E, turnDet y (X v) (X v) = 0 := fun y => by simp only [turnDet]; ring
  let θ : Fin n → ℝ := fun i =>
    if 0 ≤ ⟪X i, w⟫ then Real.arccos (⟪X i, e⟫ / s)
    else 2 * Real.pi - Real.arccos (⟪X i, e⟫ / s)
  have hdecomp : ∀ i, contact X t v i →
      Real.cos (θ i) = ⟪X i, e⟫ / s ∧
      Real.sin (θ i) = ⟪X i, w⟫ / s ∧
      X i = t • X v + s • (Real.cos (θ i) • e + Real.sin (θ i) • w) ∧
      θ i ∈ Set.Ico 0 (2 * Real.pi) := by
    intro i hi
    have hxiv : ⟪X i, X v⟫ = t := by rw [real_inner_comm]; exact hi.2
    have hxi_exp : X i = ⟪X i, e⟫ • e + t • X v + ⟪X i, w⟫ • w := by
      have h0 := basis_expand (hSt.config.2 v) he_norm hxe (X i)
      rwa [← hw_eq, hxiv] at h0
    have hnorm_xi : ⟪X i, e⟫ ^ 2 + ⟪X i, w⟫ ^ 2 = s ^ 2 := by
      have h1 : ⟪X i, X i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hSt.config.2 i, one_pow]
      have hcalc : ⟪X i, X i⟫ = ⟪X i, e⟫ ^ 2 + t ^ 2 + ⟪X i, w⟫ ^ 2 := by
        nth_rw 2 [hxi_exp]
        rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right, hxiv]
        ring
      linarith [h1, hcalc, hs_sq]
    let c := ⟪X i, e⟫ / s
    let d := ⟪X i, w⟫ / s
    have hcd : c ^ 2 + d ^ 2 = 1 := by
      dsimp only [c, d]
      rw [div_pow, div_pow, ← add_div, hnorm_xi, div_self (pow_ne_zero 2 hs_pos.ne')]
    have hc1 : -1 ≤ c := by nlinarith [sq_nonneg d]
    have hc2 : c ≤ 1 := by nlinarith [sq_nonneg d]
    let φ := Real.arccos c
    have hcosphi : Real.cos φ = c := Real.cos_arccos hc1 hc2
    have hsinphi : Real.sin φ = |d| := by
      dsimp only [φ]
      rw [Real.sin_arccos, show 1 - c ^ 2 = d ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    have hcoord : Real.cos (θ i) = c ∧ Real.sin (θ i) = d ∧ θ i ∈ Set.Ico 0 (2 * Real.pi) := by
      dsimp only [θ]
      split_ifs with hw_nonneg
      · have hd0 : 0 ≤ d := div_nonneg hw_nonneg hs_pos.le
        rw [abs_of_nonneg hd0] at hsinphi
        exact ⟨hcosphi, hsinphi, Real.arccos_nonneg c,
          lt_of_le_of_lt (Real.arccos_le_pi c) (by linarith [Real.pi_pos])⟩
      · have hw_neg : ⟪X i, w⟫ < 0 := lt_of_not_ge hw_nonneg
        have hd_neg : d < 0 := div_neg_of_neg_of_pos hw_neg hs_pos
        rw [abs_of_neg hd_neg] at hsinphi
        have hphi_pos : 0 < φ := by
          refine lt_of_le_of_ne (Real.arccos_nonneg c) ?_
          intro h0
          have hc_eq : c = 1 := by rw [← hcosphi, ← h0, Real.cos_zero]
          nlinarith [hc_eq, hd_neg, hcd]
        have hphi_lt : φ < Real.pi := by
          refine lt_of_le_of_ne (Real.arccos_le_pi c) ?_
          intro hpi
          have hc_eq : c = -1 := by rw [← hcosphi, hpi, Real.cos_pi]
          nlinarith [hc_eq, hd_neg, hcd]
        refine ⟨by rw [cos_two_pi_sub_aux, hcosphi], by rw [sin_two_pi_sub_aux, hsinphi]; ring,
          by linarith, by linarith⟩
    refine ⟨hcoord.1, hcoord.2.1, ?_, hcoord.2.2⟩
    have hce : ⟪X i, e⟫ = s * Real.cos (θ i) := by
      rw [hcoord.1]; dsimp only [c]; field_simp [hs_pos.ne']
    have hdw : ⟪X i, w⟫ = s * Real.sin (θ i) := by
      rw [hcoord.2.1]; dsimp only [d]; field_simp [hs_pos.ne']
    rw [hxi_exp, hce, hdw]
    module
  refine ⟨θ, fun i hi => (hdecomp i hi).2.2.2, ?_, ?_⟩
  · intro i j hi hj
    rcases hdecomp i hi with ⟨_, _, hxi_vec, _⟩
    rcases hdecomp j hj with ⟨_, _, hxj_vec, _⟩
    refine ⟨?_, ?_, ?_⟩
    · intro hθ
      apply hSt.config.1
      rw [hxi_vec, hxj_vec, hθ]
    · rw [hxi_vec, hxj_vec]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hxx, hxe, hxw, hex, hwx, hee, hew, hwe, hww, Real.cos_sub]
      ring_nf
      rw [hs_sq]
      ring
    · rw [hxi_vec, hxj_vec]
      simp only [turnDet_add_left, turnDet_add_right, turnDet_smul_left, turnDet_smul_right,
        hdet_xl, hdet_xr, hdet_ee, hdet, hdet_wx, hdet_ww, Real.sin_sub]
      ring_nf
      rw [hs_sq]
      ring
  · intro r
    let u : E := Real.cos r • e + Real.sin r • w
    have hxu : ⟪X v, u⟫ = 0 := by
      dsimp only [u]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hxe, hxw, mul_zero,
        mul_zero, add_zero]
    have hu_sq : ‖u‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp only [u]
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        hee, hew, hwe, hww]
      linarith [Real.cos_sq_add_sin_sq r]
    have hu_ne : u ≠ 0 := by
      intro h0
      rw [h0, norm_zero, zero_pow two_ne_zero] at hu_sq
      norm_num at hu_sq
    have hv' : ∃ j, j ≠ v ∧ ⟪X v, X j⟫ = t := by
      rcases hv with ⟨a, ha⟩
      exact ⟨a, ha.1.symm, ha.2⟩
    obtain ⟨i, hne, hvi, hpos⟩ := hSt.blocked v hv' u hxu hu_ne
    have hi : contact X t v i := ⟨hne.symm, hvi⟩
    refine ⟨i, hi, ?_⟩
    rcases hdecomp i hi with ⟨_, _, hxi_vec, _⟩
    have hux : ⟪u, X i⟫ = s * Real.cos (θ i - r) := by
      rw [hxi_vec, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        show ⟪u, X v⟫ = 0 by rw [real_inner_comm]; exact hxu]
      dsimp only [u]
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        hee, hew, hwe, hww, Real.cos_sub]
      ring
    rw [hux] at hpos
    exact pos_of_mul_pos_right hpos hs_pos.le

end Sphere.Proofs
