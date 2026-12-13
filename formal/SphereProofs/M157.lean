import SphereTasks.Part1TamAngles
import SphereTasks.Part1TamBase
import SphereTasks.Part1TamLocal

noncomputable section
namespace Sphere.Proofs
open Sphere.Tasks Sphere.Tasks.Coding
open scoped RealInnerProductSpace BigOperators

namespace M157Work

private lemma contact_symm {n : ℕ} {X : Points n} {t : ℝ} {a b : Fin n}
    (h : contact X t a b) : contact X t b a :=
  ⟨h.1.symm, by rw [real_inner_comm]; exact h.2⟩

private lemma square_rot1 {n : ℕ} {X : Points n} {t : ℝ} {a b c d : Fin n}
    (h : SquareContact X t a b c d) : SquareContact X t b c d a :=
  ⟨h.2.1, h.1.symm, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.1,
    h.2.2.2.2.2.2.2, fun hca => h.2.2.2.2.2.2.1 (contact_symm hca)⟩

private lemma angleAt_comm {n : ℕ} (X : Points n) (t : ℝ) (a b : Fin n) :
    angleAt X t a b = angleAt X t b a := by
  simp only [angleAt, real_inner_comm]

private lemma inner_lt_one_of_ne {n : ℕ} {X : Points n} (hCfg : Configuration X)
    {i j : Fin n} (hij : i ≠ j) : ⟪X i, X j⟫ < 1 := by
  have hne : X i - X j ≠ 0 := sub_ne_zero.mpr (hCfg.1.ne hij)
  have hpos : 0 < ‖X i - X j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_self_eq_norm_sq, hCfg.2 i, real_inner_self_eq_norm_sq, hCfg.2 j,
    real_inner_comm (X i) (X j)] at hpos
  linarith

private lemma cos_angleAt_eq {n : ℕ} {X : Points n} {t : ℝ} {v a b : Fin n}
    (hCfg : Configuration X) (hva : contact X t v a) (hvb : contact X t v b)
    (ht0 : 0 < t) (ht1 : t < 1) :
    Real.cos (angleAt X t a b) = (⟪X a, X b⟫ - t ^ 2) / (1 - t ^ 2) := by
  let u : E := X a - t • X v
  let w : E := X b - t • X v
  have hvv : ⟪X v, X v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hCfg.2 v, one_pow]
  have haa : ⟪X a, X a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hCfg.2 a, one_pow]
  have hbb : ⟪X b, X b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hCfg.2 b, one_pow]
  have hav : ⟪X a, X v⟫ = t := (real_inner_comm (X v) (X a)).trans hva.2
  have hbv : ⟪X b, X v⟫ = t := (real_inner_comm (X v) (X b)).trans hvb.2
  have hu2 : ‖u‖ ^ 2 = 1 - t ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [u]
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      haa, hva.2, hav, hvv]
    ring
  have hw2 : ‖w‖ ^ 2 = 1 - t ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [w]
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      hbb, hvb.2, hbv, hvv]
    ring
  have huw : ⟪u, w⟫ = ⟪X a, X b⟫ - t ^ 2 := by
    dsimp only [u, w]
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      hav, hvb.2, hvv]
    ring
  have hs2 : 0 < 1 - t ^ 2 := by nlinarith
  have hnorm_prod : ‖u‖ * ‖w‖ = 1 - t ^ 2 := by
    have hnu : 0 ≤ ‖u‖ := norm_nonneg u
    have hnw : 0 ≤ ‖w‖ := norm_nonneg w
    have h1 : ‖u‖ = Real.sqrt (1 - t ^ 2) := by rw [← Real.sqrt_sq hnu, hu2]
    have h2 : ‖w‖ = Real.sqrt (1 - t ^ 2) := by rw [← Real.sqrt_sq hnw, hw2]
    rw [h1, h2, ← sq, Real.sq_sqrt hs2.le]
  have habs : |⟪X a, X b⟫ - t ^ 2| ≤ 1 - t ^ 2 := by
    rw [← huw, ← hnorm_prod]
    exact abs_real_inner_le_norm u w
  have hbound : -1 ≤ (⟪X a, X b⟫ - t ^ 2) / (1 - t ^ 2) ∧
      (⟪X a, X b⟫ - t ^ 2) / (1 - t ^ 2) ≤ 1 := by
    rw [abs_le] at habs
    exact ⟨(le_div_iff₀ hs2).mpr (by linarith [habs.1]),
      (div_le_iff₀ hs2).mpr (by linarith [habs.2])⟩
  dsimp only [angleAt]
  exact Real.cos_arccos hbound.1 hbound.2

private lemma diag_strict_bounds {n : ℕ} {X : Points n} {t : ℝ}
    (hSt : Stable X t) (hM154 : M154) (hM155 : M155)
    {a b c d : Fin n} (hSq : SquareContact X t a b c d) :
    alpha t < angleAt X t a c ∧ angleAt X t a c < Real.pi := by
  have hba : contact X t b a := contact_symm hSq.2.2.1
  have hbc : contact X t b c := hSq.2.2.2.1
  have hnext := hM155 X t hSt a b c hSq.1 hba hbc (Or.inr ⟨d, hSq⟩)
  obtain ⟨m, _hm, u, _hm34, hu_inj, hu_mem, hu_next, _, hbounds⟩ :=
    hM154 X t hSt b ⟨a, hba⟩
  rcases hnext with hf | hb
  · obtain ⟨k, hk1, hk2⟩ := (hu_next a c).mp hf
    have hbk := hbounds k
    rw [hk1, hk2] at hbk
    exact ⟨lt_of_le_of_ne hbk.1 (fun h => hSq.2.2.2.2.2.2.1 (hbk.2.2.mp h.symm)), hbk.2.1⟩
  · obtain ⟨k, hk1, hk2⟩ := (hu_next c a).mp hb
    have hbk := hbounds k
    rw [hk1, hk2, angleAt_comm] at hbk
    exact ⟨lt_of_le_of_ne hbk.1
      (fun h => hSq.2.2.2.2.2.2.1 (contact_symm (hbk.2.2.mp h.symm))), hbk.2.1⟩

private lemma halfCot_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) : 0 < halfCot x := by
  have hx0 : 0 < x / 2 := by linarith [hx.1]
  have hxp : x / 2 < Real.pi / 2 := by linarith [hx.2]
  have hc : 0 < Real.cos (x / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx0, Real.pi_pos], hxp⟩
  have hs : 0 < Real.sin (x / 2) :=
    Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [hxp, Real.pi_pos])
  exact div_pos hc hs

private lemma halfCot_sq {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) :
    halfCot x ^ 2 = (1 + Real.cos x) / (1 - Real.cos x) := by
  have hx0 : 0 < x / 2 := by linarith [hx.1]
  have hxp : x / 2 < Real.pi / 2 := by linarith [hx.2]
  have hs : 0 < Real.sin (x / 2) :=
    Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [hxp, Real.pi_pos])
  have hcos : Real.cos x = 2 * Real.cos (x / 2) ^ 2 - 1 := by
    have hx2 : x = 2 * (x / 2) := by ring
    calc Real.cos x = Real.cos (2 * (x / 2)) := by rw [← hx2]
      _ = 2 * Real.cos (x / 2) ^ 2 - 1 := Real.cos_two_mul (x / 2)
  have hcs : Real.cos (x / 2) ^ 2 + Real.sin (x / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (x / 2)
  have hden : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by linarith
  have hnum : 1 + Real.cos x = 2 * Real.cos (x / 2) ^ 2 := by linarith
  dsimp only [halfCot]
  rw [div_pow, hnum, hden]
  field_simp [hs.ne']

end M157Work
open M157Work

theorem verifiedM157 (hM153 : M153) (hM155 : M155) (hM154 : M154) (hM170 : M170) : M157 := by
  intro n X t hSt a b c d hSq
  have ht0 : 0 < t := hSt.pos
  have htq : t ≤ codeQ := hSt.upper
  have hF : AngleFacts t := hM170 t ht0 htq
  have ht1 : t < 1 := lt_trans hF.small (by norm_num)
  have hs2 : 0 < 1 - t ^ 2 := by nlinarith
  have halpha_pos : 0 < alpha t := lt_trans (by positivity) hF.range.1
  have hax := diag_strict_bounds hSt hM154 hM155 hSq
  have hSq1 := square_rot1 hSq
  have hby := diag_strict_bounds hSt hM154 hM155 hSq1
  let x := angleAt X t a c
  let y := angleAt X t b d
  have hx_Ioo : x ∈ Set.Ioo 0 Real.pi := ⟨lt_trans halpha_pos hax.1, hax.2⟩
  have hy_Ioo : y ∈ Set.Ioo 0 Real.pi := ⟨lt_trans halpha_pos hby.1, hby.2⟩
  have hcos_x : Real.cos x = (⟪X a, X c⟫ - t ^ 2) / (1 - t ^ 2) :=
    cos_angleAt_eq hSt.config (contact_symm hSq.2.2.1) hSq.2.2.2.1 ht0 ht1
  have hcos_y : Real.cos y = (⟪X b, X d⟫ - t ^ 2) / (1 - t ^ 2) :=
    cos_angleAt_eq hSt.config (contact_symm hSq1.2.2.1) hSq1.2.2.2.1 ht0 ht1
  have hm := (hM153 X t hSt.config ht0 ht1 a c hSq.1).2 b d hSq.2.1
    hSq.2.2.1 (contact_symm hSq.2.2.2.1) (contact_symm hSq.2.2.2.2.2.1) hSq.2.2.2.2.1
  have hac_lt : ⟪X a, X c⟫ < 1 := inner_lt_one_of_ne hSt.config hSq.1
  have hbd_lt : ⟪X b, X d⟫ < 1 := inner_lt_one_of_ne hSt.config hSq.2.1
  have hx_sq : halfCot x ^ 2 = (1 + ⟪X a, X c⟫ - 2 * t ^ 2) / (1 - ⟪X a, X c⟫) := by
    rw [halfCot_sq hx_Ioo, hcos_x]
    have hn : 1 + (⟪X a, X c⟫ - t ^ 2) / (1 - t ^ 2) = (1 + ⟪X a, X c⟫ - 2 * t ^ 2) / (1 - t ^ 2) := by
      field_simp [hs2.ne']; ring
    have hd : 1 - (⟪X a, X c⟫ - t ^ 2) / (1 - t ^ 2) = (1 - ⟪X a, X c⟫) / (1 - t ^ 2) := by
      field_simp [hs2.ne']; ring
    rw [hn, hd, div_div_div_cancel_right₀ hs2.ne']
  have hy_sq : halfCot y ^ 2 = (1 + ⟪X b, X d⟫ - 2 * t ^ 2) / (1 - ⟪X b, X d⟫) := by
    rw [halfCot_sq hy_Ioo, hcos_y]
    have hn : 1 + (⟪X b, X d⟫ - t ^ 2) / (1 - t ^ 2) = (1 + ⟪X b, X d⟫ - 2 * t ^ 2) / (1 - t ^ 2) := by
      field_simp [hs2.ne']; ring
    have hd : 1 - (⟪X b, X d⟫ - t ^ 2) / (1 - t ^ 2) = (1 - ⟪X b, X d⟫) / (1 - t ^ 2) := by
      field_simp [hs2.ne']; ring
    rw [hn, hd, div_div_div_cancel_right₀ hs2.ne']
  have hnum_x : 2 * (1 + ⟪X a, X c⟫ - 2 * t ^ 2) = (1 + ⟪X a, X c⟫) * (1 - ⟪X b, X d⟫) := by
    linarith [hm.2]
  have hnum_y : 2 * (1 + ⟪X b, X d⟫ - 2 * t ^ 2) = (1 + ⟪X b, X d⟫) * (1 - ⟪X a, X c⟫) := by
    linarith [hm.2]
  have hprod_sq : (halfCot x * halfCot y) ^ 2 = t ^ 2 := by
    rw [mul_pow, hx_sq, hy_sq]
    have h1ac_ne : 1 - ⟪X a, X c⟫ ≠ 0 := sub_ne_zero.mpr hac_lt.ne'
    have h1bd_ne : 1 - ⟪X b, X d⟫ ≠ 0 := sub_ne_zero.mpr hbd_lt.ne'
    calc
      ((1 + ⟪X a, X c⟫ - 2 * t ^ 2) / (1 - ⟪X a, X c⟫)) *
          ((1 + ⟪X b, X d⟫ - 2 * t ^ 2) / (1 - ⟪X b, X d⟫))
          = (2 * (1 + ⟪X a, X c⟫ - 2 * t ^ 2)) * (2 * (1 + ⟪X b, X d⟫ - 2 * t ^ 2)) /
              (4 * (1 - ⟪X a, X c⟫) * (1 - ⟪X b, X d⟫)) := by
            field_simp [h1ac_ne, h1bd_ne]; ring
      _ = ((1 + ⟪X a, X c⟫) * (1 - ⟪X b, X d⟫)) * ((1 + ⟪X b, X d⟫) * (1 - ⟪X a, X c⟫)) /
              (4 * (1 - ⟪X a, X c⟫) * (1 - ⟪X b, X d⟫)) := by rw [hnum_x, hnum_y]
      _ = ((1 + ⟪X a, X c⟫) * (1 + ⟪X b, X d⟫)) / 4 := by
            field_simp [h1ac_ne, h1bd_ne]
      _ = t ^ 2 := by rw [hm.2]; ring
  have hcot_eq : halfCot x * halfCot y = t := by
    have hpos_l : 0 < halfCot x * halfCot y := mul_pos (halfCot_pos hx_Ioo) (halfCot_pos hy_Ioo)
    nlinarith [hprod_sq, hpos_l, ht0]
  have hadj : adjacentAngle t x = y := (hF.half x y hx_Ioo hy_Ioo).mp hcot_eq
  have hx_lt_2a : x < 2 * alpha t := by
    by_contra hge
    rw [not_lt] at hge
    have h2a_Ioo : 2 * alpha t ∈ Set.Ioo 0 Real.pi :=
      ⟨by linarith [halpha_pos], by linarith [hF.range.2]⟩
    rcases eq_or_lt_of_le hge with hEq | hgt
    · have h1 : adjacentAngle t x = alpha t := by rw [← hEq, hF.right]
      linarith [hby.1, hadj, h1]
    · have hanti := hF.anti h2a_Ioo hx_Ioo hgt
      rw [hF.right, hadj] at hanti
      linarith [hby.1]
  exact ⟨hax.1, hx_lt_2a, hadj.symm⟩

end Sphere.Proofs
