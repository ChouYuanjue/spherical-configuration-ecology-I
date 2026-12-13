import SphereTasks.Part1TamAngles
import SphereTasks.Part1TamBase

noncomputable section
namespace Sphere.Proofs
open Sphere.Tasks Sphere.Tasks.Coding
open scoped RealInnerProductSpace BigOperators

namespace M173Work

private lemma inner_fin3 (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [RCLike.inner_apply, mul_comm]

private lemma xyz0 (a b c : ℝ) : (xyz a b c) 0 = a := rfl
private lemma xyz1 (a b c : ℝ) : (xyz a b c) 1 = b := rfl
private lemma xyz2 (a b c : ℝ) : (xyz a b c) 2 = c := rfl

private lemma turnDet_cyc1 (a b c : E) : turnDet a b c = turnDet b c a := by
  simp only [turnDet]; ring

private lemma turnDet_cyc2 (a b c : E) : turnDet a b c = turnDet c a b := by
  simp only [turnDet]; ring

private lemma turnDet_rot1 {a b c : E} (h : 0 < turnDet a b c) : 0 < turnDet b c a := by
  rwa [← turnDet_cyc1]

private lemma turnDet_rot2 {a b c : E} (h : 0 < turnDet a b c) : 0 < turnDet c a b := by
  rwa [← turnDet_cyc2]

private lemma fin5_cases (x : Fin 5) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  fin_cases x <;> simp

private lemma turnDet_mul_turnDet (a₁ a₂ a₃ b₁ b₂ b₃ : E) :
    turnDet a₁ a₂ a₃ * turnDet b₁ b₂ b₃ =
      ⟪a₁, b₁⟫ * (⟪a₂, b₂⟫ * ⟪a₃, b₃⟫ - ⟪a₂, b₃⟫ * ⟪a₃, b₂⟫) -
      ⟪a₁, b₂⟫ * (⟪a₂, b₁⟫ * ⟪a₃, b₃⟫ - ⟪a₂, b₃⟫ * ⟪a₃, b₁⟫) +
      ⟪a₁, b₃⟫ * (⟪a₂, b₁⟫ * ⟪a₃, b₂⟫ - ⟪a₂, b₂⟫ * ⟪a₃, b₁⟫) := by
  simp only [turnDet, inner_fin3]
  ring

private lemma turnDet_sq_three {P Q R : E} {t w : ℝ}
    (hP : ‖P‖ = 1) (hQ : ‖Q‖ = 1) (hR : ‖R‖ = 1)
    (hPQ : ⟪P, Q⟫ = t) (hQR : ⟪Q, R⟫ = t) (hPR : ⟪P, R⟫ = w) :
    turnDet P Q R ^ 2 = (1 - w) * (1 - 2 * t ^ 2 + w) := by
  have hPP : ⟪P, P⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hP]; norm_num
  have hQQ : ⟪Q, Q⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hQ]; norm_num
  have hRR : ⟪R, R⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hR]; norm_num
  have hQP : ⟪Q, P⟫ = t := by rw [real_inner_comm, hPQ]
  have hRQ : ⟪R, Q⟫ = t := by rw [real_inner_comm, hQR]
  have hRP : ⟪R, P⟫ = w := by rw [real_inner_comm, hPR]
  have hmul := turnDet_mul_turnDet P Q R P Q R
  rw [hPP, hQQ, hRR, hPQ, hQP, hQR, hRQ, hPR, hRP] at hmul
  calc
    turnDet P Q R ^ 2 = turnDet P Q R * turnDet P Q R := sq _
    _ = (1 - w) * (1 - 2 * t ^ 2 + w) := by linarith [hmul]

private lemma cross_norm_det_eq {t : ℝ} {B C : E} (hB : ‖B‖ = 1) (hC : ‖C‖ = 1) (hBC : ⟪B, C⟫ = t) :
    turnDet C B (xyz (B 1 * C 2 - B 2 * C 1) (B 2 * C 0 - B 0 * C 2) (B 0 * C 1 - B 1 * C 0)) =
      -(1 - t ^ 2) := by
  have hBB : ⟪B, B⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hB]; norm_num
  have hCC : ⟪C, C⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hC]; norm_num
  simp only [turnDet, xyz0, xyz1, xyz2]
  have hid :
      C 0 * (B 1 * (B 0 * C 1 - B 1 * C 0) - B 2 * (B 2 * C 0 - B 0 * C 2)) +
      C 1 * (B 2 * (B 1 * C 2 - B 2 * C 1) - B 0 * (B 0 * C 1 - B 1 * C 0)) +
      C 2 * (B 0 * (B 2 * C 0 - B 0 * C 2) - B 1 * (B 1 * C 2 - B 2 * C 1)) =
      -(⟪B, B⟫ * ⟪C, C⟫ - ⟪B, C⟫ ^ 2) := by
    simp only [inner_fin3]
    ring
  rw [hid, hBB, hCC, hBC]
  ring

private lemma poly_nonneg_aux {t u v d₁ d₂ : ℝ}
    (ht0 : 0 < t) (ht_half : t < 1 / 2) (hu_le : u ≤ t) (hv_le : v ≤ t)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hd₁_sq : d₁ ^ 2 = (1 - u) * (1 - 2 * t ^ 2 + u))
    (hd₂_sq : d₂ ^ 2 = (1 - v) * (1 - 2 * t ^ 2 + v)) :
    0 ≤ t * (1 - v) * d₁ + (t ^ 2 - u) * d₂ := by
  rcases le_or_gt u (t ^ 2) with hu_le_sq | hu_gt_sq
  · have h1 : 0 < t * (1 - v) * d₁ := mul_pos (mul_pos ht0 (by linarith)) hd₁
    have h2 : 0 ≤ (t ^ 2 - u) * d₂ := mul_nonneg (by linarith) hd₂.le
    linarith
  · have hdiff_sq :
        (t * (1 - v) * d₁) ^ 2 - ((u - t ^ 2) * d₂) ^ 2 =
        (1 - v) * (t ^ 2 * (1 - v) * (1 - u) * (1 - 2 * t ^ 2 + u) -
          (u - t ^ 2) ^ 2 * (1 - 2 * t ^ 2 + v)) := by
      calc
        (t * (1 - v) * d₁) ^ 2 - ((u - t ^ 2) * d₂) ^ 2
            = t ^ 2 * (1 - v) ^ 2 * (d₁ ^ 2) - (u - t ^ 2) ^ 2 * (d₂ ^ 2) := by ring
        _ = t ^ 2 * (1 - v) ^ 2 * ((1 - u) * (1 - 2 * t ^ 2 + u)) -
              (u - t ^ 2) ^ 2 * ((1 - v) * (1 - 2 * t ^ 2 + v)) := by rw [hd₁_sq, hd₂_sq]
        _ = (1 - v) * (t ^ 2 * (1 - v) * (1 - u) * (1 - 2 * t ^ 2 + u) -
              (u - t ^ 2) ^ 2 * (1 - 2 * t ^ 2 + v)) := by ring
    have hs2 : 0 < 1 - t ^ 2 := by nlinarith
    have hu0 : 0 < u := lt_trans (sq_pos_of_pos ht0) hu_gt_sq
    have hmid : 0 < 1 - 2 * t ^ 2 + u := by nlinarith
    have hlin_v :
        (t ^ 2 * (1 - v) * (1 - u) * (1 - 2 * t ^ 2 + u) -
          (u - t ^ 2) ^ 2 * (1 - 2 * t ^ 2 + v)) =
        (t - v) * (t ^ 2 * (1 - u) * (1 - 2 * t ^ 2 + u) + (u - t ^ 2) ^ 2) +
        (t - u) * (1 - t ^ 2) * ((1 + t) * u + t * (1 - t - 2 * t ^ 2)) := by
      ring
    have hterm_v : 0 ≤ (t - v) * (t ^ 2 * (1 - u) * (1 - 2 * t ^ 2 + u) + (u - t ^ 2) ^ 2) :=
      mul_nonneg (by linarith) (add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg t) (by linarith)) hmid.le) (sq_nonneg _))
    have hq : 0 < (1 + t) * u + t * (1 - t - 2 * t ^ 2) := by
      have hq1 : 0 < (1 + t) * u := mul_pos (by linarith) hu0
      have hq2 : 0 < t * (1 - t - 2 * t ^ 2) := mul_pos ht0 (by nlinarith)
      linarith
    have hterm_u : 0 ≤ (t - u) * (1 - t ^ 2) * ((1 + t) * u + t * (1 - t - 2 * t ^ 2)) :=
      mul_nonneg (mul_nonneg (by linarith) hs2.le) hq.le
    have hbr_nonneg : 0 ≤ t ^ 2 * (1 - v) * (1 - u) * (1 - 2 * t ^ 2 + u) -
        (u - t ^ 2) ^ 2 * (1 - 2 * t ^ 2 + v) := by
      rw [hlin_v]
      exact add_nonneg hterm_v hterm_u
    have hsq_ge : ((u - t ^ 2) * d₂) ^ 2 ≤ (t * (1 - v) * d₁) ^ 2 := by
      have hp : 0 ≤ (1 - v) * (t ^ 2 * (1 - v) * (1 - u) * (1 - 2 * t ^ 2 + u) -
          (u - t ^ 2) ^ 2 * (1 - 2 * t ^ 2 + v)) := mul_nonneg (by linarith) hbr_nonneg
      linarith [hdiff_sq, hp]
    have hp1 : 0 < t * (1 - v) * d₁ := mul_pos (mul_pos ht0 (by linarith)) hd₁
    have hp2 : 0 ≤ (u - t ^ 2) * d₂ := mul_nonneg (by linarith) hd₂.le
    have hcmp : (u - t ^ 2) * d₂ ≤ t * (1 - v) * d₁ := by nlinarith
    linarith

private lemma poly_eq_zero_aux {t u v d₁ d₂ : ℝ}
    (ht0 : 0 < t) (ht_half : t < 1 / 2) (hu_le : u ≤ t) (hv_le : v ≤ t)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hd₁_sq : d₁ ^ 2 = (1 - u) * (1 - 2 * t ^ 2 + u))
    (hd₂_sq : d₂ ^ 2 = (1 - v) * (1 - 2 * t ^ 2 + v))
    (hzero : t * (1 - v) * d₁ + (t ^ 2 - u) * d₂ = 0) :
    u = t ∧ v = t := by
  have hu_gt_sq : t ^ 2 < u := by
    by_contra hle
    rw [not_lt] at hle
    have h1 : 0 < t * (1 - v) * d₁ := mul_pos (mul_pos ht0 (by linarith)) hd₁
    have h2 : 0 ≤ (t ^ 2 - u) * d₂ := mul_nonneg (by linarith) hd₂.le
    linarith
  have hsq_eq : (t * (1 - v) * d₁) ^ 2 - ((u - t ^ 2) * d₂) ^ 2 = 0 := by
    have hprod : t * (1 - v) * d₁ = (u - t ^ 2) * d₂ := by linarith
    rw [hprod, sub_self]
  have hdiff_sq :
      (t * (1 - v) * d₁) ^ 2 - ((u - t ^ 2) * d₂) ^ 2 =
      (1 - v) * (t ^ 2 * (1 - v) * (1 - u) * (1 - 2 * t ^ 2 + u) -
        (u - t ^ 2) ^ 2 * (1 - 2 * t ^ 2 + v)) := by
    calc
      (t * (1 - v) * d₁) ^ 2 - ((u - t ^ 2) * d₂) ^ 2
          = t ^ 2 * (1 - v) ^ 2 * (d₁ ^ 2) - (u - t ^ 2) ^ 2 * (d₂ ^ 2) := by ring
      _ = t ^ 2 * (1 - v) ^ 2 * ((1 - u) * (1 - 2 * t ^ 2 + u)) -
            (u - t ^ 2) ^ 2 * ((1 - v) * (1 - 2 * t ^ 2 + v)) := by rw [hd₁_sq, hd₂_sq]
      _ = (1 - v) * (t ^ 2 * (1 - v) * (1 - u) * (1 - 2 * t ^ 2 + u) -
            (u - t ^ 2) ^ 2 * (1 - 2 * t ^ 2 + v)) := by ring
  have hbr0 : t ^ 2 * (1 - v) * (1 - u) * (1 - 2 * t ^ 2 + u) -
      (u - t ^ 2) ^ 2 * (1 - 2 * t ^ 2 + v) = 0 := by
    rw [hdiff_sq] at hsq_eq
    exact (mul_eq_zero.mp hsq_eq).resolve_left (by linarith)
  have hs2 : 0 < 1 - t ^ 2 := by nlinarith
  have hu0 : 0 < u := lt_trans (sq_pos_of_pos ht0) hu_gt_sq
  have hmid : 0 < 1 - 2 * t ^ 2 + u := by nlinarith
  have hlin_v :
      (t ^ 2 * (1 - v) * (1 - u) * (1 - 2 * t ^ 2 + u) -
        (u - t ^ 2) ^ 2 * (1 - 2 * t ^ 2 + v)) =
      (t - v) * (t ^ 2 * (1 - u) * (1 - 2 * t ^ 2 + u) + (u - t ^ 2) ^ 2) +
      (t - u) * (1 - t ^ 2) * ((1 + t) * u + t * (1 - t - 2 * t ^ 2)) := by
    ring
  have hcoef_v : 0 < t ^ 2 * (1 - u) * (1 - 2 * t ^ 2 + u) + (u - t ^ 2) ^ 2 := by
    have ha : 0 ≤ t ^ 2 * (1 - u) * (1 - 2 * t ^ 2 + u) :=
      mul_nonneg (mul_nonneg (sq_nonneg t) (by linarith)) hmid.le
    have hb : 0 < (u - t ^ 2) ^ 2 := sq_pos_of_pos (by linarith)
    linarith
  have hq : 0 < (1 + t) * u + t * (1 - t - 2 * t ^ 2) := by
    have hq1 : 0 < (1 + t) * u := mul_pos (by linarith) hu0
    have hq2 : 0 < t * (1 - t - 2 * t ^ 2) := mul_pos ht0 (by nlinarith)
    linarith
  have hterm_v : 0 ≤ (t - v) * (t ^ 2 * (1 - u) * (1 - 2 * t ^ 2 + u) + (u - t ^ 2) ^ 2) :=
    mul_nonneg (by linarith) hcoef_v.le
  have hterm_u : 0 ≤ (t - u) * (1 - t ^ 2) * ((1 + t) * u + t * (1 - t - 2 * t ^ 2)) :=
    mul_nonneg (mul_nonneg (by linarith) hs2.le) hq.le
  have hsum0 : (t - v) * (t ^ 2 * (1 - u) * (1 - 2 * t ^ 2 + u) + (u - t ^ 2) ^ 2) +
      (t - u) * (1 - t ^ 2) * ((1 + t) * u + t * (1 - t - 2 * t ^ 2)) = 0 := by
    linarith [hlin_v, hbr0]
  have hv0 : (t - v) * (t ^ 2 * (1 - u) * (1 - 2 * t ^ 2 + u) + (u - t ^ 2) ^ 2) = 0 := by linarith
  have hu_p0 : (t - u) * (1 - t ^ 2) * ((1 + t) * u + t * (1 - t - 2 * t ^ 2)) = 0 := by linarith
  have hv_eq : v = t := by
    have h := (mul_eq_zero.mp hv0).resolve_right hcoef_v.ne'
    linarith
  have hu_eq : u = t := by
    have h1 := (mul_eq_zero.mp hu_p0).resolve_right hq.ne'
    have h2 := (mul_eq_zero.mp h1).resolve_right hs2.ne'
    linarith
  exact ⟨hu_eq, hv_eq⟩

private lemma turnDet_013_pos
    (hM153 : M153)
    {Y : Points 5} {t : ℝ} (hY : Configuration Y)
    (hMax : ∀ a b : Fin 5, a ≠ b → ⟪Y a, Y b⟫ ≤ t)
    (ht0 : 0 < t) (ht_half : t < 1 / 2)
    (hadj : ∀ i : Fin 5, ⟪Y i, Y (i + 1)⟫ = t)
    (hpos : ∀ i : Fin 5, 0 < turnDet (Y i) (Y (i + 1)) (Y (i + 2))) :
    0 < turnDet (Y 0) (Y 1) (Y 3) := by
  let A := Y 0
  let B := Y 1
  let C := Y 2
  let D := Y 3
  let F := Y 4
  have hA : ‖A‖ = 1 := hY.2 0
  have hB : ‖B‖ = 1 := hY.2 1
  have hC : ‖C‖ = 1 := hY.2 2
  have hD : ‖D‖ = 1 := hY.2 3
  have hAB : ⟪A, B⟫ = t := hadj 0
  have hBC : ⟪B, C⟫ = t := hadj 1
  have hCD : ⟪C, D⟫ = t := hadj 2
  have hDF : ⟪D, F⟫ = t := hadj 3
  have hFA : ⟪F, A⟫ = t := by simpa using hadj 4
  set u := ⟪A, C⟫
  set v := ⟪B, D⟫
  have hu_le : u ≤ t := hMax 0 2 (by decide)
  have hv_le : v ≤ t := hMax 1 3 (by decide)
  have ht1 : t < 1 := by linarith
  have hs2 : 0 < 1 - t ^ 2 := by nlinarith
  have hd₁ : 0 < turnDet A B C := hpos 0
  have hd₂ : 0 < turnDet B C D := hpos 1
  let cr := xyz (B 1 * C 2 - B 2 * C 1) (B 2 * C 0 - B 0 * C 2) (B 0 * C 1 - B 1 * C 0)
  have hcr_B : ⟪B, cr⟫ = 0 := by
    simp only [inner_fin3, cr, xyz0, xyz1, xyz2]
    ring
  have hcr_C : ⟪C, cr⟫ = 0 := by
    simp only [inner_fin3, cr, xyz0, xyz1, xyz2]
    ring
  have hcr_A : ⟪A, cr⟫ = turnDet A B C := by
    simp only [inner_fin3, turnDet, cr, xyz0, xyz1, xyz2]
  have hcr_D : ⟪D, cr⟫ = turnDet B C D := by
    simp only [inner_fin3, turnDet, cr, xyz0, xyz1, xyz2]
    ring
  have hBB : ⟪B, B⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hB]; norm_num
  have hDC : ⟪D, C⟫ = t := by rw [real_inner_comm, hCD]
  have hDB : ⟪D, B⟫ = v := by rw [real_inner_comm]
  have hmul_eq := turnDet_mul_turnDet A B D C (B - t • C) cr
  have hdetR : turnDet C (B - t • C) cr = -(1 - t ^ 2) := by
    have hsmul : turnDet C (B - t • C) cr = turnDet C B cr - t * turnDet C C cr := by
      simp only [turnDet, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hCCcr : turnDet C C cr = 0 := by simp only [turnDet]; ring
    rw [hsmul, hCCcr, mul_zero, sub_zero]
    exact cross_norm_det_eq hB hC hBC
  have hA_sub : ⟪A, B - t • C⟫ = t - t * u := by
    rw [inner_sub_right, inner_smul_right, hAB]
  have hB_sub : ⟪B, B - t • C⟫ = 1 - t ^ 2 := by
    rw [inner_sub_right, inner_smul_right, hBB, hBC]
    ring
  have hD_sub : ⟪D, B - t • C⟫ = v - t ^ 2 := by
    rw [inner_sub_right, inner_smul_right, hDB, hDC]
    ring
  have hformula : (1 - t ^ 2) * turnDet A B D =
      t * (1 - v) * turnDet A B C + (t ^ 2 - u) * turnDet B C D := by
    rw [hdetR, hA_sub, hB_sub, hD_sub, hcr_A, hcr_D, hBC, hDC,
      show ⟪A, C⟫ = u from rfl, hcr_B] at hmul_eq
    linarith [hmul_eq]
  have hd₁_sq : turnDet A B C ^ 2 = (1 - u) * (1 - 2 * t ^ 2 + u) :=
    turnDet_sq_three hA hB hC hAB hBC rfl
  have hd₂_sq : turnDet B C D ^ 2 = (1 - v) * (1 - 2 * t ^ 2 + v) :=
    turnDet_sq_three hB hC hD hBC hCD rfl
  have hnonneg_expr := poly_nonneg_aux ht0 ht_half hu_le hv_le hd₁ hd₂ hd₁_sq hd₂_sq
  have hdet_nonneg : 0 ≤ turnDet A B D := by nlinarith [hformula, hnonneg_expr, hs2]
  rcases lt_or_eq_of_le hdet_nonneg with hgt | heq
  · exact hgt
  · exfalso
    have heq_zero : t * (1 - v) * turnDet A B C + (t ^ 2 - u) * turnDet B C D = 0 := by
      rw [← heq, mul_zero] at hformula
      exact hformula.symm
    obtain ⟨hu_eq, hv_eq⟩ := poly_eq_zero_aux ht0 ht_half hu_le hv_le hd₁ hd₂ hd₁_sq hd₂_sq heq_zero
    have hncard := (hM153 Y t hY ht0 ht1 0 3 (by decide)).1
    let S : Finset (Fin 5) := {1, 2, 4}
    have hS_sub : (S : Set (Fin 5)) ⊆ {j : Fin 5 | contact Y t 0 j ∧ contact Y t 3 j} := by
      intro j hj
      simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · exact ⟨⟨by decide, hAB⟩, ⟨by decide, by rw [real_inner_comm]; exact hv_eq⟩⟩
      · exact ⟨⟨by decide, hu_eq⟩, ⟨by decide, by rw [real_inner_comm]; exact hCD⟩⟩
      · exact ⟨⟨by decide, by rw [real_inner_comm]; exact hFA⟩, ⟨by decide, hDF⟩⟩
    have h3 : 3 ≤ {j : Fin 5 | contact Y t 0 j ∧ contact Y t 3 j}.ncard := by
      calc
        3 = S.card := by decide
        _ = (S : Set (Fin 5)).ncard := (Set.ncard_coe_finset S).symm
        _ ≤ {j : Fin 5 | contact Y t 0 j ∧ contact Y t 3 j}.ncard :=
          Set.ncard_le_ncard hS_sub (Set.toFinite _)
    omega

private lemma turnDet_shift_013 {X : Points 5} {t : ℝ}
    (hM153 : M153) (hX : Configuration X) (hMax : MaxLe X t)
    (ht0 : 0 < t) (ht_half : t < 1 / 2)
    (hadj : ∀ i : Fin 5, ⟪X i, X (i + 1)⟫ = t)
    (hpos : ∀ i : Fin 5, 0 < turnDet (X i) (X (i + 1)) (X (i + 2)))
    (r : Fin 5) :
    0 < turnDet (X r) (X (r + 1)) (X (r + 3)) := by
  let Y : Points 5 := fun m => X (r + m)
  have hrinj : Function.Injective (fun m : Fin 5 => r + m) := fun a b h => by
    have := congrArg (fun x => x - r) h
    simpa [add_comm] using this
  have hY : Configuration Y := ⟨hX.1.comp hrinj, fun m => hX.2 (r + m)⟩
  have hMaxY : ∀ a b : Fin 5, a ≠ b → ⟪Y a, Y b⟫ ≤ t := by
    intro a b hab
    have hne : r + a ≠ r + b := hrinj.ne hab
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hMax (r + a) (r + b) hlt
    · rw [real_inner_comm]
      exact hMax (r + b) (r + a) hlt
  have hadjY : ∀ m : Fin 5, ⟪Y m, Y (m + 1)⟫ = t := fun m => by
    dsimp only [Y]
    rw [← add_assoc]
    exact hadj (r + m)
  have hposY : ∀ m : Fin 5, 0 < turnDet (Y m) (Y (m + 1)) (Y (m + 2)) := fun m => by
    dsimp only [Y]
    have h1 : r + (m + 1) = (r + m) + 1 := (add_assoc r m 1).symm
    have h2 : r + (m + 2) = (r + m) + 2 := (add_assoc r m 2).symm
    rw [h1, h2]
    exact hpos (r + m)
  have h013 := turnDet_013_pos hM153 hY hMaxY ht0 ht_half hadjY hposY
  simpa [Y, add_zero] using h013

end M173Work
open M173Work

theorem verifiedM173 (hM170 : M170) (hM153 : M153) : M173 := by
  intro X t hX hMax ht0 htq hadj hpos
  have hF : AngleFacts t := hM170 t ht0 htq
  have ht_half : t < 1 / 2 := lt_trans hF.small (by norm_num)
  have hstep1 : ∀ r : Fin 5, 0 < turnDet (X r) (X (r + 1)) (X (r + 2)) := hpos
  have hstep2 : ∀ r : Fin 5, 0 < turnDet (X r) (X (r + 1)) (X (r + 3)) := fun r =>
    turnDet_shift_013 hM153 hX hMax ht0 ht_half hadj hpos r
  intro i j k hij hjk
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;>
    (try exact absurd hij (by decide)) <;> (try exact absurd hjk (by decide))
  · simpa using hstep1 0
  · simpa using hstep2 0
  · simpa using turnDet_rot1 (hstep1 4)
  · simpa using turnDet_rot2 (hstep2 2)
  · simpa using turnDet_rot1 (hstep2 4)
  · simpa using turnDet_rot2 (hstep1 3)
  · simpa using hstep1 1
  · simpa using hstep2 1
  · simpa using turnDet_rot2 (hstep2 3)
  · simpa using hstep1 2

end Sphere.Proofs
