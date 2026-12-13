import SphereTasks.Part1TamCases

namespace Sphere.Proofs
open Sphere.Tasks Sphere.Tasks.Coding
open scoped RealInnerProductSpace BigOperators

namespace M179Work

private lemma inner_eq_sum_fin3 (x y : E) : ⟪x, y⟫ = ∑ b : Fin 3, x b * y b := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma inner_fin3 (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [inner_eq_sum_fin3, Fin.sum_univ_three]

private lemma xyz0 (a b c : ℝ) : (xyz a b c) 0 = a := rfl
private lemma xyz1 (a b c : ℝ) : (xyz a b c) 1 = b := rfl
private lemma xyz2 (a b c : ℝ) : (xyz a b c) 2 = c := rfl

private lemma ext_fin3 {u v : E} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext ⟨d, hd⟩
  match d with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2

private def cross (a b : E) : E :=
  xyz (a 1 * b 2 - a 2 * b 1) (a 2 * b 0 - a 0 * b 2) (a 0 * b 1 - a 1 * b 0)

private lemma lagrange_vec (a b v : E) :
    (⟪a, a⟫ * ⟪b, b⟫ - ⟪a, b⟫ ^ 2) • v =
      (⟪b, b⟫ * ⟪a, v⟫ - ⟪a, b⟫ * ⟪b, v⟫) • a +
      (⟪a, a⟫ * ⟪b, v⟫ - ⟪a, b⟫ * ⟪a, v⟫) • b +
      ⟪cross a b, v⟫ • cross a b := by
  refine ext_fin3 ?_ ?_ ?_ <;>
    (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_fin3, cross, xyz0, xyz1, xyz2]; ring)

private lemma eq_zero_of_orth_equi (V : Points 3) (t : ℝ)
    (ht0 : 0 < t) (ht1 : t < 1)
    (hV : UnitPoints V) (heq : ∀ i j : Fin 3, i ≠ j → ⟪V i, V j⟫ = t)
    {x : E} (hx : ∀ i : Fin 3, ⟪V i, x⟫ = 0) : x = 0 := by
  have hv00 : ⟪V 0, V 0⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hV 0, one_pow]
  have hv11 : ⟪V 1, V 1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hV 1, one_pow]
  have hv22 : ⟪V 2, V 2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hV 2, one_pow]
  have h01 : ⟪V 0, V 1⟫ = t := heq 0 1 (by decide)
  have h02 : ⟪V 0, V 2⟫ = t := heq 0 2 (by decide)
  have h12 : ⟪V 1, V 2⟫ = t := heq 1 2 (by decide)
  have hdet : ⟪cross (V 0) (V 1), V 2⟫ ≠ 0 := by
    have hl2 := lagrange_vec (V 0) (V 1) (V 2)
    have hin := congrArg (fun z => ⟪V 2, z⟫) hl2
    rw [hv00, hv11, h01, h02, h12] at hin
    simp only [inner_smul_right, inner_add_right, hv22,
      real_inner_comm (V 0) (V 2), real_inner_comm (V 1) (V 2), h02, h12,
      real_inner_comm (cross (V 0) (V 1)) (V 2)] at hin
    have hsq : ⟪cross (V 0) (V 1), V 2⟫ ^ 2 = (1 - t) ^ 2 * (1 + 2 * t) := by linarith
    have hpos : 0 < (1 - t) ^ 2 * (1 + 2 * t) := by positivity
    intro h0
    rw [h0, zero_pow (by norm_num)] at hsq
    linarith
  have hlx := lagrange_vec (V 0) (V 1) x
  rw [hv00, hv11, h01, hx 0, hx 1] at hlx
  simp only [mul_zero, sub_self, zero_smul, zero_add] at hlx
  have hinx := congrArg (fun z => ⟪V 2, z⟫) hlx
  rw [inner_smul_right, inner_smul_right, hx 2, mul_zero,
    real_inner_comm (cross (V 0) (V 1)) (V 2)] at hinx
  have hcrossx : ⟪cross (V 0) (V 1), x⟫ = 0 :=
    (mul_eq_zero.mp hinx.symm).resolve_right hdet
  rw [hcrossx, zero_smul, one_mul] at hlx
  have h1t2 : 1 - t ^ 2 ≠ 0 := by nlinarith
  exact (smul_eq_zero.mp hlx).resolve_left h1t2

private lemma inner_sum_equi (V : Points 3) (t : ℝ)
    (hV : UnitPoints V) (heq : ∀ i j : Fin 3, i ≠ j → ⟪V i, V j⟫ = t)
    (j : Fin 3) : ⟪V j, ∑ k : Fin 3, V k⟫ = 1 + 2 * t := by
  rw [Fin.sum_univ_three, inner_add_right, inner_add_right]
  have hv0 : ⟪V 0, V 0⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hV 0, one_pow]
  have hv1 : ⟪V 1, V 1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hV 1, one_pow]
  have hv2 : ⟪V 2, V 2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hV 2, one_pow]
  have h10 : ⟪V 1, V 0⟫ = t := heq 1 0 (by decide)
  have h20 : ⟪V 2, V 0⟫ = t := heq 2 0 (by decide)
  have h21 : ⟪V 2, V 1⟫ = t := heq 2 1 (by decide)
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  rcases hj with rfl | rfl | rfl <;>
    simp only [hv0, hv1, hv2, heq 0 1 (by decide), heq 0 2 (by decide), heq 1 2 (by decide),
      h10, h20, h21] <;>
    ring

private lemma proj_identity_equi (V : Points 3) (t : ℝ)
    (ht0 : 0 < t) (ht1 : t < 1)
    (hV : UnitPoints V) (heq : ∀ i j : Fin 3, i ≠ j → ⟪V i, V j⟫ = t)
    (u : E) :
    let s := ∑ k : Fin 3, V k
    ∑ i : Fin 3, ⟪u, V i⟫ • V i = (1 - t) • u + (t * ⟪u, s⟫ / (1 + 2 * t)) • s := by
  intro s
  have hdiff : ∑ i : Fin 3, ⟪u, V i⟫ • V i - ((1 - t) • u + (t * ⟪u, s⟫ / (1 + 2 * t)) • s) = 0 := by
    apply eq_zero_of_orth_equi V t ht0 ht1 hV heq
    intro j
    rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_sum_equi V t hV heq j, Fin.sum_univ_three, inner_add_right, inner_add_right,
      inner_smul_right, inner_smul_right, inner_smul_right]
    have hne0 : 1 + 2 * t ≠ 0 := by linarith
    have hsj : ⟪u, s⟫ = ⟪u, V 0⟫ + ⟪u, V 1⟫ + ⟪u, V 2⟫ := by
      simp only [s, Fin.sum_univ_three, inner_add_right]
    have hv0 : ⟪V 0, V 0⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hV 0, one_pow]
    have hv1 : ⟪V 1, V 1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hV 1, one_pow]
    have hv2 : ⟪V 2, V 2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hV 2, one_pow]
    have h10 : ⟪V 1, V 0⟫ = t := heq 1 0 (by decide)
    have h20 : ⟪V 2, V 0⟫ = t := heq 2 0 (by decide)
    have h21 : ⟪V 2, V 1⟫ = t := heq 2 1 (by decide)
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    rw [hsj]
    rcases hj with rfl | rfl | rfl
    · rw [hv0, heq 0 1 (by decide), heq 0 2 (by decide), real_inner_comm u (V 0)]
      field_simp [hne0]; ring
    · rw [h10, hv1, heq 1 2 (by decide), real_inner_comm u (V 1)]
      field_simp [hne0]; ring
    · rw [h20, h21, hv2, real_inner_comm u (V 2)]
      field_simp [hne0]; ring
  exact sub_eq_zero.mp hdiff

end M179Work
open M179Work

theorem verifiedM179 : M179 := by
  intro A B t ht0 ht14 hA hB hAe hBe hAB hBa u hu huA huB
  have ht1 : t < 1 := by linarith
  have h12t : 0 < 1 + 2 * t := by linarith
  let a : E := ∑ k : Fin 3, A k
  let b : E := ∑ k : Fin 3, B k
  have ha_sq : ⟪a, a⟫ = 3 * (1 + 2 * t) := by
    have ha3 : a = A 0 + A 1 + A 2 := Fin.sum_univ_three A
    rw [show ⟪a, a⟫ = ⟪A 0 + A 1 + A 2, a⟫ from congrArg (fun z => ⟪z, a⟫) ha3,
      inner_add_left, inner_add_left,
      inner_sum_equi A t hA hAe 0, inner_sum_equi A t hA hAe 1, inner_sum_equi A t hA hAe 2]
    ring
  have hb_sq : ⟪b, b⟫ = 3 * (1 + 2 * t) := by
    have hb3 : b = B 0 + B 1 + B 2 := Fin.sum_univ_three B
    rw [show ⟪b, b⟫ = ⟪B 0 + B 1 + B 2, b⟫ from congrArg (fun z => ⟪z, b⟫) hb3,
      inner_add_left, inner_add_left,
      inner_sum_equi B t hB hBe 0, inner_sum_equi B t hB hBe 1, inner_sum_equi B t hB hBe 2]
    ring
  let s : ℝ := ⟪B 0, a⟫
  have hBa_const : ∀ i : Fin 3, ⟪B i, a⟫ = s := fun i => hBa i 0
  have hab_scale : a = (s / (1 + 2 * t)) • b := by
    have hzero : a - (s / (1 + 2 * t)) • b = 0 := by
      apply eq_zero_of_orth_equi B t ht0 ht1 hB hBe
      intro i
      rw [inner_sub_right, inner_smul_right, hBa_const i, inner_sum_equi B t hB hBe i]
      field_simp [h12t.ne']
      ring
    exact sub_eq_zero.mp hzero
  have hcoef_sq : (s / (1 + 2 * t)) ^ 2 = 1 := by
    have hnorm : ⟪a, a⟫ = (s / (1 + 2 * t)) ^ 2 * ⟪b, b⟫ := by
      conv_lhs => rw [hab_scale, inner_smul_left, inner_smul_right, conj_trivial]
      ring
    rw [ha_sq, hb_sq] at hnorm
    have hpos : 3 * (1 + 2 * t) ≠ 0 := by linarith
    exact mul_right_cancel₀ hpos (by linarith)
  have hab_opp : a + b = 0 := by
    rcases sq_eq_one_iff.mp hcoef_sq with hpos | hneg
    · exfalso
      have hab_eq : a = b := by rw [hab_scale, hpos, one_smul]
      have hsum_le : ⟪a, b⟫ ≤ 9 * t := by
        dsimp only [a, b]
        simp_rw [Fin.sum_univ_three, inner_add_left, inner_add_right]
        linarith [hAB 0 0, hAB 0 1, hAB 0 2, hAB 1 0, hAB 1 1, hAB 1 2, hAB 2 0, hAB 2 1, hAB 2 2]
      rw [hab_eq, hb_sq] at hsum_le
      linarith
    · rw [hab_scale, hneg, neg_one_smul]
      abel
  have hsum_sq_A : 1 - t ≤ ∑ i : Fin 3, ⟪u, A i⟫ ^ 2 := by
    have hid := congrArg (fun z => ⟪u, z⟫) (proj_identity_equi A t ht0 ht1 hA hAe u)
    have hhid : ∑ i : Fin 3, ⟪u, A i⟫ ^ 2 = (1 - t) + t * ⟪u, a⟫ ^ 2 / (1 + 2 * t) := by
      calc
        ∑ i : Fin 3, ⟪u, A i⟫ ^ 2
            = ⟪u, ∑ i : Fin 3, ⟪u, A i⟫ • A i⟫ := by
              simp only [Fin.sum_univ_three, inner_add_right, inner_smul_right]
              ring
        _ = ⟪u, (1 - t) • u + (t * ⟪u, a⟫ / (1 + 2 * t)) • a⟫ := hid
        _ = (1 - t) + t * ⟪u, a⟫ ^ 2 / (1 + 2 * t) := by
              rw [inner_add_right, inner_smul_right, inner_smul_right,
                real_inner_self_eq_norm_sq, hu, one_pow]
              ring
    have h1 : 0 ≤ t * ⟪u, a⟫ ^ 2 / (1 + 2 * t) := by positivity
    linarith [hhid, h1]
  have hsum_sq_B : 1 - t ≤ ∑ i : Fin 3, ⟪u, B i⟫ ^ 2 := by
    have hid := congrArg (fun z => ⟪u, z⟫) (proj_identity_equi B t ht0 ht1 hB hBe u)
    have hhid : ∑ i : Fin 3, ⟪u, B i⟫ ^ 2 = (1 - t) + t * ⟪u, b⟫ ^ 2 / (1 + 2 * t) := by
      calc
        ∑ i : Fin 3, ⟪u, B i⟫ ^ 2
            = ⟪u, ∑ i : Fin 3, ⟪u, B i⟫ • B i⟫ := by
              simp only [Fin.sum_univ_three, inner_add_right, inner_smul_right]
              ring
        _ = ⟪u, (1 - t) • u + (t * ⟪u, b⟫ / (1 + 2 * t)) • b⟫ := hid
        _ = (1 - t) + t * ⟪u, b⟫ ^ 2 / (1 + 2 * t) := by
              rw [inner_add_right, inner_smul_right, inner_smul_right,
                real_inner_self_eq_norm_sq, hu, one_pow]
              ring
    have h1 : 0 ≤ t * ⟪u, b⟫ ^ 2 / (1 + 2 * t) := by positivity
    linarith [hhid, h1]
  have hquad_A (i : Fin 3) : ⟪u, A i⟫ ^ 2 ≤ (t - 1) * ⟪u, A i⟫ + t := by
    have hlb : -1 ≤ ⟪u, A i⟫ := by
      have := abs_real_inner_le_norm u (A i)
      rw [hu, hA i, mul_one] at this
      exact (abs_le.mp this).1
    nlinarith [huA i]
  have hquad_B (i : Fin 3) : ⟪u, B i⟫ ^ 2 ≤ (t - 1) * ⟪u, B i⟫ + t := by
    have hlb : -1 ≤ ⟪u, B i⟫ := by
      have := abs_real_inner_le_norm u (B i)
      rw [hu, hB i, mul_one] at this
      exact (abs_le.mp this).1
    nlinarith [huB i]
  have hupA : ∑ i : Fin 3, ⟪u, A i⟫ ^ 2 ≤ (t - 1) * ⟪u, a⟫ + 3 * t := by
    simp_rw [Fin.sum_univ_three]
    have ha_in : ⟪u, a⟫ = ⟪u, A 0⟫ + ⟪u, A 1⟫ + ⟪u, A 2⟫ := by
      simp only [a, Fin.sum_univ_three, inner_add_right]
    have hlin :
        (t - 1) * ⟪u, a⟫ + 3 * t =
          ((t - 1) * ⟪u, A 0⟫ + t) + ((t - 1) * ⟪u, A 1⟫ + t) + ((t - 1) * ⟪u, A 2⟫ + t) := by
      rw [ha_in]; ring
    linarith [hquad_A 0, hquad_A 1, hquad_A 2, hlin]
  have hupB : ∑ i : Fin 3, ⟪u, B i⟫ ^ 2 ≤ (t - 1) * ⟪u, b⟫ + 3 * t := by
    simp_rw [Fin.sum_univ_three]
    have hb_in : ⟪u, b⟫ = ⟪u, B 0⟫ + ⟪u, B 1⟫ + ⟪u, B 2⟫ := by
      simp only [b, Fin.sum_univ_three, inner_add_right]
    have hlin :
        (t - 1) * ⟪u, b⟫ + 3 * t =
          ((t - 1) * ⟪u, B 0⟫ + t) + ((t - 1) * ⟪u, B 1⟫ + t) + ((t - 1) * ⟪u, B 2⟫ + t) := by
      rw [hb_in]; ring
    linarith [hquad_B 0, hquad_B 1, hquad_B 2, hlin]
  have hab_in : ⟪u, a⟫ + ⟪u, b⟫ = 0 := by
    rw [← inner_add_right, hab_opp, inner_zero_right]
  have hzero_lin : (t - 1) * ⟪u, a⟫ + (t - 1) * ⟪u, b⟫ = 0 := by
    rw [show ⟪u, b⟫ = -⟪u, a⟫ by linarith [hab_in]]
    ring
  linarith [hsum_sq_A, hsum_sq_B, hupA, hupB, hzero_lin, ht14]

end Sphere.Proofs
