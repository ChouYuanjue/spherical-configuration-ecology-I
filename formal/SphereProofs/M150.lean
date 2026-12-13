import SphereTasks.Part1TamBase

namespace Sphere.Proofs
open Sphere.Tasks Sphere.Tasks.Coding
open scoped RealInnerProductSpace BigOperators

namespace M150Work

private lemma inner_eq_sum_fin3 (x y : E) : ⟪x, y⟫ = ∑ b : Fin 3, x b * y b := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma sum_inner_nonneg {n : ℕ} (X : Points n) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, ⟪X i, X j⟫ := by
  have h :
      ∑ i : Fin n, ∑ j : Fin n, ⟪X i, X j⟫ = ∑ a : Fin 3, (∑ i : Fin n, X i a) ^ 2 := by
    simp_rw [inner_eq_sum_fin3]
    trans ∑ i : Fin n, ∑ a : Fin 3, ∑ j : Fin n, X i a * X j a
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  rw [h]
  exact Finset.sum_nonneg fun a _ => sq_nonneg _

private lemma sum_inner_sq_lb {n : ℕ} (X : Points n) (hX : UnitPoints X) :
    (n : ℝ) ^ 2 / 3 ≤ ∑ i : Fin n, ∑ j : Fin n, ⟪X i, X j⟫ ^ 2 := by
  have hexp (i j : Fin n) :
      ⟪X i, X j⟫ ^ 2 = ∑ a : Fin 3, ∑ b : Fin 3, (X i a * X i b) * (X j a * X j b) := by
    simp only [inner_eq_sum_fin3, Fin.sum_univ_three]
    ring
  have hsum2 :
      ∑ i : Fin n, ∑ j : Fin n, ⟪X i, X j⟫ ^ 2 =
        ∑ a : Fin 3, ∑ b : Fin 3, (∑ i : Fin n, X i a * X i b) ^ 2 := by
    simp_rw [hexp]
    trans ∑ i : Fin n, ∑ a : Fin 3, ∑ j : Fin n, ∑ b : Fin 3, (X i a * X i b) * (X j a * X j b)
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    trans ∑ i : Fin n, ∑ b : Fin 3, ∑ j : Fin n, (X i a * X i b) * (X j a * X j b)
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  rw [hsum2]
  have hdiag_le :
      ∑ a : Fin 3, (∑ i : Fin n, X i a * X i a) ^ 2 ≤
        ∑ a : Fin 3, ∑ b : Fin 3, (∑ i : Fin n, X i a * X i b) ^ 2 := by
    refine Finset.sum_le_sum fun a _ => ?_
    exact Finset.single_le_sum (fun b _ => sq_nonneg (∑ i : Fin n, X i a * X i b)) (Finset.mem_univ a)
  let s : Fin 3 → ℝ := fun a => ∑ i : Fin n, X i a * X i a
  have htrace : s 0 + s 1 + s 2 = (n : ℝ) := by
    have hsum3 : s 0 + s 1 + s 2 = ∑ a : Fin 3, s a := (Fin.sum_univ_three s).symm
    rw [hsum3]
    simp only [s]
    rw [Finset.sum_comm]
    have h1 (i : Fin n) : ∑ a : Fin 3, X i a * X i a = 1 := by
      rw [← inner_eq_sum_fin3, real_inner_self_eq_norm_sq, hX i, one_pow]
    calc
      ∑ i : Fin n, ∑ a : Fin 3, X i a * X i a = ∑ _i : Fin n, (1 : ℝ) :=
        Finset.sum_congr rfl fun i _ => h1 i
      _ = (n : ℝ) := by simp
  have hcs3 : (n : ℝ) ^ 2 / 3 ≤ ∑ a : Fin 3, s a ^ 2 := by
    rw [Fin.sum_univ_three]
    nlinarith [sq_nonneg (s 0 - s 1), sq_nonneg (s 1 - s 2), sq_nonneg (s 2 - s 0), htrace]
  exact hcs3.trans hdiag_le

private lemma sum_inner_cube_nonneg {n : ℕ} (X : Points n) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, ⟪X i, X j⟫ ^ 3 := by
  have hexp (i j : Fin n) :
      ⟪X i, X j⟫ ^ 3 =
        ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (X i a * X i b * X i c) * (X j a * X j b * X j c) := by
    simp only [inner_eq_sum_fin3, Fin.sum_univ_three]
    ring
  have hsum3 :
      ∑ i : Fin n, ∑ j : Fin n, ⟪X i, X j⟫ ^ 3 =
        ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (∑ i : Fin n, X i a * X i b * X i c) ^ 2 := by
    simp_rw [hexp]
    trans ∑ i : Fin n, ∑ a : Fin 3, ∑ j : Fin n, ∑ b : Fin 3, ∑ c : Fin 3,
        (X i a * X i b * X i c) * (X j a * X j b * X j c)
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    trans ∑ i : Fin n, ∑ b : Fin 3, ∑ j : Fin n, ∑ c : Fin 3,
        (X i a * X i b * X i c) * (X j a * X j b * X j c)
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    trans ∑ i : Fin n, ∑ c : Fin 3, ∑ j : Fin n,
        (X i a * X i b * X i c) * (X j a * X j b * X j c)
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  rw [hsum3]
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => sq_nonneg _

end M150Work
open M150Work

theorem verifiedM150 : M150 := by
  intro n hn X t hX hMax
  have hge_neg1 (i j : Fin n) : -1 ≤ ⟪X i, X j⟫ := by
    have hnn : 0 ≤ ⟪X i + X j, X i + X j⟫ := by
      rw [real_inner_self_eq_norm_sq]; exact sq_nonneg _
    have hii : ⟪X i, X i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hX.2 i, one_pow]
    have hjj : ⟪X j, X j⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hX.2 j, one_pow]
    rw [inner_add_left, inner_add_right, inner_add_right, hii, hjj, real_inner_comm (X i) (X j)] at hnn
    linarith
  have hle_t (i j : Fin n) (hij : i ≠ j) : ⟪X i, X j⟫ ≤ t := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hMax i j hlt
    · rw [real_inner_comm]; exact hMax j i hgt
  have hS1 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ⟪X i, X j⟫ := sum_inner_nonneg X
  have hS2 : (n : ℝ) ^ 2 / 3 ≤ ∑ i : Fin n, ∑ j : Fin n, ⟪X i, X j⟫ ^ 2 :=
    sum_inner_sq_lb X hX.2
  have ht_pos : 0 < t := by
    by_contra ht0
    rw [not_lt] at ht0
    have hrow (i : Fin n) :
        ∑ j : Fin n, ⟪X i, X j⟫ * (⟪X i, X j⟫ + 1) ≤ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hdiag : ⟪X i, X i⟫ * (⟪X i, X i⟫ + 1) = 2 := by
        rw [real_inner_self_eq_norm_sq, hX.2 i, one_pow]; norm_num
      have hoff : ∑ j ∈ Finset.univ.erase i, ⟪X i, X j⟫ * (⟪X i, X j⟫ + 1) ≤ 0 := by
        refine Finset.sum_nonpos fun j hj => ?_
        have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        exact mul_nonpos_of_nonpos_of_nonneg ((hle_t i j hne).trans ht0) (by linarith [hge_neg1 i j])
      linarith
    have htot : ∑ i : Fin n, ∑ j : Fin n, ⟪X i, X j⟫ * (⟪X i, X j⟫ + 1) ≤ 2 * (n : ℝ) := by
      calc ∑ i : Fin n, ∑ j : Fin n, ⟪X i, X j⟫ * (⟪X i, X j⟫ + 1)
          ≤ ∑ _i : Fin n, (2 : ℝ) := Finset.sum_le_sum fun i _ => hrow i
        _ = 2 * (n : ℝ) := by simp [mul_comm]
    have hexp :
        ∑ i : Fin n, ∑ j : Fin n, ⟪X i, X j⟫ * (⟪X i, X j⟫ + 1) =
          (∑ i : Fin n, ∑ j : Fin n, ⟪X i, X j⟫ ^ 2) + (∑ i : Fin n, ∑ j : Fin n, ⟪X i, X j⟫) := by
      simp_rw [mul_add, mul_one, ← sq, Finset.sum_add_distrib]
    rw [hexp] at htot
    rcases hn with rfl | rfl <;> norm_num at hS2 htot <;> linarith
  refine ⟨ht_pos, ?_⟩
  rintro rfl
  by_contra ht_le
  rw [not_lt] at ht_le
  have hS3 : 0 ≤ ∑ i : Fin 8, ∑ j : Fin 8, ⟪X i, X j⟫ ^ 3 := sum_inner_cube_nonneg X
  let q : ℝ → ℝ := fun z => (z + 3 / 4) ^ 2 * (z - 57 / 250)
  have hrow (i : Fin 8) : ∑ j : Fin 8, q ⟪X i, X j⟫ ≤ 9457 / 4000 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag : q ⟪X i, X i⟫ = 9457 / 4000 := by
      dsimp only [q]
      rw [real_inner_self_eq_norm_sq, hX.2 i, one_pow]
      norm_num
    have hoff : ∑ j ∈ Finset.univ.erase i, q ⟪X i, X j⟫ ≤ 0 := by
      refine Finset.sum_nonpos fun j hj => ?_
      have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      dsimp only [q]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ((hle_t i j hne).trans ht_le |>.trans_eq rfl |> fun h => sub_nonpos.mpr h)
    linarith
  have htot_ub : ∑ i : Fin 8, ∑ j : Fin 8, q ⟪X i, X j⟫ ≤ 8 * (9457 / 4000) := by
    calc ∑ i : Fin 8, ∑ j : Fin 8, q ⟪X i, X j⟫
        ≤ ∑ _i : Fin 8, (9457 / 4000 : ℝ) := Finset.sum_le_sum fun i _ => hrow i
      _ = 8 * (9457 / 4000) := by simp
  have hq_exp (z : ℝ) :
      q z = z ^ 3 + (159 / 125) * z ^ 2 + (441 / 2000) * z - 513 / 4000 := by
    dsimp only [q]; ring
  have htot_eq :
      ∑ i : Fin 8, ∑ j : Fin 8, q ⟪X i, X j⟫ =
        (∑ i : Fin 8, ∑ j : Fin 8, ⟪X i, X j⟫ ^ 3) +
        (159 / 125) * (∑ i : Fin 8, ∑ j : Fin 8, ⟪X i, X j⟫ ^ 2) +
        (441 / 2000) * (∑ i : Fin 8, ∑ j : Fin 8, ⟪X i, X j⟫) - 64 * (513 / 4000) := by
    simp_rw [hq_exp, sub_eq_add_neg, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [htot_eq] at htot_ub
  norm_num at hS2 htot_ub
  linarith

end Sphere.Proofs
