import Mathlib.Analysis.InnerProductSpace.GramMatrix
import SphereTasks.Part3

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

private lemma signs4_pos (a : Fin 3) :
    ∃ i j : Fin 4, i ≠ j ∧ signs4 i a = 1 ∧ signs4 j a = 1 := by
  fin_cases a
  · exact ⟨0, 1, by decide, by norm_num [signs4], by norm_num [signs4]⟩
  · exact ⟨0, 2, by decide, by norm_num [signs4], by norm_num [signs4]⟩
  · exact ⟨0, 3, by decide, by norm_num [signs4], by norm_num [signs4]⟩

private lemma signs4_neg (a : Fin 3) :
    ∃ i j : Fin 4, i ≠ j ∧ signs4 i a = -1 ∧ signs4 j a = -1 := by
  fin_cases a
  · exact ⟨2, 3, by decide, by norm_num [signs4], by norm_num [signs4]⟩
  · exact ⟨1, 3, by decide, by norm_num [signs4], by norm_num [signs4]⟩
  · exact ⟨1, 2, by decide, by norm_num [signs4], by norm_num [signs4]⟩

private lemma det_gram_four (h U V W aa bb cc : ℝ) :
    Matrix.det !![h, bb, cc, aa;
                 bb, U, -aa, -cc;
                 cc, -aa, V, -bb;
                 aa, -cc, -bb, W] =
    (U * V - aa ^ 2) * (h * W - aa ^ 2)
      - ((h * U + V * W + 2 * aa ^ 2) * bb ^ 2
        + (h * V + U * W + 2 * aa ^ 2) * cc ^ 2
        + 6 * aa * bb * cc - (bb ^ 2 - cc ^ 2) ^ 2)
      - 2 * aa * bb * cc * (h + U + V + W - 3) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]
  ring

theorem verifiedM337 (hM307 : M307) : M337 := by
  intro X Y Z h hbest
  rcases hbest with ⟨hcap, hbh, hnorm4, hsortedY, hsortedZ⟩
  have hXunit : UnitPoints X := hcap.1.1.2
  have hmax : MaxLe X (1/3) := hcap.2
  rcases hnorm4.1 with ⟨σ, hσY, hσZ⟩
  have hYnorm : ∀ i : Fin 4, ‖Y i‖ = Real.sqrt 3 := by
    intro i
    rw [hσY i, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 3),
      hXunit _, mul_one]
  have hm := hM307 Y (Real.sqrt 3) hYnorm
  have h_inner_le : ∀ p q : Fin 4, p ≠ q → dGram Y p q ≤ 1 := by
    intro p q hpq
    unfold dGram
    rw [hσY p, hσY q]
    simp only [inner_smul_left, inner_smul_right, conj_trivial]
    have hne : σ (Fin.castAdd 4 p) ≠ σ (Fin.castAdd 4 q) := by
      intro hEq
      exact hpq (Fin.castAdd_inj.mp (σ.injective hEq))
    have hXle : ⟪X (σ (Fin.castAdd 4 p)), X (σ (Fin.castAdd 4 q))⟫ ≤ 1/3 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hmax _ _ hlt
      · rw [real_inner_comm]
        exact hmax _ _ hgt
    have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := by
      rw [← sq, Real.sq_sqrt (by norm_num)]
    nlinarith [hXle, Real.sqrt_nonneg 3]
  dsimp only
  set U := aLen Y 0
  set V := aLen Y 1
  set W := aLen Y 2
  set bb := beta4 Y 0
  set cc := beta4 Y 1
  set aa := beta4 Y 2
  refine ⟨?_, ?_, ?_⟩
  · have hns := hm.2.1
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hns
    simp only [Fin.sum_univ_three] at hns
    simp only [U, V, W, aLen]
    linarith [hns, hnorm4.2.1]
  · intro i
    have hplus : h + aLen Y i + 2 * beta4 Y i ≤ 2 := by
      obtain ⟨p, q, hpq, hsp, hsq⟩ := signs4_pos i
      have hpqd := hm.2.2.2.1 p q i hpq (by rw [hsp, hsq])
      have hle := h_inner_le p q hpq
      rw [hsp, one_smul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hpqd
      have hnormeq : ‖center4 Y + axis4 Y i‖ ^ 2 = h + aLen Y i + 2 * beta4 Y i := by
        rw [norm_add_sq_real, hnorm4.2.1]
        simp only [beta4, aLen]
        ring
      rw [hnormeq] at hpqd
      linarith
    have hminus : h + aLen Y i - 2 * beta4 Y i ≤ 2 := by
      obtain ⟨p, q, hpq, hsp, hsq⟩ := signs4_neg i
      have hpqd := hm.2.2.2.1 p q i hpq (by rw [hsp, hsq])
      have hle := h_inner_le p q hpq
      rw [hsp, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hpqd
      simp only [neg_smul, one_smul, ← sub_eq_add_neg] at hpqd
      have hnormeq : ‖center4 Y - axis4 Y i‖ ^ 2 = h + aLen Y i - 2 * beta4 Y i := by
        rw [norm_sub_sq_real, hnorm4.2.1]
        simp only [beta4, aLen]
        ring
      rw [hnormeq] at hpqd
      linarith
    have hle1 : 2 * beta4 Y i ≤ 2 - h - aLen Y i := by linarith
    have hle2 : -(2 * beta4 Y i) ≤ 2 - h - aLen Y i := by linarith
    have habs : |2 * beta4 Y i| ≤ 2 - h - aLen Y i := abs_le.mpr ⟨by linarith, hle1⟩
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at habs
    exact habs
  · let cen := center4 Y
    let e0 := axis4 Y 0
    let e1 := axis4 Y 1
    let e2 := axis4 Y 2
    let v : Fin 4 → E := ![cen, e0, e1, e2]
    have hnotli : ¬ LinearIndependent ℝ v := by
      intro hli
      have hcard := hli.fintype_card_le_finrank
      have hfr : Module.finrank ℝ E = 3 := by
        simp [E]
      rw [hfr] at hcard
      norm_num at hcard
    have hdet0 : (Matrix.gram ℝ v).det = 0 := by
      by_contra hne
      exact hnotli ((Matrix.det_gram_ne_zero_iff_linearIndependent).mp hne)
    have hbeta0 : ⟪cen, e0⟫ = bb := by simp [cen, e0, bb, beta4]
    have hbeta1 : ⟪cen, e1⟫ = cc := by simp [cen, e1, cc, beta4]
    have hbeta2 : ⟪cen, e2⟫ = aa := by simp [cen, e2, aa, beta4]
    have hbeta0' : ⟪e0, cen⟫ = bb := by rw [real_inner_comm]; exact hbeta0
    have hbeta1' : ⟪e1, cen⟫ = cc := by rw [real_inner_comm]; exact hbeta1
    have hbeta2' : ⟪e2, cen⟫ = aa := by rw [real_inner_comm]; exact hbeta2
    have hccN : ‖cen‖ ^ 2 = h := hnorm4.2.1
    have hlen0N : ‖e0‖ ^ 2 = U := by simp [e0, U, aLen]
    have hlen1N : ‖e1‖ ^ 2 = V := by simp [e1, V, aLen]
    have hlen2N : ‖e2‖ ^ 2 = W := by simp [e2, W, aLen]
    have horth01 : ⟪e0, e1⟫ = -aa := by
      have h := hm.2.2.1 2 0 1 (by decide) (by decide) (by decide)
      simpa [e0, e1, e2, aa, beta4] using h
    have horth02 : ⟪e0, e2⟫ = -cc := by
      have h := hm.2.2.1 1 0 2 (by decide) (by decide) (by decide)
      simpa [e0, e1, e2, cc, beta4] using h
    have horth12 : ⟪e1, e2⟫ = -bb := by
      have h := hm.2.2.1 0 1 2 (by decide) (by decide) (by decide)
      simpa [e0, e1, e2, bb, beta4] using h
    have horth10 : ⟪e1, e0⟫ = -aa := by rw [real_inner_comm, horth01]
    have horth20 : ⟪e2, e0⟫ = -cc := by rw [real_inner_comm, horth02]
    have horth21 : ⟪e2, e1⟫ = -bb := by rw [real_inner_comm, horth12]
    have hgram_eq : Matrix.gram ℝ v =
        !![h, bb, cc, aa;
           bb, U, -aa, -cc;
           cc, -aa, V, -bb;
           aa, -cc, -bb, W] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.gram_apply, v, hccN, hbeta0, hbeta1, hbeta2, hbeta0', hbeta1', hbeta2',
          hlen0N, hlen1N, hlen2N,
          horth01, horth02, horth12, horth10, horth20, horth21]
    have hdet_exp := hdet0
    rw [hgram_eq, det_gram_four] at hdet_exp
    have hsum3 : h + U + V + W = 3 := by
      have h1 : U + V + W = 3 - h := by
        have hns := hm.2.1
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hns
        simp only [Fin.sum_univ_three] at hns
        simp only [U, V, W, aLen]
        linarith [hns, hnorm4.2.1]
      linarith
    have hbc0 : 2 * aa * bb * cc * (h + U + V + W - 3) = 0 := by
      rw [hsum3]
      ring
    linarith

end Sphere.Proofs
