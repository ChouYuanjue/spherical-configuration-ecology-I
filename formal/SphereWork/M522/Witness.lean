import SphereWork.M522.Pull

/-!
# M522：编码处的两个见证场

记 `m = codeM`、`b` 为下环深度、`k = m(1+b)`、`l = b + m²`。
北极边 `(0,1)` 的见证：北极拉向第一点（系数 `4k`），上环三点拉向北极（系数 `k + ε`），
下环三点拉向北极（系数 `l`）。在编码处第 `(0,1)` 行为 `(1-m²)(5k+ε)`，另两条北极行为
`(1-m²)(ε-k)`，六条跨层行为 `-εl`，三条下环行为负。
跨层边 `(1,2)` 的见证由下环三点的五个整系数拉动、第一点保持高度的转动与系数 `ε` 的
三个上环对向拉动组成：北极三行为 `ε` 乘负数，第 `(1,2)` 行为正，其余八行为负。
-/

noncomputable section
open scoped RealInnerProductSpace
open Filter Topology

namespace Sphere.Work.M522
open Sphere Sphere.Tasks

/-- 接触边：北极与上环、下环两点、相邻跨层。 -/
def isC (i j : Fin 7) : Prop := typ i j = 1 ∨ typ i j = 4 ∨ typ i j = 5

instance (i j : Fin 7) : Decidable (isC i j) := by unfold isC; infer_instance

/-- 三条北极边的边导数之和。 -/
def northSum (X v : Points 7) : ℝ := edgeD X v 0 1 + edgeD X v 0 3 + edgeD X v 0 5

/-- 六条跨层边的边导数之和（按 M521 的次序）。 -/
def crossSum (X v : Points 7) : ℝ :=
  edgeD X v 1 2 + edgeD X v 3 2 + edgeD X v 3 4 + edgeD X v 5 4 + edgeD X v 5 6 + edgeD X v 1 6

def kN : ℝ := codeM * (1 + bq)
def lN : ℝ := bq + codeM ^ 2

theorem num_facts : 0.2101 < codeM ∧ codeM < 0.2102 ∧ 0.688 < bq ∧ bq < 0.6881 ∧
    3 * bq ^ 2 = 1 + 2 * codeM :=
  ⟨m_bounds.1, m_bounds.2, b_bounds.1, b_bounds.2, depth_rels.2.2.1⟩

/-! ## 北极边的见证 -/

/-- 北极边 `(0,1)` 的见证场。 -/
def wN (ε : ℝ) (X : Points 7) : Points 7 :=
  (4 * kN) • pull X 0 1 + (kN + ε) • (pull X 1 0 + pull X 3 0 + pull X 5 0) +
    lN • (pull X 2 0 + pull X 4 0 + pull X 6 0)

theorem wN_tangent (ε : ℝ) {X : Points 7} (hX : ∀ j, ‖X j‖ = 1) : Tangent X (wN ε X) := by
  unfold wN
  have t := fun p q => pull_tangent hX p q
  exact tangent_add (tangent_add (tangent_smul (t 0 1) _)
    (tangent_smul (tangent_add (tangent_add (t 1 0) (t 3 0)) (t 5 0)) _))
    (tangent_smul (tangent_add (tangent_add (t 2 0) (t 4 0)) (t 6 0)) _)

theorem cont_edgeD_wN (ε : ℝ) (i j : Fin 7) :
    Continuous (fun X => edgeD X (wN ε X) i j) := by
  have e : (fun X => edgeD X (wN ε X) i j) = fun X =>
      4 * kN * edgeD X (pull X 0 1) i j +
        (kN + ε) * (edgeD X (pull X 1 0) i j + edgeD X (pull X 3 0) i j +
          edgeD X (pull X 5 0) i j) +
        lN * (edgeD X (pull X 2 0) i j + edgeD X (pull X 4 0) i j + edgeD X (pull X 6 0) i j) := by
    funext X
    simp only [wN, edgeD_add, edgeD_smul]
  rw [e]
  have h := fun p q => cont_edgeD_pull p q i j
  fun_prop

theorem wN_row (ε : ℝ) (i j : Fin 7) : edgeD optSeven (wN ε optSeven) i j =
    4 * kN * prow gtab 0 1 i j +
      (kN + ε) * (prow gtab 1 0 i j + prow gtab 3 0 i j + prow gtab 5 0 i j) +
      lN * (prow gtab 2 0 i j + prow gtab 4 0 i j + prow gtab 6 0 i j) := by
  simp only [wN, edgeD_add, edgeD_smul, prow_O]

theorem wN_O {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < kN) :
    0 < edgeD optSeven (wN ε optSeven) 0 1 ∧
    (∀ i j, i < j → isC i j → (i, j) ≠ (0, 1) → edgeD optSeven (wN ε optSeven) i j < 0) ∧
    northSum optSeven (wN ε optSeven) = 3 * (1 - codeM ^ 2) * (kN + ε) ∧
    crossSum optSeven (wN ε optSeven) = -(6 * ε * lN) := by
  obtain ⟨m1, m2, b1, b2, hb⟩ := num_facts
  have hk' : kN = codeM * (1 + bq) := rfl
  have hl' : lN = bq + codeM ^ 2 := rfl
  rw [hk'] at hε1
  have h1m : 0 < 1 - codeM * codeM := by nlinarith
  have hεl : 0 < ε * (bq + codeM ^ 2) := mul_pos hε0 (by positivity)
  have hA : 0 < (1 - codeM * codeM) * (5 * (codeM * (1 + bq)) + ε) :=
    mul_pos h1m (by nlinarith)
  have hB : 0 < (1 - codeM * codeM) * (codeM * (1 + bq) - ε) := mul_pos h1m (by linarith)
  have hC : 0 < (bq + codeM ^ 2) * (bq * (1 - codeM)) :=
    mul_pos (by positivity) (mul_pos (by linarith) (by linarith))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [wN_row]
    simp [prow, gtab, typ, val, uq, kN, lN]
    nlinarith
  · intro i j hij hC' hne
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | exact absurd hC' (by decide)
      | exact absurd rfl hne
      | (rw [wN_row]; simp [prow, gtab, typ, val, uq, gq, kN, lN]; nlinarith)
  · simp only [northSum, wN_row]
    simp [prow, gtab, typ, val, uq]
    ring
  · simp only [crossSum, wN_row]
    simp [prow, gtab, typ, val, uq, gq, kN, lN]
    ring

/-! ## 跨层边的见证 -/

/-- 跨层边见证的主体：下环五个整系数拉动与第一点保持高度的转动。 -/
def wC1 (X : Points 7) : Points 7 :=
  (-12 : ℝ) • pull X 2 4 + (2 : ℝ) • pull X 4 2 + (2 : ℝ) • pull X 4 6 + (3 : ℝ) • pull X 6 1 +
    (-1 : ℝ) • pull X 6 4 + (12 : ℝ) • pull X 1 3 + (-(18 * codeM)) • pull X 1 0

/-- 上环三点的对向拉动。 -/
def wC2 (X : Points 7) : Points 7 := pull X 1 4 + pull X 3 6 + pull X 5 2

/-- 跨层边 `(1,2)` 的见证场。 -/
def wC (ε : ℝ) (X : Points 7) : Points 7 := wC1 X + ε • wC2 X

theorem wC_tangent (ε : ℝ) {X : Points 7} (hX : ∀ j, ‖X j‖ = 1) : Tangent X (wC ε X) := by
  unfold wC wC1 wC2
  have t := fun p q => pull_tangent hX p q
  refine tangent_add (tangent_add (tangent_add (tangent_add (tangent_add (tangent_add
    (tangent_add (tangent_smul (t 2 4) _) (tangent_smul (t 4 2) _)) (tangent_smul (t 4 6) _))
    (tangent_smul (t 6 1) _)) (tangent_smul (t 6 4) _)) (tangent_smul (t 1 3) _))
    (tangent_smul (t 1 0) _)) (tangent_smul (tangent_add (tangent_add (t 1 4) (t 3 6)) (t 5 2)) _)

theorem cont_edgeD_wC (ε : ℝ) (i j : Fin 7) :
    Continuous (fun X => edgeD X (wC ε X) i j) := by
  have e : (fun X => edgeD X (wC ε X) i j) = fun X =>
      -12 * edgeD X (pull X 2 4) i j + 2 * edgeD X (pull X 4 2) i j +
        2 * edgeD X (pull X 4 6) i j + 3 * edgeD X (pull X 6 1) i j +
        -1 * edgeD X (pull X 6 4) i j + 12 * edgeD X (pull X 1 3) i j +
        -(18 * codeM) * edgeD X (pull X 1 0) i j +
        ε * (edgeD X (pull X 1 4) i j + edgeD X (pull X 3 6) i j + edgeD X (pull X 5 2) i j) := by
    funext X
    simp only [wC, wC1, wC2, edgeD_add, edgeD_smul]
  rw [e]
  have h := fun p q => cont_edgeD_pull p q i j
  fun_prop

theorem wC_row (ε : ℝ) (i j : Fin 7) : edgeD optSeven (wC ε optSeven) i j =
    edgeD optSeven (wC1 optSeven) i j + ε * edgeD optSeven (wC2 optSeven) i j := by
  simp only [wC, edgeD_add, edgeD_smul]

theorem wC1_row (i j : Fin 7) : edgeD optSeven (wC1 optSeven) i j =
    -12 * prow gtab 2 4 i j + 2 * prow gtab 4 2 i j + 2 * prow gtab 4 6 i j +
      3 * prow gtab 6 1 i j + -1 * prow gtab 6 4 i j + 12 * prow gtab 1 3 i j +
      -(18 * codeM) * prow gtab 1 0 i j := by
  simp only [wC1, edgeD_add, edgeD_smul, prow_O]

theorem wC2_row (i j : Fin 7) : edgeD optSeven (wC2 optSeven) i j =
    prow gtab 1 4 i j + prow gtab 3 6 i j + prow gtab 5 2 i j := by
  simp only [wC2, edgeD_add, prow_O]

theorem wC1_O : 16 < edgeD optSeven (wC1 optSeven) 1 2 ∧
    (∀ i j, i < j → isC i j → (i, j) ≠ (1, 2) → typ i j ≠ 1 →
      edgeD optSeven (wC1 optSeven) i j ≤ -1) ∧
    (∀ i j, typ i j = 1 → edgeD optSeven (wC1 optSeven) i j = 0) ∧
    8 < crossSum optSeven (wC1 optSeven) := by
  obtain ⟨m1, m2, b1, b2, hb⟩ := num_facts
  have hbm : 0.688 * 0.2101 < bq * codeM := by nlinarith
  have hbm' : bq * codeM < 0.6881 * 0.2102 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [wC1_row]
    simp [prow, gtab, typ, val, uq, gq]
    nlinarith
  · intro i j hij hC hne hN
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | exact absurd hC (by decide)
      | exact absurd rfl hne
      | exact absurd rfl hN
      | (rw [wC1_row]; simp [prow, gtab, typ, val, uq, gq]; nlinarith)
  · intro i j hN
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hN (by decide)
      | (rw [wC1_row]; simp [prow, gtab, typ, val, uq, gq]; done)
      | (rw [wC1_row]; simp [prow, gtab, typ, val, uq, gq]; ring)
  · simp only [crossSum, wC1_row]
    simp [prow, gtab, typ, val, uq, gq]
    nlinarith

theorem wC2_O : (∀ i j, i < j → isC i j → edgeD optSeven (wC2 optSeven) i j ≤ 1 / 2) ∧
    (∀ i j, typ i j = 1 → edgeD optSeven (wC2 optSeven) i j < 0) ∧
    0 < edgeD optSeven (wC2 optSeven) 1 2 ∧
    northSum optSeven (wC2 optSeven) = -(3 * (bq - 3 * bq * codeM ^ 2 - 2 * codeM ^ 2)) ∧
    0 ≤ crossSum optSeven (wC2 optSeven) := by
  obtain ⟨m1, m2, b1, b2, hb⟩ := num_facts
  have hbm : 0.688 * 0.2101 < bq * codeM := by nlinarith
  have hbm' : bq * codeM < 0.6881 * 0.2102 := by nlinarith
  have hbmm : 0 < bq * codeM * codeM := by positivity
  have hbmm' : bq * codeM * codeM < 0.6881 * 0.2102 * 0.2102 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij hC
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | exact absurd hC (by decide)
      | (rw [wC2_row]; simp [prow, gtab, typ, val, uq, gq]; done)
      | (rw [wC2_row]; simp [prow, gtab, typ, val, uq, gq]; nlinarith)
  · intro i j hN
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hN (by decide)
      | (rw [wC2_row]; simp [prow, gtab, typ, val, uq, gq]; nlinarith)
  · rw [wC2_row]
    simp [prow, gtab, typ, val, uq, gq]
    nlinarith
  · simp only [northSum, wC2_row]
    simp [prow, gtab, typ, val, uq, gq]
    ring
  · simp only [crossSum, wC2_row]
    simp [prow, gtab, typ, val, uq, gq]
    nlinarith

theorem wC_O {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    0 < edgeD optSeven (wC ε optSeven) 1 2 ∧
    (∀ i j, i < j → isC i j → (i, j) ≠ (1, 2) → edgeD optSeven (wC ε optSeven) i j < 0) ∧
    northSum optSeven (wC ε optSeven) = -(3 * ε * (bq - 3 * bq * codeM ^ 2 - 2 * codeM ^ 2)) ∧
    8 < crossSum optSeven (wC ε optSeven) := by
  obtain ⟨a1, a2, a3, a4⟩ := wC1_O
  obtain ⟨c1, c2, c3, c4, c5⟩ := wC2_O
  refine ⟨?_, fun i j hij hC hne => ?_, ?_, ?_⟩
  · rw [wC_row]
    nlinarith [mul_pos hε0 c3]
  · rw [wC_row]
    by_cases hN : typ i j = 1
    · rw [a3 i j hN]
      nlinarith [mul_pos hε0 (neg_pos.mpr (c2 i j hN))]
    · have h1 := a2 i j hij hC hne hN
      have h2 := c1 i j hij hC
      nlinarith
  · have e : northSum optSeven (wC ε optSeven) =
        northSum optSeven (wC1 optSeven) + ε * northSum optSeven (wC2 optSeven) := by
      simp only [northSum, wC_row]; ring
    have h0 : northSum optSeven (wC1 optSeven) = 0 := by
      simp only [northSum]
      rw [a3 0 1 (by decide), a3 0 3 (by decide), a3 0 5 (by decide)]
      ring
    rw [e, h0, c4]
    ring
  · have e : crossSum optSeven (wC ε optSeven) =
        crossSum optSeven (wC1 optSeven) + ε * crossSum optSeven (wC2 optSeven) := by
      simp only [crossSum, wC_row]; ring
    rw [e]
    nlinarith [mul_nonneg hε0.le c5]

end Sphere.Work.M522
