import SphereTasks.Part1B
import Mathlib.Analysis.Matrix.PosDef

namespace Sphere.Proofs
open Sphere.Tasks
open scoped BigOperators Matrix

noncomputable section

private theorem trace_conj {n : ℕ} (U : unitary (Matrix (Fin n) (Fin n) ℝ)) (A : Matrix (Fin n) (Fin n) ℝ) :
    (((Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ)) U) A).trace = A.trace := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
  simp

private theorem conj_symm {n : ℕ} (U : unitary (Matrix (Fin n) (Fin n) ℝ)) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = A) : (((Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ)) U) A).transpose =
      ((Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ)) U) A := by
  have hstar : star A = A := by simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hA
  have h := map_star ((Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ)) U) A
  rw [hstar] at h
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h.symm

private theorem diag_trace (n : ℕ) (lam : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (A * Matrix.diagonal lam).trace = ∑ i, A i i * lam i := by
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]

private theorem diag_trace_sq (n : ℕ) (lam : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = A) :
    (A * Matrix.diagonal lam * A * Matrix.diagonal lam).trace =
      ∑ i, ∑ j, lam i * lam j * (A i j)^2 := by
  have hsym (i j : Fin n) : A j i = A i j := by
    have h := congrFun (congrFun hA i) j
    simpa using h
  simp only [Matrix.trace, Matrix.diag_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_diagonal, hsym]
  ring

private theorem diagonal_forward (n d : ℕ) (lam : Fin n → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (hcard : (Finset.univ.filter (fun i => lam i ≠ 0)).card ≤ d)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = A) :
    (A * Matrix.diagonal lam).trace ^ 2 ≤ (d:ℝ) * (A * Matrix.diagonal lam * A * Matrix.diagonal lam).trace := by
  classical
  let T := Finset.univ.filter (fun i => lam i ≠ 0)
  have htrace : (∑ i, A i i * lam i) = ∑ i ∈ T, A i i * lam i := by
    symm
    apply Finset.sum_subset (Finset.subset_univ T)
    intro i hi hnot
    have : lam i = 0 := by simpa [T] using hnot
    simp [this]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) (fun i => A i i*lam i)
  have hcs' : (∑ i ∈ T, A i i*lam i)^2 ≤ (T.card:ℝ) * ∑ i ∈ T, (A i i*lam i)^2 := by
    simpa using hcs
  have hdiag : (∑ i ∈ T, (A i i*lam i)^2) ≤ ∑ i, ∑ j, lam i*lam j*(A i j)^2 := by
    calc
      _ ≤ ∑ i, (A i i*lam i)^2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
        (fun i _ _ => sq_nonneg _)
      _ ≤ ∑ i, ∑ j, lam i*lam j*(A i j)^2 := by
        apply Finset.sum_le_sum
        intro i _
        have hsingle := Finset.single_le_sum (s := Finset.univ)
          (fun j _ => mul_nonneg (mul_nonneg (hlam i) (hlam j)) (sq_nonneg (A i j))) (Finset.mem_univ i)
        convert hsingle using 1 <;> ring
  have hdiagneg : 0 ≤ ∑ i ∈ T, (A i i*lam i)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcard' : (T.card:ℝ) ≤ d := by exact_mod_cast hcard
  have h1 := mul_le_mul_of_nonneg_right hcard' hdiagneg
  have h2 := mul_le_mul_of_nonneg_left hdiag (by positivity : (0:ℝ) ≤ d)
  rw [diag_trace, diag_trace_sq n lam A hA, htrace]
  nlinarith

private theorem diagonal_reverse (n d : ℕ) (lam : Fin n → ℝ)
    (h : ∀ A : Matrix (Fin n) (Fin n) ℝ, A.transpose = A →
      (A * Matrix.diagonal lam).trace ^ 2 ≤ (d:ℝ) * (A * Matrix.diagonal lam * A * Matrix.diagonal lam).trace) :
    (Finset.univ.filter (fun i => lam i ≠ 0)).card ≤ d := by
  classical
  let T := Finset.univ.filter (fun i => lam i ≠ 0)
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i => (lam i)⁻¹)
  have hA : A.transpose = A := Matrix.diagonal_transpose _
  have hAG : A * Matrix.diagonal lam = Matrix.diagonal (fun i => if lam i = 0 then 0 else 1) := by
    ext i j
    rw [Matrix.mul_diagonal]
    simp only [A, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst j
      by_cases hh : lam i = 0 <;> simp [hh]
    · simp [hij]
  have hdiag : (A * Matrix.diagonal lam).trace = (T.card:ℝ) := by
    rw [hAG, Matrix.trace_diagonal]
    simp [T, Finset.sum_ite]
  have hquad : (A * Matrix.diagonal lam * A * Matrix.diagonal lam).trace = (T.card:ℝ) := by
    have hh : A * Matrix.diagonal lam * A * Matrix.diagonal lam =
        (A * Matrix.diagonal lam) * (A * Matrix.diagonal lam) := by simp [Matrix.mul_assoc]
    rw [hh,hAG]
    have hsq : Matrix.diagonal (fun i => if lam i = 0 then (0:ℝ) else 1) *
        Matrix.diagonal (fun i => if lam i = 0 then (0:ℝ) else 1) =
        Matrix.diagonal (fun i => if lam i = 0 then (0:ℝ) else 1) := by
      ext i j
      rw [Matrix.mul_diagonal]
      simp only [Matrix.diagonal_apply]
      by_cases hij : i = j <;> by_cases hz : lam j = 0 <;> simp [hij,hz]
    rw [hsq, Matrix.trace_diagonal]
    simp [T, Finset.sum_ite]
  have hh := h A hA
  rw [hdiag,hquad] at hh
  have hnonneg : (0:ℝ) ≤ T.card := by positivity
  have hd : (T.card:ℝ) ≤ d := by nlinarith
  exact_mod_cast hd

set_option maxHeartbeats 3000000 in
theorem verifiedM135 : M135 := by
  intro n d G hG
  classical
  let H := hG.isHermitian
  let U := star H.eigenvectorUnitary
  let φ := (Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ)) U
  let lam : Fin n → ℝ := H.eigenvalues
  have hlam : ∀ i, 0 ≤ lam i := hG.eigenvalues_nonneg
  have hdiag : φ G = Matrix.diagonal lam := by
    have hh := H.conjStarAlgAut_star_eigenvectorUnitary
    simpa [φ,U,lam] using hh
  have hcard : (Finset.univ.filter (fun i => lam i ≠ 0)).card = G.rank := by
    rw [H.rank_eq_card_non_zero_eigs]
    symm
    exact Fintype.card_subtype (fun i => lam i ≠ 0)
  have hlin (A : GramMat n) : (A*G).trace = (φ A * Matrix.diagonal lam).trace := by
    have hh := trace_conj U (A*G)
    change (φ (A*G)).trace = (A*G).trace at hh
    rw [map_mul,hdiag] at hh
    exact hh.symm
  have hquad (A : GramMat n) : (A*G*A*G).trace =
      (φ A * Matrix.diagonal lam * φ A * Matrix.diagonal lam).trace := by
    have hh := trace_conj U (A*G*A*G)
    change (φ (A*G*A*G)).trace = (A*G*A*G).trace at hh
    simp only [map_mul,hdiag] at hh
    exact hh.symm
  constructor
  · intro hr A hA
    rw [hlin A, hquad A]
    exact diagonal_forward n d lam hlam (by rw [hcard]; exact hr) (φ A) (conj_symm U A hA)
  · intro ht
    rw [← hcard]
    apply diagonal_reverse n d lam
    intro B hB
    let A := φ.symm B
    have hstar : star B = B := by simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hB
    have hAstar : star A = A := by
      have hh := map_star φ.symm B
      rw [hstar] at hh
      exact hh.symm
    have hA : A.transpose = A := by simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hAstar
    have hh := ht A hA
    rw [hlin A, hquad A] at hh
    have hφA : φ A = B := by simp [A]
    rwa [hφA] at hh
end
end Sphere.Proofs
