import SphereWork.M324.Cubic
import SphereWork.M324.Moments

noncomputable section
namespace Sphere.Proofs.M324Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

/- Eliminate seven coordinates by the seven row sums. H encodes twice the
signed entry. In particular all linear combinations have integral coefficients.
The order of the free coordinates is fixed by `coords`. -/

def spike (i : Var) (a : ℤ) : Row := fun j => if i = j then a else 0

def unitRow : Row := spike 0 1

lemma dot_sum (x : Var → ℝ) (a : Row) : dot x a = ∑ i, (a i : ℝ) * x i := by
  rw [dot, ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]

lemma dot_spike (x : Var → ℝ) (i : Var) (a : ℤ) :
    dot x (spike i a) = (a : ℝ) * x i := by
  simp [dot_sum, spike, ite_mul]

def coords (w : Table) : Var → ℝ :=
  ![1, w 0 2, w 0 3, w 0 4, w 0 5, w 1 2, w 1 3, w 1 4, w 1 5, w 2 6, w 3 4, w 3 5, w 3 6, w 4 6, w 5 6]

lemma coords_bound {w : Table} (hw : Moments w) (i : Var) : |coords w i| ≤ 1 := by
  fin_cases i <;> norm_num [coords] <;> exact hw.bound _ _

lemma dot_unit (w : Table) : dot (coords w) unitRow = 1 := by
  rw [unitRow, dot_spike]
  norm_num [coords]

private def row01 : Row := ![1, -1, -1, -1, -1, -1, -1, -1, -1, 1, 0, 0, 1, 1, 1]
private def row06 : Row := ![1, -1, -1, -1, -1, 1, 1, 1, 1, -1, 0, 0, -1, -1, -1]
private def row16 : Row := ![1, 1, 1, 1, 1, -1, -1, -1, -1, -1, 0, 0, -1, -1, -1]
private def row23 : Row := ![2, 0, -2, 0, 0, 0, -2, 0, 0, 0, -2, -2, -2, 0, 0]
private def row24 : Row := ![0, -1, 1, -1, 1, -1, 1, -1, 1, -1, 0, 2, 1, -1, 1]
private def row25 : Row := ![0, -1, 1, 1, -1, -1, 1, 1, -1, -1, 2, 0, 1, 1, -1]
private def row45 : Row := ![2, 1, -1, -1, -1, 1, -1, -1, -1, 1, -2, -2, -1, -1, -1]

def H : Vertex → Vertex → Row :=
  ![![0, row01, spike 1 2, spike 2 2, spike 3 2, spike 4 2, row06],
    ![row01, 0, spike 5 2, spike 6 2, spike 7 2, spike 8 2, row16],
    ![spike 1 2, spike 5 2, 0, row23, row24, row25, spike 9 2],
    ![spike 2 2, spike 6 2, row23, 0, spike 10 2, spike 11 2, spike 12 2],
    ![spike 3 2, spike 7 2, row24, spike 10 2, 0, row45, spike 13 2],
    ![spike 4 2, spike 8 2, row25, spike 11 2, row45, 0, spike 14 2],
    ![row06, row16, spike 9 2, spike 12 2, spike 13 2, spike 14 2, 0]]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem dot_H {w : Table} (hw : Moments w) (i j : Vertex) :
    dot (coords w) (H i j) = 2 * w i j := by
  have s0 := hw.rows 0
  have s1 := hw.rows 1
  have s2 := hw.rows 2
  have s3 := hw.rows 3
  have s4 := hw.rows 4
  have s5 := hw.rows 5
  have s6 := hw.rows 6
  norm_num [Fin.sum_univ_succ, hw.diag,
    hw.symm 1 0,
    hw.symm 2 0,
    hw.symm 3 0,
    hw.symm 4 0,
    hw.symm 5 0,
    hw.symm 6 0,
    hw.symm 2 1,
    hw.symm 3 1,
    hw.symm 4 1,
    hw.symm 5 1,
    hw.symm 6 1,
    hw.symm 3 2,
    hw.symm 4 2,
    hw.symm 5 2,
    hw.symm 6 2,
    hw.symm 4 3,
    hw.symm 5 3,
    hw.symm 6 3,
    hw.symm 5 4,
    hw.symm 6 4,
    hw.symm 6 5] at s0 s1 s2 s3 s4 s5 s6
  have h01 : dot (coords w) row01 = 2 * w 0 1 := by
    norm_num [dot_sum, Fin.sum_univ_succ, coords, row01]
    linarith only [s0, s1, s2, s3, s4, s5, s6]
  have h06 : dot (coords w) row06 = 2 * w 0 6 := by
    norm_num [dot_sum, Fin.sum_univ_succ, coords, row06]
    linarith only [s0, s1, s2, s3, s4, s5, s6]
  have h16 : dot (coords w) row16 = 2 * w 1 6 := by
    norm_num [dot_sum, Fin.sum_univ_succ, coords, row16]
    linarith only [s0, s1, s2, s3, s4, s5, s6]
  have h23 : dot (coords w) row23 = 2 * w 2 3 := by
    norm_num [dot_sum, Fin.sum_univ_succ, coords, row23]
    linarith only [s0, s1, s2, s3, s4, s5, s6]
  have h24 : dot (coords w) row24 = 2 * w 2 4 := by
    norm_num [dot_sum, Fin.sum_univ_succ, coords, row24]
    linarith only [s0, s1, s2, s3, s4, s5, s6]
  have h25 : dot (coords w) row25 = 2 * w 2 5 := by
    norm_num [dot_sum, Fin.sum_univ_succ, coords, row25]
    linarith only [s0, s1, s2, s3, s4, s5, s6]
  have h45 : dot (coords w) row45 = 2 * w 4 5 := by
    norm_num [dot_sum, Fin.sum_univ_succ, coords, row45]
    linarith only [s0, s1, s2, s3, s4, s5, s6]
  have z : dot (coords w) 0 = 0 := by simp [dot_sum]
  fin_cases i <;> fin_cases j <;>
    norm_num [H, dot_spike, z, h01, h06, h16, h23, h24, h25, h45, hw.diag,
    hw.symm 1 0,
    hw.symm 2 0,
    hw.symm 3 0,
    hw.symm 4 0,
    hw.symm 5 0,
    hw.symm 6 0,
    hw.symm 2 1,
    hw.symm 3 1,
    hw.symm 4 1,
    hw.symm 5 1,
    hw.symm 6 1,
    hw.symm 3 2,
    hw.symm 4 2,
    hw.symm 5 2,
    hw.symm 6 2,
    hw.symm 4 3,
    hw.symm 5 3,
    hw.symm 6 3,
    hw.symm 5 4,
    hw.symm 6 4,
    hw.symm 6 5] <;> norm_num [coords]

end Sphere.Proofs.M324Work
