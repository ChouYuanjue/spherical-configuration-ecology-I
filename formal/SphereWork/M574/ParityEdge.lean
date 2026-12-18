import SphereTasks.Part5
import SphereWork.M574.RowDiff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section

open scoped BigOperators RealInnerProductSpace Topology
open Filter

namespace Sphere.Work.M574.ParityEdge

open Sphere Sphere.Tasks

lemma paritySq_nonneg (X : Points 8) (k : Fin 2) (a : Fin 3) :
    0 ≤ paritySq X k a := by
  unfold paritySq
  exact div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun b _ => sq_nonneg _)

/-- Edge inner product of the parity projection in a coordinate direction. -/
lemma inner_parityProjection_edge (X : Points 8) (a : Fin 3) (i : Fin 4) :
    ⟪parityProjection X (RowDiff.cubeEdgeL i), parityProjection X (RowDiff.cubeEdgeR a i)⟫ =
      (∑ b : Fin 3,
        Real.sqrt (paritySq X 0 b * paritySq X 1 b)) -
        2 * Real.sqrt (paritySq X 0 a * paritySq X 1 a) := by
  have hsqrt : ∀ b : Fin 3,
      Real.sqrt (paritySq X 1 b) * Real.sqrt (paritySq X 0 b) =
        Real.sqrt (paritySq X 0 b * paritySq X 1 b) := by
    intro b
    rw [← Real.sqrt_mul (paritySq_nonneg X 1 b), mul_comm]
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  fin_cases a <;> fin_cases i <;>
    simp [RowDiff.cubeEdgeL, RowDiff.cubeEdgeR, parityProjection, cubeSigns, xyz,
      Fin.sum_univ_three, hsqrt]
  all_goals ring

/-- The geometric-mean quantity `p_a = sqrt(u_a v_a)` of a configuration. -/
def parityP (X : Points 8) (a : Fin 3) : ℝ :=
  Real.sqrt (paritySq X 0 a * paritySq X 1 a)

/-- The fixed-subspace edge inner product `t_a^0 = sum_b p_b - 2 p_a`. -/
def parityT0 (X : Points 8) (a : Fin 3) : ℝ :=
  (∑ b : Fin 3, parityP X b) - 2 * parityP X a

lemma inner_parityProjection_edge_eq_t0 (X : Points 8) (a : Fin 3) (i : Fin 4) :
    ⟪parityProjection X (RowDiff.cubeEdgeL i), parityProjection X (RowDiff.cubeEdgeR a i)⟫ =
      parityT0 X a := by
  simpa [parityT0, parityP] using inner_parityProjection_edge X a i

lemma inner_parityProjection_edge_const (X : Points 8) (a : Fin 3) (i j : Fin 4) :
    ⟪parityProjection X (RowDiff.cubeEdgeL i), parityProjection X (RowDiff.cubeEdgeR a i)⟫ =
      ⟪parityProjection X (RowDiff.cubeEdgeL j), parityProjection X (RowDiff.cubeEdgeR a j)⟫ := by
  rw [inner_parityProjection_edge_eq_t0, inner_parityProjection_edge_eq_t0]

lemma parityP_nonneg (X : Points 8) (a : Fin 3) : 0 ≤ parityP X a :=
  Real.sqrt_nonneg _

lemma parityP_sq (X : Points 8) (a : Fin 3) :
    (parityP X a)^2 = paritySq X 0 a * paritySq X 1 a := by
  unfold parityP
  exact Real.sq_sqrt (mul_nonneg (paritySq_nonneg X 0 a) (paritySq_nonneg X 1 a))

lemma four_parityP_sq (X : Points 8) (a : Fin 3) :
    4 * (parityP X a)^2 = (2/3 + cubeA X a)^2 - (cubeD X a)^2 := by
  rw [parityP_sq]
  unfold cubeA cubeD
  ring

/-- The remainder `r_a = q - p_a`. -/
def parityR (q : ℝ) (X : Points 8) (a : Fin 3) : ℝ := q - parityP X a

/-- The three remainders sum relation: `q - t_a^0 = r_b + r_c - r_a`. -/
lemma sigma_eq_remainder (q : ℝ) (X : Points 8) :
    q - parityT0 X 0 = parityR q X 1 + parityR q X 2 - parityR q X 0 ∧
    q - parityT0 X 1 = parityR q X 0 + parityR q X 2 - parityR q X 1 ∧
    q - parityT0 X 2 = parityR q X 0 + parityR q X 1 - parityR q X 2 := by
  simp only [parityT0, parityR, Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_⟩ <;> ring

def parityDen (X : Points 8) (k : Fin 2) : ℝ :=
  let m := fun b : Fin 3 => ∑ j : Fin 4,
    cubeSigns ⟨4 * k.val + j.val, by omega⟩ b * ringShift X k j b
  ∑ b : Fin 3, (m b)^2

lemma sum_paritySq_of_den_ne_zero (X : Points 8) (k : Fin 2)
    (h : parityDen X k ≠ 0) : ∑ a : Fin 3, paritySq X k a = 1 := by
  unfold paritySq parityDen at *
  simp only
  rw [← Finset.sum_div]
  exact div_self h

lemma sum_cubeA_eq_zero (X : Points 8)
    (h0 : parityDen X 0 ≠ 0) (h1 : parityDen X 1 ≠ 0) :
    ∑ a : Fin 3, cubeA X a = 0 := by
  unfold cubeA
  have e : (∑ a : Fin 3, (paritySq X 0 a + paritySq X 1 a - 2/3 : ℝ))
      = (∑ a : Fin 3, paritySq X 0 a) + (∑ a : Fin 3, paritySq X 1 a)
        - ∑ _a : Fin 3, (2/3 : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [e, sum_paritySq_of_den_ne_zero X 0 h0, sum_paritySq_of_den_ne_zero X 1 h1]
  norm_num

lemma sum_cubeD_eq_zero (X : Points 8)
    (h0 : parityDen X 0 ≠ 0) (h1 : parityDen X 1 ≠ 0) :
    ∑ a : Fin 3, cubeD X a = 0 := by
  unfold cubeD
  rw [Finset.sum_sub_distrib, sum_paritySq_of_den_ne_zero X 0 h0,
    sum_paritySq_of_den_ne_zero X 1 h1]
  ring


end Sphere.Work.M574.ParityEdge
