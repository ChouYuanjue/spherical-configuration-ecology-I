import SphereTasks.Part5
import SphereWork.M574.Heron
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.InnerProductSpace.Basic

noncomputable section

open scoped BigOperators RealInnerProductSpace Topology
open Filter

namespace Sphere.Work.M574.RowDiff

open Sphere Sphere.Tasks

/-- The left endpoint of the `i`-th edge in the `a` coordinate direction. -/
def cubeEdgeL (i : Fin 4) : Fin 8 := ⟨i.val, by omega⟩

/-- The right endpoint of the `i`-th edge in the `a` coordinate direction. -/
def cubeEdgeR (a : Fin 3) (i : Fin 4) : Fin 8 :=
  ⟨4 + (i.val ^^^ (a.val + 1)) % 4, by omega⟩

lemma cubeEdgeL_lt_cubeEdgeR (a : Fin 3) (i : Fin 4) :
    (cubeEdgeL i).val < (cubeEdgeR a i).val := by
  simp [cubeEdgeL, cubeEdgeR]
  omega

lemma inner_cubeRep_edge (a : Fin 3) (i : Fin 4) :
    ⟪cubeRep (cubeEdgeL i), cubeRep (cubeEdgeR a i)⟫ = 1/3 := by
  fin_cases a <;> fin_cases i <;>
    simp [cubeRep, cubeSigns, cubeEdgeL, cubeEdgeR, PiLp.inner_apply,
      Fin.sum_univ_three, RCLike.inner_apply, xyz]
  all_goals
    have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp [h3]
    norm_num

lemma inner_decomp (Y V : Points 8) (ε : ℝ)
    (hY : ∀ i, Y i = cubeRep i + ε • V i) (i j : Fin 8) :
    ⟪Y i, Y j⟫ = ⟪cubeRep i, cubeRep j⟫ +
        ε * (⟪V i, cubeRep j⟫ + ⟪cubeRep i, V j⟫) +
        ε^2 * ⟪V i, V j⟫ := by
  rw [hY i, hY j]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial]
  ring

/-- Exact deficit formula on a cube edge for a point `Y = cubeRep + ε V`. -/
lemma edge_deficit_eq (Y V : Points 8) (ε : ℝ)
    (hY : ∀ i, Y i = cubeRep i + ε • V i) (a : Fin 3) (i : Fin 4) :
    (1/3 - ε) - ⟪Y (cubeEdgeL i), Y (cubeEdgeR a i)⟫ =
      -ε * (1 + cubeRow a V i) - ε^2 * ⟪V (cubeEdgeL i), V (cubeEdgeR a i)⟫ := by
  have hd := inner_decomp Y V ε hY (cubeEdgeL i) (cubeEdgeR a i)
  have he := inner_cubeRep_edge a i
  rw [cubeRow, edgeD, hd, he]
  simp only [cubeEdgeL, cubeEdgeR]
  ring

/-- If along a sequence `Y n = cubeRep + ε n • V n` with `ε n → 0` and
`V n → V`, the sum of the four edge deficits in direction `a` is `o(ε n)`,
then the limiting velocity has constant `a`-row (`cubeRow a V i = cubeRow a V 0`). -/
lemma cubeRow_const_of_deficit_sum_tendsto_zero
    (Y : ℕ → Points 8) (V : ℕ → Points 8) (Vlim : Points 8) (ε : ℕ → ℝ)
    (hε0 : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0))
    (hY : ∀ n i, Y n i = cubeRep i + ε n • V n i)
    (hV : ∀ i : Fin 8, Tendsto (fun n => V n i) atTop (𝓝 (Vlim i)))
    (hmax : ∀ (n : ℕ) (i j : Fin 8), i < j → ⟪Y n i, Y n j⟫ ≤ 1/3 - ε n)
    (a : Fin 3)
    (hsum : Tendsto
      (fun n => (∑ i : Fin 4,
        ((1/3 - ε n) - ⟪Y n (cubeEdgeL i), Y n (cubeEdgeR a i)⟫)) / ε n)
      atTop (𝓝 0)) :
    ∀ i : Fin 4, cubeRow a Vlim i = cubeRow a Vlim 0 := by
  -- Every single edge deficit is nonnegative and dominated by the sum.
  have hδ_nonneg : ∀ n (i : Fin 4),
      0 ≤ (1/3 - ε n) - ⟪Y n (cubeEdgeL i), Y n (cubeEdgeR a i)⟫ := by
    intro n i
    have h := hmax n (cubeEdgeL i) (cubeEdgeR a i) (cubeEdgeL_lt_cubeEdgeR a i)
    linarith
  have hδ_lim : ∀ i : Fin 4,
      Tendsto (fun n => ((1/3 - ε n) - ⟪Y n (cubeEdgeL i), Y n (cubeEdgeR a i)⟫) / ε n)
        atTop (𝓝 0) := by
    intro i
    refine squeeze_zero (fun n => div_nonneg (hδ_nonneg n i) (hε0 n).le) ?_ hsum
    intro n
    exact div_le_div_of_nonneg_right
      (Finset.single_le_sum (fun k _ => hδ_nonneg n k) (Finset.mem_univ i)) (hε0 n).le
  -- The row expression converges to its value at `Vlim`.
  have hrow : ∀ i : Fin 4,
      Tendsto (fun n => cubeRow a (V n) i) atTop (𝓝 (cubeRow a Vlim i)) := by
    intro i
    unfold cubeRow edgeD
    exact (hV (cubeEdgeL i)).inner tendsto_const_nhds |>.add
      (tendsto_const_nhds.inner (hV (cubeEdgeR a i)))
  have hinner : ∀ i : Fin 4,
      Tendsto (fun n => ⟪V n (cubeEdgeL i), V n (cubeEdgeR a i)⟫) atTop
        (𝓝 ⟪Vlim (cubeEdgeL i), Vlim (cubeEdgeR a i)⟫) := by
    intro i
    exact (hV (cubeEdgeL i)).inner (hV (cubeEdgeR a i))
  have hlimit : ∀ i : Fin 4,
      cubeRow a Vlim i = -1 := by
    intro i
    have hformula : ∀ n,
        ((1/3 - ε n) - ⟪Y n (cubeEdgeL i), Y n (cubeEdgeR a i)⟫) / ε n =
          -(1 + cubeRow a (V n) i) -
            ε n * ⟪V n (cubeEdgeL i), V n (cubeEdgeR a i)⟫ := by
      intro n
      rw [edge_deficit_eq (Y n) (V n) (ε n) (hY n) a i]
      field_simp [(hε0 n).ne']
    have hrhs : Tendsto
        (fun n => -(1 + cubeRow a (V n) i) -
          ε n * ⟪V n (cubeEdgeL i), V n (cubeEdgeR a i)⟫)
        atTop (𝓝 (-(1 + cubeRow a Vlim i) -
          0 * ⟪Vlim (cubeEdgeL i), Vlim (cubeEdgeR a i)⟫)) :=
      (((hrow i).const_add 1).neg).sub (hε.mul (hinner i))
    have hcongr : (fun n => ((1/3 - ε n) -
        ⟪Y n (cubeEdgeL i), Y n (cubeEdgeR a i)⟫) / ε n) =
        (fun n => -(1 + cubeRow a (V n) i) -
          ε n * ⟪V n (cubeEdgeL i), V n (cubeEdgeR a i)⟫) := by
      funext n; exact hformula n
    have h0 : Tendsto
        (fun n => -(1 + cubeRow a (V n) i) -
          ε n * ⟪V n (cubeEdgeL i), V n (cubeEdgeR a i)⟫)
        atTop (𝓝 0) := by
      rw [← hcongr]
      exact hδ_lim i
    have heq := tendsto_nhds_unique h0 hrhs
    have heq' : (0 : ℝ) = -(1 + cubeRow a Vlim i) := by
      simpa using heq
    linarith
  intro i
  rw [hlimit i, hlimit 0]


/-- Linear expansion of inner products around an arbitrary base configuration `P`. -/
lemma inner_decomp_around (Y P W : Points 8) (ε : ℝ)
    (hY : ∀ i, Y i = P i + ε • W i) (i j : Fin 8) :
    ⟪Y i, Y j⟫ = ⟪P i, P j⟫ +
        ε * (⟪W i, P j⟫ + ⟪P i, W j⟫) +
        ε^2 * ⟪W i, W j⟫ := by
  rw [hY i, hY j]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial]
  ring

/-- Generalized row-difference bridge: if `Y n = P n + ε n • W n`, `P n → cubeRep`,
`W n → W`, the base deficits in direction `a` are `o(ε n)`, and the total
direction-`a` deficits of `Y n` are `o(ε n)` (with `MaxLe Y n (1/3-ε n)`),
then `cubeRow a W i = 0` for every edge `i` in that direction. -/
lemma cubeRow_eq_zero_of_parity_deficit
    (P Y W : ℕ → Points 8) (Wlim : Points 8) (ε : ℕ → ℝ)
    (hε0 : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0))
    (hY : ∀ n i, Y n i = P n i + ε n • W n i)
    (hP : ∀ i : Fin 8, Tendsto (fun n => P n i) atTop (𝓝 (cubeRep i)))
    (hW : ∀ i : Fin 8, Tendsto (fun n => W n i) atTop (𝓝 (Wlim i)))
    (hmax : ∀ (n : ℕ) (i j : Fin 8), i < j → ⟪Y n i, Y n j⟫ ≤ 1/3 - ε n)
    (a : Fin 3)
    (hPbase : ∀ i : Fin 4,
      Tendsto (fun n => ((1/3 - ε n) -
        ⟪P n (cubeEdgeL i), P n (cubeEdgeR a i)⟫) / ε n) atTop (𝓝 0))
    (hsum : Tendsto
      (fun n => (∑ i : Fin 4,
        ((1/3 - ε n) - ⟪Y n (cubeEdgeL i), Y n (cubeEdgeR a i)⟫)) / ε n)
      atTop (𝓝 0)) :
    ∀ i : Fin 4, cubeRow a Wlim i = 0 := by
  have hδ_nonneg : ∀ n (i : Fin 4),
      0 ≤ (1/3 - ε n) - ⟪Y n (cubeEdgeL i), Y n (cubeEdgeR a i)⟫ := by
    intro n i
    have h := hmax n (cubeEdgeL i) (cubeEdgeR a i) (cubeEdgeL_lt_cubeEdgeR a i)
    linarith
  have hδ_lim : ∀ i : Fin 4,
      Tendsto (fun n => ((1/3 - ε n) - ⟪Y n (cubeEdgeL i), Y n (cubeEdgeR a i)⟫) / ε n)
        atTop (𝓝 0) := by
    intro i
    refine squeeze_zero (fun n => div_nonneg (hδ_nonneg n i) (hε0 n).le) ?_ hsum
    intro n
    exact div_le_div_of_nonneg_right
      (Finset.single_le_sum (fun k _ => hδ_nonneg n k) (Finset.mem_univ i)) (hε0 n).le
  -- Inner product linear terms converge to `cubeRow a Wlim i`.
  have hlin : ∀ i : Fin 4,
      Tendsto (fun n => ⟪W n (cubeEdgeL i), P n (cubeEdgeR a i)⟫ +
          ⟪P n (cubeEdgeL i), W n (cubeEdgeR a i)⟫) atTop
        (𝓝 (⟪Wlim (cubeEdgeL i), cubeRep (cubeEdgeR a i)⟫ +
          ⟪cubeRep (cubeEdgeL i), Wlim (cubeEdgeR a i)⟫)) := by
    intro i
    exact ((hW (cubeEdgeL i)).inner (hP (cubeEdgeR a i))).add
      ((hP (cubeEdgeL i)).inner (hW (cubeEdgeR a i)))
  have hquad : ∀ i : Fin 4,
      Tendsto (fun n => ⟪W n (cubeEdgeL i), W n (cubeEdgeR a i)⟫) atTop
        (𝓝 ⟪Wlim (cubeEdgeL i), Wlim (cubeEdgeR a i)⟫) := by
    intro i
    exact (hW (cubeEdgeL i)).inner (hW (cubeEdgeR a i))
  have hlimit : ∀ i : Fin 4, cubeRow a Wlim i = 0 := by
    intro i
    have hformula : ∀ n,
        ((1/3 - ε n) - ⟪Y n (cubeEdgeL i), Y n (cubeEdgeR a i)⟫) / ε n =
          ((1/3 - ε n) - ⟪P n (cubeEdgeL i), P n (cubeEdgeR a i)⟫) / ε n -
            (⟪W n (cubeEdgeL i), P n (cubeEdgeR a i)⟫ +
              ⟪P n (cubeEdgeL i), W n (cubeEdgeR a i)⟫) -
            ε n * ⟪W n (cubeEdgeL i), W n (cubeEdgeR a i)⟫ := by
      intro n
      have hd := inner_decomp_around (Y n) (P n) (W n) (ε n) (hY n)
        (cubeEdgeL i) (cubeEdgeR a i)
      rw [hd]
      field_simp [(hε0 n).ne']
      ring
    have hcongr : (fun n => ((1/3 - ε n) -
        ⟪Y n (cubeEdgeL i), Y n (cubeEdgeR a i)⟫) / ε n) =
        (fun n => ((1/3 - ε n) -
          ⟪P n (cubeEdgeL i), P n (cubeEdgeR a i)⟫) / ε n -
          (⟪W n (cubeEdgeL i), P n (cubeEdgeR a i)⟫ +
            ⟪P n (cubeEdgeL i), W n (cubeEdgeR a i)⟫) -
          ε n * ⟪W n (cubeEdgeL i), W n (cubeEdgeR a i)⟫) := by
      funext n; exact hformula n
    have h0 : Tendsto
        (fun n => ((1/3 - ε n) -
          ⟪P n (cubeEdgeL i), P n (cubeEdgeR a i)⟫) / ε n -
          (⟪W n (cubeEdgeL i), P n (cubeEdgeR a i)⟫ +
            ⟪P n (cubeEdgeL i), W n (cubeEdgeR a i)⟫) -
          ε n * ⟪W n (cubeEdgeL i), W n (cubeEdgeR a i)⟫)
        atTop (𝓝 0) := by
      rw [← hcongr]
      exact hδ_lim i
    have hrhs : Tendsto
        (fun n => ((1/3 - ε n) -
          ⟪P n (cubeEdgeL i), P n (cubeEdgeR a i)⟫) / ε n -
          (⟪W n (cubeEdgeL i), P n (cubeEdgeR a i)⟫ +
            ⟪P n (cubeEdgeL i), W n (cubeEdgeR a i)⟫) -
          ε n * ⟪W n (cubeEdgeL i), W n (cubeEdgeR a i)⟫)
        atTop (𝓝 (0 -
          (⟪Wlim (cubeEdgeL i), cubeRep (cubeEdgeR a i)⟫ +
            ⟪cubeRep (cubeEdgeL i), Wlim (cubeEdgeR a i)⟫) -
          0 * ⟪Wlim (cubeEdgeL i), Wlim (cubeEdgeR a i)⟫)) :=
      ((hPbase i).sub (hlin i)).sub (hε.mul (hquad i))
    have heq := tendsto_nhds_unique h0 hrhs
    have heq' : (0 : ℝ) = - (⟪Wlim (cubeEdgeL i), cubeRep (cubeEdgeR a i)⟫ +
        ⟪cubeRep (cubeEdgeL i), Wlim (cubeEdgeR a i)⟫) := by
      simpa using heq
    have hrowdef : cubeRow a Wlim i =
        ⟪Wlim (cubeEdgeL i), cubeRep (cubeEdgeR a i)⟫ +
          ⟪cubeRep (cubeEdgeL i), Wlim (cubeEdgeR a i)⟫ := by rfl
    have : cubeRow a Wlim i = 0 := by
      rw [hrowdef]
      linarith
    exact this
  exact hlimit

end Sphere.Work.M574.RowDiff
