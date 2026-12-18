import SphereTasks.Part5
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Filter Set
namespace Sphere.Work.M574
open Sphere Sphere.Tasks

/-- Unsigned signed-coordinate sum of one parity group (four points). -/
def parityMean (X : Points 8) (k : Fin 2) (a : Fin 3) : ℝ :=
  ∑ j : Fin 4, cubeSigns ⟨4 * k.val + j.val, by omega⟩ a * ringShift X k j a

/-- Denominator of `paritySq`. -/
def parityDen (X : Points 8) (k : Fin 2) : ℝ :=
  ∑ b : Fin 3, (parityMean X k b) ^ 2

lemma paritySq_eq (X : Points 8) (k : Fin 2) (a : Fin 3) :
    paritySq X k a = (parityMean X k a) ^ 2 / parityDen X k := rfl

lemma parityDen_nonneg (X : Points 8) (k : Fin 2) : 0 ≤ parityDen X k := by
  unfold parityDen
  positivity

lemma paritySq_nonneg (X : Points 8) (k : Fin 2) (a : Fin 3) : 0 ≤ paritySq X k a := by
  rw [paritySq_eq]
  exact div_nonneg (sq_nonneg _) (parityDen_nonneg X k)

lemma sum_paritySq (X : Points 8) (k : Fin 2) (h : parityDen X k ≠ 0) :
    ∑ a : Fin 3, paritySq X k a = 1 := by
  simp only [paritySq_eq]
  rw [← Finset.sum_div]
  exact div_self h

lemma paritySq_le_one (X : Points 8) (k : Fin 2) (a : Fin 3) : paritySq X k a ≤ 1 := by
  rw [paritySq_eq]
  by_cases h : parityDen X k = 0
  · simp [h]
  · have hpos : 0 < parityDen X k := lt_of_le_of_ne (parityDen_nonneg X k) (Ne.symm h)
    rw [div_le_one hpos]
    unfold parityDen
    exact Finset.single_le_sum (fun b _ => sq_nonneg (parityMean X k b)) (Finset.mem_univ a)

lemma sum_group_signs (k : Fin 2) (a b : Fin 3) :
    (∑ j : Fin 4, cubeSigns ⟨4 * k.val + j.val, by omega⟩ a *
      cubeSigns ⟨4 * k.val + j.val, by omega⟩ b) = if a = b then 4 else 0 := by
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    norm_num [Fin.sum_univ_four, cubeSigns]

lemma sum_group_signs_one (k : Fin 2) (a : Fin 3) :
    (∑ j : Fin 4, cubeSigns ⟨4 * k.val + j.val, by omega⟩ a) = 0 := by
  fin_cases k <;> fin_cases a <;>
    norm_num [Fin.sum_univ_four, cubeSigns]


namespace ParityAlg

lemma abs_coord_sub_le_dist (x y : E) (a : Fin 3) : |x a - y a| ≤ dist x y := by
  rw [dist_eq_norm]
  simpa using PiLp.norm_apply_le (x - y) a

lemma cubeRep_apply (i : Fin 8) (a : Fin 3) :
    cubeRep i a = (1 / Real.sqrt 3) * cubeSigns i a := by
  fin_cases a <;> simp [cubeRep, xyz]

lemma cubeSigns_sq (i : Fin 8) (a : Fin 3) : cubeSigns i a * cubeSigns i a = 1 := by
  fin_cases i <;> fin_cases a <;> norm_num [cubeSigns]

lemma cubeSigns_abs (i : Fin 8) (a : Fin 3) : |cubeSigns i a| = 1 := by
  fin_cases i <;> fin_cases a <;> norm_num [cubeSigns]

lemma one_div_sqrt_three_bounds :
    (1 / 2 : ℝ) < 1 / Real.sqrt 3 ∧ 1 / Real.sqrt 3 < 1 := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hs]
    nlinarith [Real.sqrt_nonneg 3]
  · rw [div_lt_one hs]
    nlinarith [Real.sqrt_nonneg 3]

lemma nearCube_coord_abs_lt {X : Points 8} {r : ℝ} (hr : 0 < r)
    (h : dist X cubeRep < r) (i : Fin 8) (a : Fin 3) :
    |X i a - cubeRep i a| < r := by
  have hdist : dist (X i) (cubeRep i) < r := (dist_pi_lt_iff hr).mp h i
  exact lt_of_le_of_lt (abs_coord_sub_le_dist _ _ _) hdist

lemma nearCube_signed_coord_abs_lt {X : Points 8} {r : ℝ} (hr : 0 < r)
    (h : dist X cubeRep < r) (i : Fin 8) (a : Fin 3) :
    |cubeSigns i a * X i a - 1 / Real.sqrt 3| < r := by
  have hcoord := nearCube_coord_abs_lt hr h i a
  have hsign := cubeSigns_abs i a
  have h1 : cubeSigns i a * X i a - 1 / Real.sqrt 3 =
      cubeSigns i a * (X i a - cubeRep i a) := by
    rw [cubeRep_apply]
    linear_combination (1 / Real.sqrt 3) * cubeSigns_sq i a
  rw [h1, abs_mul, hsign, one_mul]
  exact hcoord

lemma parityMean_bounds_of_nearCube {X : Points 8} {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10)
    (h : dist X cubeRep < r) (k : Fin 2) (a : Fin 3) :
    8 / 5 < parityMean X k a ∧ parityMean X k a < 22 / 5 := by
  obtain ⟨hlo, hhi⟩ := one_div_sqrt_three_bounds
  have hterm : ∀ j : Fin 4, (1 / Real.sqrt 3 - r) ≤
      cubeSigns ⟨4 * k.val + j.val, by omega⟩ a * ringShift X k j a := by
    intro j
    let i : Fin 8 := ⟨4 * k.val + j.val, by omega⟩
    have hb := nearCube_signed_coord_abs_lt hr h i a
    have hleft := (abs_lt.mp hb).1
    have hri : ringShift X k j a = X i a := rfl
    rw [hri]
    linarith
  have hupper : ∀ j : Fin 4,
      cubeSigns ⟨4 * k.val + j.val, by omega⟩ a * ringShift X k j a ≤
        (1 / Real.sqrt 3 + r) := by
    intro j
    let i : Fin 8 := ⟨4 * k.val + j.val, by omega⟩
    have hb := nearCube_signed_coord_abs_lt hr h i a
    have hrght := (abs_lt.mp hb).2
    have hri : ringShift X k j a = X i a := rfl
    rw [hri]
    linarith
  have hsumlo : (4 : ℝ) * (1 / Real.sqrt 3 - r) ≤ parityMean X k a := by
    unfold parityMean
    calc (4 : ℝ) * (1 / Real.sqrt 3 - r)
        = ∑ _j : Fin 4, (1 / Real.sqrt 3 - r) := by simp; ring
      _ ≤ ∑ j : Fin 4, cubeSigns ⟨4 * k.val + j.val, by omega⟩ a * ringShift X k j a :=
          Finset.sum_le_sum (fun j _ => hterm j)
  have hsumhi : parityMean X k a ≤ (4 : ℝ) * (1 / Real.sqrt 3 + r) := by
    unfold parityMean
    calc ∑ j : Fin 4, cubeSigns ⟨4 * k.val + j.val, by omega⟩ a * ringShift X k j a
        ≤ ∑ _j : Fin 4, (1 / Real.sqrt 3 + r) :=
          Finset.sum_le_sum (fun j _ => hupper j)
      _ = (4 : ℝ) * (1 / Real.sqrt 3 + r) := by simp; ring
  constructor <;> nlinarith

lemma parityDen_pos_of_nearCube {X : Points 8} {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10)
    (h : dist X cubeRep < r) (k : Fin 2) : 0 < parityDen X k := by
  have hb := parityMean_bounds_of_nearCube hr hr' h k 0
  have h0 : 0 < parityMean X k 0 := by linarith
  unfold parityDen
  exact Finset.sum_pos (fun b _ => sq_pos_of_pos (by
    have hb' := parityMean_bounds_of_nearCube hr hr' h k b
    linarith)) (Finset.univ_nonempty)

lemma paritySq_pos_of_nearCube {X : Points 8} {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10)
    (h : dist X cubeRep < r) (k : Fin 2) (a : Fin 3) : 0 < paritySq X k a := by
  rw [paritySq_eq]
  exact div_pos (sq_pos_of_pos (by
    have hb := parityMean_bounds_of_nearCube hr hr' h k a
    linarith)) (parityDen_pos_of_nearCube hr hr' h k)

end ParityAlg

end Sphere.Work.M574
