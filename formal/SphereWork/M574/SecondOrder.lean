import SphereTasks.Part3
import SphereTasks.Part5
import SphereAudit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Filter Set
namespace Sphere.Work.M574.M2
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

end Sphere.Work.M574.M2



noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Filter Set
namespace Sphere.Work.M574.M2
namespace ParityAlg
open Sphere Sphere.Tasks

lemma parityProjection_apply (X : Points 8) (i : Fin 8) (a : Fin 3) :
    parityProjection X i a =
      cubeSigns i a * Real.sqrt (paritySq X (if i.val < 4 then 0 else 1) a) := by
  fin_cases a <;> simp [parityProjection, xyz]

lemma ite_group_eq (k : Fin 2) (j : Fin 4) :
    (if (4 * k.val + j.val) < 4 then (0 : Fin 2) else 1) = k := by
  fin_cases k <;> fin_cases j <;> decide

lemma parityMean_parityProjection (X : Points 8) (k : Fin 2) (a : Fin 3) :
    parityMean (parityProjection X) k a = 4 * Real.sqrt (paritySq X k a) := by
  unfold parityMean
  calc ∑ j : Fin 4, cubeSigns ⟨4 * k.val + j.val, by omega⟩ a *
        ringShift (parityProjection X) k j a
      = ∑ _j : Fin 4, Real.sqrt (paritySq X k a) := by
        apply Finset.sum_congr rfl
        intro j _
        have hri : ringShift (parityProjection X) k j a =
            parityProjection X ⟨4 * k.val + j.val, by omega⟩ a := rfl
        rw [hri, parityProjection_apply]
        have hite : (if (⟨4 * k.val + j.val, by omega⟩ : Fin 8).val < 4 then
            (0 : Fin 2) else 1) = k := ite_group_eq k j
        rw [hite]
        calc cubeSigns ⟨4 * k.val + j.val, by omega⟩ a *
              (cubeSigns ⟨4 * k.val + j.val, by omega⟩ a * Real.sqrt (paritySq X k a))
            = (cubeSigns ⟨4 * k.val + j.val, by omega⟩ a *
                cubeSigns ⟨4 * k.val + j.val, by omega⟩ a) * Real.sqrt (paritySq X k a) := by
                ring
          _ = Real.sqrt (paritySq X k a) := by rw [cubeSigns_sq, one_mul]
    _ = 4 * Real.sqrt (paritySq X k a) := by simp

lemma parityDen_parityProjection (X : Points 8) (k : Fin 2) (h : parityDen X k ≠ 0) :
    parityDen (parityProjection X) k = 16 := by
  unfold parityDen
  simp only [parityMean_parityProjection]
  have hsum := sum_paritySq X k h
  calc ∑ b : Fin 3, (4 * Real.sqrt (paritySq X k b)) ^ 2
      = ∑ b : Fin 3, 16 * paritySq X k b := by
        apply Finset.sum_congr rfl
        intro b _
        rw [mul_pow, Real.sq_sqrt (paritySq_nonneg X k b)]
        ring
    _ = 16 * ∑ b : Fin 3, paritySq X k b := by rw [Finset.mul_sum]
    _ = 16 := by rw [hsum]; norm_num

lemma paritySq_parityProjection (X : Points 8) (k : Fin 2) (h : parityDen X k ≠ 0) (a : Fin 3) :
    paritySq (parityProjection X) k a = paritySq X k a := by
  rw [paritySq_eq, parityMean_parityProjection, parityDen_parityProjection X k h]
  rw [mul_pow, Real.sq_sqrt (paritySq_nonneg X k a)]
  field_simp
  ring

lemma parityProjection_idempotent (X : Points 8) (h0 : parityDen X 0 ≠ 0)
    (h1 : parityDen X 1 ≠ 0) : parityProjection (parityProjection X) = parityProjection X := by
  funext i
  apply PiLp.ext
  intro a
  rw [parityProjection_apply, parityProjection_apply]
  by_cases h : i.val < 4
  · simp only [h, ite_true]
    rw [paritySq_parityProjection X 0 h0 a]
  · simp only [h, ite_false]
    rw [paritySq_parityProjection X 1 h1 a]

lemma cubeA_parityProjection (X : Points 8) (h0 : parityDen X 0 ≠ 0)
    (h1 : parityDen X 1 ≠ 0) : cubeA (parityProjection X) = cubeA X := by
  funext a
  simp only [cubeA, paritySq_parityProjection X 0 h0 a, paritySq_parityProjection X 1 h1 a]

lemma cubeD_parityProjection (X : Points 8) (h0 : parityDen X 0 ≠ 0)
    (h1 : parityDen X 1 ≠ 0) : cubeD (parityProjection X) = cubeD X := by
  funext a
  simp only [cubeD, paritySq_parityProjection X 0 h0 a, paritySq_parityProjection X 1 h1 a]

lemma cubeSection_parityProjection (X : Points 8) : cubeSection (parityProjection X) := by
  intro a b
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_eight, parityProjection_apply, cubeSigns]

lemma centered_parityProjection (X : Points 8) : Centered (parityProjection X) := by
  apply PiLp.ext
  intro a
  change (∑ i : Fin 8, parityProjection X i a) = 0
  fin_cases a <;> simp [Fin.sum_univ_eight, parityProjection_apply, cubeSigns]

lemma norm_parityProjection_apply (X : Points 8) (h0 : parityDen X 0 ≠ 0)
    (h1 : parityDen X 1 ≠ 0) (i : Fin 8) : ‖parityProjection X i‖ = 1 := by
  have hsq : ‖parityProjection X i‖ ^ 2 = 1 := by
    have hsum : ∑ a : Fin 3, parityProjection X i a * parityProjection X i a = 1 := by
      by_cases h : i.val < 4
      · have hsum1 := sum_paritySq X 0 h0
        rw [← hsum1]
        apply Finset.sum_congr rfl
        intro a _
        rw [parityProjection_apply]
        simp only [h, ite_true]
        rw [mul_mul_mul_comm, cubeSigns_sq, one_mul, Real.mul_self_sqrt (paritySq_nonneg X 0 a)]
      · have hsum1 := sum_paritySq X 1 h1
        rw [← hsum1]
        apply Finset.sum_congr rfl
        intro a _
        rw [parityProjection_apply]
        simp only [h, ite_false]
        rw [mul_mul_mul_comm, cubeSigns_sq, one_mul, Real.mul_self_sqrt (paritySq_nonneg X 1 a)]
    calc ‖parityProjection X i‖ ^ 2 = ⟪parityProjection X i, parityProjection X i⟫ := by
          rw [real_inner_self_eq_norm_sq]
      _ = ∑ a : Fin 3, parityProjection X i a * parityProjection X i a := by
          rw [PiLp.inner_apply]
          simp only [RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
      _ = 1 := hsum
  have hnonneg : 0 ≤ ‖parityProjection X i‖ := norm_nonneg _
  nlinarith

lemma unitPoints_parityProjection (X : Points 8) (h0 : parityDen X 0 ≠ 0)
    (h1 : parityDen X 1 ≠ 0) : UnitPoints (parityProjection X) :=
  fun i => norm_parityProjection_apply X h0 h1 i

end ParityAlg
end Sphere.Work.M574.M2



noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Filter Set Sphere
namespace Sphere.Work.M574.M2
namespace ParityAlg
open Sphere.Tasks

lemma parityMean_cubeRep (k : Fin 2) (a : Fin 3) :
    parityMean cubeRep k a = 4 / Real.sqrt 3 := by
  unfold parityMean
  have hrew : ∀ j : Fin 4,
      cubeSigns ⟨4 * k.val + j.val, by omega⟩ a *
        ringShift cubeRep k j a = 1 / Real.sqrt 3 := by
    intro j
    have hri : ringShift cubeRep k j a =
        cubeRep ⟨4 * k.val + j.val, by omega⟩ a := rfl
    rw [hri, cubeRep_apply]
    have hs := cubeSigns_sq ⟨4 * k.val + j.val, by omega⟩ a
    calc cubeSigns ⟨4 * k.val + j.val, by omega⟩ a *
          ((1 / Real.sqrt 3) * cubeSigns ⟨4 * k.val + j.val, by omega⟩ a)
        = (1 / Real.sqrt 3) *
            (cubeSigns ⟨4 * k.val + j.val, by omega⟩ a *
              cubeSigns ⟨4 * k.val + j.val, by omega⟩ a) := by ring
      _ = 1 / Real.sqrt 3 := by rw [hs, mul_one]
  calc ∑ j : Fin 4, cubeSigns ⟨4 * k.val + j.val, by omega⟩ a *
        ringShift cubeRep k j a
      = ∑ _j : Fin 4, (1 / Real.sqrt 3) := by
        apply Finset.sum_congr rfl; intro j _; exact hrew j
    _ = 4 / Real.sqrt 3 := by simp; ring

lemma parityDen_cubeRep (k : Fin 2) : parityDen cubeRep k = 16 := by
  unfold parityDen
  simp only [parityMean_cubeRep]
  have hsq : (4 / Real.sqrt 3) ^ 2 = 16 / 3 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  simp only [hsq]
  norm_num

lemma paritySq_cubeRep (k : Fin 2) (a : Fin 3) : paritySq cubeRep k a = 1 / 3 := by
  rw [paritySq_eq, parityMean_cubeRep, parityDen_cubeRep]
  have hsq : (4 / Real.sqrt 3) ^ 2 = 16 / 3 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hsq]
  norm_num

lemma sqrt_one_third : Real.sqrt (1 / 3 : ℝ) = 1 / Real.sqrt 3 := by
  have hsq : (1 / Real.sqrt 3) ^ 2 = (1 / 3 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  rw [← hsq, Real.sqrt_sq (by positivity)]

lemma cubeA_cubeRep : cubeA cubeRep = 0 := by
  funext a
  simp [cubeA, paritySq_cubeRep]
  norm_num

lemma cubeD_cubeRep : cubeD cubeRep = 0 := by
  funext a
  simp [cubeD, paritySq_cubeRep]

lemma parityProjection_cubeRep : parityProjection cubeRep = cubeRep := by
  funext i
  apply PiLp.ext
  intro a
  rw [parityProjection_apply]
  by_cases h : i.val < 4
  · simp only [h, ite_true, paritySq_cubeRep, sqrt_one_third]
    rw [cubeRep_apply]
    ring
  · simp only [h, ite_false, paritySq_cubeRep, sqrt_one_third]
    rw [cubeRep_apply]
    ring

end ParityAlg
end Sphere.Work.M574.M2



noncomputable section
open scoped BigOperators RealInnerProductSpace Topology NNReal
open Filter Set Sphere
namespace Sphere.Work.M574.M2
namespace ParityAlg
open Sphere.Tasks

lemma contDiff_parityMean (k : Fin 2) (a : Fin 3) :
    ContDiff ℝ 2 (fun X : Points 8 => parityMean X k a) := by
  unfold parityMean
  apply ContDiff.sum
  intro j _
  have h1 : ContDiff ℝ 2 (fun X : Points 8 => ringShift X k j) := by
    unfold ringShift
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 => E)
      ⟨4 * k.val + j.val, by omega⟩).contDiff
  have h2 : ContDiff ℝ 2 (fun x : E => x a) :=
    contDiff_piLp_apply 2 (𝕜 := ℝ) (n := 2) (i := a)
  have hcoord : ContDiff ℝ 2 (fun X : Points 8 => ringShift X k j a) := by
    simpa only [Function.comp_def] using h2.comp h1
  exact contDiff_const.mul hcoord

lemma contDiff_parityDen (k : Fin 2) :
    ContDiff ℝ 2 (fun X : Points 8 => parityDen X k) := by
  unfold parityDen
  apply ContDiff.sum
  intro b _
  exact (contDiff_parityMean k b).pow 2

lemma contDiffAt_paritySq (X : Points 8) (k : Fin 2) (a : Fin 3)
    (h : parityDen X k ≠ 0) :
    ContDiffAt ℝ 2 (fun Y : Points 8 => paritySq Y k a) X := by
  have hnum : ContDiffAt ℝ 2 (fun Y : Points 8 => (parityMean Y k a) ^ 2) X :=
    (contDiff_parityMean k a).contDiffAt.pow 2
  have hden : ContDiffAt ℝ 2 (fun Y : Points 8 => parityDen Y k) X :=
    (contDiff_parityDen k).contDiffAt
  have hdiv : ContDiffAt ℝ 2
      (fun Y : Points 8 => (parityMean Y k a) ^ 2 / parityDen Y k) X :=
    hnum.div hden h
  simpa only [paritySq_eq] using hdiv

lemma parityDen_ne_zero_of_dist {X : Points 8} {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10)
    (h : dist X cubeRep < r) (k : Fin 2) : parityDen X k ≠ 0 :=
  ne_of_gt (parityDen_pos_of_nearCube hr hr' h k)

lemma contDiffAt_sqrt_paritySq {X : Points 8} {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10)
    (hdist : dist X cubeRep < r) (k : Fin 2) (a : Fin 3) :
    ContDiffAt ℝ 2 (fun Y : Points 8 => Real.sqrt (paritySq Y k a)) X := by
  have hden : parityDen X k ≠ 0 := parityDen_ne_zero_of_dist hr hr' hdist k
  have hpos : paritySq X k a ≠ 0 :=
    ne_of_gt (paritySq_pos_of_nearCube hr hr' hdist k a)
  exact (contDiffAt_paritySq X k a hden).sqrt hpos

lemma contDiffAt_parityProjection {X : Points 8} {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10)
    (hdist : dist X cubeRep < r) : ContDiffAt ℝ 2 parityProjection X := by
  rw [contDiffAt_pi]
  intro i
  rw [contDiffAt_piLp]
  intro a
  let k : Fin 2 := if i.val < 4 then 0 else 1
  have hfun : (fun Y : Points 8 => parityProjection Y i a) =
      fun Y => cubeSigns i a * Real.sqrt (paritySq Y k a) := by
    funext Y
    rw [parityProjection_apply]
  rw [hfun]
  exact contDiffAt_const.mul (contDiffAt_sqrt_paritySq hr hr' hdist k a)

lemma contDiffOn_parityProjection :
    ContDiffOn ℝ 2 parityProjection (Metric.ball cubeRep (1 / 10)) := by
  intro X hX
  have hdist : dist X cubeRep < 1 / 10 := by simpa [Metric.mem_ball] using hX
  exact (contDiffAt_parityProjection (by norm_num) le_rfl hdist).contDiffWithinAt

lemma contDiffOn_paritySq_component (k : Fin 2) (a : Fin 3) :
    ContDiffOn ℝ 2 (fun X : Points 8 => paritySq X k a) (Metric.ball cubeRep (1 / 10)) := by
  intro X hX
  have hdist : dist X cubeRep < 1 / 10 := by simpa [Metric.mem_ball] using hX
  have hden := parityDen_ne_zero_of_dist (X:=X) (r:=1/10) (by norm_num) le_rfl hdist k
  exact (contDiffAt_paritySq X k a hden).contDiffWithinAt

lemma contDiffOn_cubeA : ContDiffOn ℝ 2 cubeA (Metric.ball cubeRep (1 / 10)) := by
  rw [contDiffOn_pi]
  intro a
  have h0 := contDiffOn_paritySq_component 0 a
  have h1 := contDiffOn_paritySq_component 1 a
  have hc : ContDiffOn ℝ 2 (fun _ : Points 8 => (2 / 3 : ℝ)) (Metric.ball cubeRep (1 / 10)) :=
    contDiffOn_const
  simpa [cubeA] using (h0.add h1).sub hc

lemma contDiffOn_cubeD : ContDiffOn ℝ 2 cubeD (Metric.ball cubeRep (1 / 10)) := by
  rw [contDiffOn_pi]
  intro a
  have h0 := contDiffOn_paritySq_component 0 a
  have h1 := contDiffOn_paritySq_component 1 a
  simpa [cubeD] using h0.sub h1

lemma closedBall_subset_ball :
    Metric.closedBall cubeRep (1 / 20 : ℝ) ⊆ Metric.ball cubeRep (1 / 10) := by
  intro X hX
  rw [Metric.mem_closedBall] at hX
  rw [Metric.mem_ball]
  linarith

lemma exists_lipschitzOnWith_parityProjection :
    ∃ K : ℝ≥0, LipschitzOnWith K parityProjection (Metric.closedBall cubeRep (1 / 20)) := by
  have hcd : ContDiffOn ℝ 2 parityProjection (Metric.closedBall cubeRep (1 / 20)) :=
    contDiffOn_parityProjection.mono closedBall_subset_ball
  obtain ⟨K, hK⟩ := ContDiffOn.exists_lipschitzOnWith (f := parityProjection)
    (s := Metric.closedBall cubeRep (1 / 20)) hcd (by norm_num)
    (convex_closedBall _ _) (isCompact_closedBall _ _)
  exact ⟨K, hK⟩

lemma exists_lipschitzOnWith_paritySq_component (k : Fin 2) (a : Fin 3) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun X : Points 8 => paritySq X k a)
      (Metric.closedBall cubeRep (1 / 20)) := by
  have hcd : ContDiffOn ℝ 2 (fun X : Points 8 => paritySq X k a)
      (Metric.closedBall cubeRep (1 / 20)) :=
    (contDiffOn_paritySq_component k a).mono closedBall_subset_ball
  exact ContDiffOn.exists_lipschitzOnWith (f := fun X : Points 8 => paritySq X k a)
    (s := Metric.closedBall cubeRep (1 / 20)) hcd (by norm_num)
    (convex_closedBall _ _) (isCompact_closedBall _ _)

lemma exists_lipschitzOnWith_cubeA :
    ∃ K : ℝ≥0, LipschitzOnWith K cubeA (Metric.closedBall cubeRep (1 / 20)) := by
  have hcd : ContDiffOn ℝ 2 cubeA (Metric.closedBall cubeRep (1 / 20)) :=
    contDiffOn_cubeA.mono closedBall_subset_ball
  exact ContDiffOn.exists_lipschitzOnWith (f := cubeA)
    (s := Metric.closedBall cubeRep (1 / 20)) hcd (by norm_num)
    (convex_closedBall _ _) (isCompact_closedBall _ _)

lemma exists_lipschitzOnWith_cubeD :
    ∃ K : ℝ≥0, LipschitzOnWith K cubeD (Metric.closedBall cubeRep (1 / 20)) := by
  have hcd : ContDiffOn ℝ 2 cubeD (Metric.closedBall cubeRep (1 / 20)) :=
    contDiffOn_cubeD.mono closedBall_subset_ball
  exact ContDiffOn.exists_lipschitzOnWith (f := cubeD)
    (s := Metric.closedBall cubeRep (1 / 20)) hcd (by norm_num)
    (convex_closedBall _ _) (isCompact_closedBall _ _)

end ParityAlg
end Sphere.Work.M574.M2



noncomputable section
open scoped BigOperators RealInnerProductSpace Topology NNReal
open Filter Set Sphere
namespace Sphere.Work.M574.M2
namespace ParityAlg
open Sphere.Tasks

lemma norm_sq_eq_sum_coord (x : E) : ‖x‖ ^ 2 = ∑ a : Fin 3, (x a) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  ring

lemma sq_abs_eq (x : ℝ) : x ^ 2 = |x| ^ 2 := by
  rw [sq_abs]

lemma paritySq_zero_eq (X : Points 8) (a : Fin 3) :
    paritySq X 0 a = 1 / 3 + (cubeA X a + cubeD X a) / 2 := by
  simp only [cubeA, cubeD]
  ring

lemma paritySq_one_eq (X : Points 8) (a : Fin 3) :
    paritySq X 1 a = 1 / 3 + (cubeA X a - cubeD X a) / 2 := by
  simp only [cubeA, cubeD]
  ring

lemma abs_sqrt_sub_one_div_sqrt_three_le (p : ℝ) (hp : 0 ≤ p) :
    |Real.sqrt p - 1 / Real.sqrt 3| ≤ Real.sqrt 3 * |p - 1 / 3| := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsp : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
  have hden : 0 < Real.sqrt p + 1 / Real.sqrt 3 := by positivity
  have hmul : (Real.sqrt p - 1 / Real.sqrt 3) *
      (Real.sqrt p + 1 / Real.sqrt 3) = p - 1 / 3 := by
    calc (Real.sqrt p - 1 / Real.sqrt 3) * (Real.sqrt p + 1 / Real.sqrt 3)
        = (Real.sqrt p) ^ 2 - (1 / Real.sqrt 3) ^ 2 := by ring
      _ = p - 1 / 3 := by
          rw [Real.sq_sqrt hp, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hprod : |Real.sqrt p - 1 / Real.sqrt 3| * (1 / Real.sqrt 3) ≤ |p - 1 / 3| := by
    rw [← hmul, abs_mul, abs_of_pos hden]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    linarith
  calc |Real.sqrt p - 1 / Real.sqrt 3|
      = Real.sqrt 3 * (|Real.sqrt p - 1 / Real.sqrt 3| * (1 / Real.sqrt 3)) := by
        field_simp [hs.ne']
    _ ≤ Real.sqrt 3 * |p - 1 / 3| := mul_le_mul_of_nonneg_left hprod hs.le

lemma abs_paritySq_sub_one_third_le (X : Points 8) (k : Fin 2) (a : Fin 3) :
    |paritySq X k a - 1 / 3| ≤ ‖cubeA X‖ + ‖cubeD X‖ := by
  have hA : |cubeA X a| ≤ ‖cubeA X‖ := norm_le_pi_norm (cubeA X) a
  have hD : |cubeD X a| ≤ ‖cubeD X‖ := norm_le_pi_norm (cubeD X) a
  have hS : 0 ≤ ‖cubeA X‖ + ‖cubeD X‖ := by positivity
  fin_cases k
  · have hp : paritySq X 0 a - 1 / 3 = (cubeA X a + cubeD X a) / 2 := by
      rw [paritySq_zero_eq]; ring
    have habs : |cubeA X a + cubeD X a| ≤ |cubeA X a| + |cubeD X a| := abs_add_le _ _
    calc |paritySq X 0 a - 1 / 3| = |cubeA X a + cubeD X a| / 2 := by
          rw [hp, abs_div]; norm_num
      _ ≤ (|cubeA X a| + |cubeD X a|) / 2 := by linarith
      _ ≤ (‖cubeA X‖ + ‖cubeD X‖) / 2 := by linarith
      _ ≤ ‖cubeA X‖ + ‖cubeD X‖ := by linarith
  · have hp : paritySq X 1 a - 1 / 3 = (cubeA X a - cubeD X a) / 2 := by
      rw [paritySq_one_eq]; ring
    have habs : |cubeA X a - cubeD X a| ≤ |cubeA X a| + |cubeD X a| := by
      have h := abs_add_le (cubeA X a) (-cubeD X a)
      simpa [sub_eq_add_neg, abs_neg] using h
    calc |paritySq X 1 a - 1 / 3| = |cubeA X a - cubeD X a| / 2 := by
          rw [hp, abs_div]; norm_num
      _ ≤ (|cubeA X a| + |cubeD X a|) / 2 := by linarith
      _ ≤ (‖cubeA X‖ + ‖cubeD X‖) / 2 := by linarith
      _ ≤ ‖cubeA X‖ + ‖cubeD X‖ := by linarith

lemma dist_parityProjection_cubeRep_le (X : Points 8) :
    dist (parityProjection X) cubeRep ≤ 3 * (‖cubeA X‖ + ‖cubeD X‖) := by
  set S : ℝ := ‖cubeA X‖ + ‖cubeD X‖ with hS
  have hSnonneg : 0 ≤ S := by rw [hS]; positivity
  rw [dist_pi_le_iff (by positivity : 0 ≤ 3 * S)]
  intro i
  rw [dist_eq_norm]
  have hsq : ‖parityProjection X i - cubeRep i‖ ^ 2 ≤ (3 * S) ^ 2 := by
    rw [norm_sq_eq_sum_coord]
    calc ∑ a : Fin 3, ((parityProjection X i - cubeRep i) a) ^ 2
        ≤ ∑ _a : Fin 3, 3 * S ^ 2 := by
          apply Finset.sum_le_sum
          intro a _
          have hbound := abs_paritySq_sub_one_third_le X (if i.val < 4 then 0 else 1) a
          have hsqrt := abs_sqrt_sub_one_div_sqrt_three_le
            (paritySq X (if i.val < 4 then 0 else 1) a)
            (paritySq_nonneg X (if i.val < 4 then 0 else 1) a)
          have hcoord : parityProjection X i a - cubeRep i a =
              cubeSigns i a * (Real.sqrt (paritySq X (if i.val < 4 then 0 else 1) a) -
                1 / Real.sqrt 3) := by
            rw [parityProjection_apply, cubeRep_apply]
            ring
          have habs : |parityProjection X i a - cubeRep i a| =
              |Real.sqrt (paritySq X (if i.val < 4 then 0 else 1) a) -
                1 / Real.sqrt 3| := by
            rw [hcoord, abs_mul, cubeSigns_abs, one_mul]
          have hle : |parityProjection X i a - cubeRep i a| ≤ Real.sqrt 3 * S := by
            rw [habs]
            calc |Real.sqrt (paritySq X (if i.val < 4 then 0 else 1) a) - 1 / Real.sqrt 3|
                ≤ Real.sqrt 3 * |paritySq X (if i.val < 4 then 0 else 1) a - 1 / 3| := hsqrt
              _ ≤ Real.sqrt 3 * S := by
                  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg 3)
                  simpa [hS] using hbound
          have hx : ((parityProjection X i - cubeRep i) a) ^ 2 =
              |parityProjection X i a - cubeRep i a| ^ 2 := by
            rw [show (parityProjection X i - cubeRep i) a =
              parityProjection X i a - cubeRep i a by rfl]
            rw [sq_abs]
          rw [hx]
          have hsqle : |parityProjection X i a - cubeRep i a| ^ 2 ≤
              (Real.sqrt 3 * S) ^ 2 := by
            have h1 : 0 ≤ |parityProjection X i a - cubeRep i a| := abs_nonneg _
            have h2 : 0 ≤ Real.sqrt 3 * S := by positivity
            exact (sq_le_sq).mpr (by rw [abs_of_nonneg h1, abs_of_nonneg h2]; exact hle)
          calc |parityProjection X i a - cubeRep i a| ^ 2
              ≤ (Real.sqrt 3 * S) ^ 2 := hsqle
            _ = 3 * S ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (by norm_num)]
      _ = (3 * S) ^ 2 := by norm_num [Fin.sum_univ_three]; ring
  have h3S : 0 ≤ 3 * S := by positivity
  have hnorm_nonneg : 0 ≤ ‖parityProjection X i - cubeRep i‖ := norm_nonneg _
  have habs := (sq_le_sq).mp hsq
  rw [abs_of_nonneg hnorm_nonneg, abs_of_nonneg h3S] at habs
  exact habs

lemma dist_cubeRep_le (X : Points 8) :
    dist X cubeRep ≤ dist X (parityProjection X) + 3 * (‖cubeA X‖ + ‖cubeD X‖) := by
  calc dist X cubeRep ≤ dist X (parityProjection X) + dist (parityProjection X) cubeRep :=
        dist_triangle _ _ _
    _ ≤ dist X (parityProjection X) + 3 * (‖cubeA X‖ + ‖cubeD X‖) := by
        gcongr
        exact dist_parityProjection_cubeRep_le X

lemma exists_cubeA_norm_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X : Points 8,
      dist X cubeRep ≤ 1 / 20 → ‖cubeA X‖ ≤ K * dist X cubeRep := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_cubeA
  refine ⟨(K : ℝ), K.coe_nonneg, ?_⟩
  intro X hX
  have hX' : X ∈ Metric.closedBall cubeRep (1 / 20) := by
    rw [Metric.mem_closedBall]; exact hX
  have hc : cubeRep ∈ Metric.closedBall cubeRep (1 / 20) := by
    rw [Metric.mem_closedBall]; simp
  have h := hK.dist_le_mul X hX' cubeRep hc
  rw [cubeA_cubeRep, dist_zero_right] at h
  exact h

lemma exists_cubeD_norm_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X : Points 8,
      dist X cubeRep ≤ 1 / 20 → ‖cubeD X‖ ≤ K * dist X cubeRep := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_cubeD
  refine ⟨(K : ℝ), K.coe_nonneg, ?_⟩
  intro X hX
  have hX' : X ∈ Metric.closedBall cubeRep (1 / 20) := by
    rw [Metric.mem_closedBall]; exact hX
  have hc : cubeRep ∈ Metric.closedBall cubeRep (1 / 20) := by
    rw [Metric.mem_closedBall]; simp
  have h := hK.dist_le_mul X hX' cubeRep hc
  rw [cubeD_cubeRep, dist_zero_right] at h
  exact h

lemma exists_dist_parityProjection_cubeRep_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X : Points 8,
      dist X cubeRep ≤ 1 / 20 →
        dist (parityProjection X) cubeRep ≤ K * dist X cubeRep := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_parityProjection
  refine ⟨(K : ℝ), K.coe_nonneg, ?_⟩
  intro X hX
  have hX' : X ∈ Metric.closedBall cubeRep (1 / 20) := by
    rw [Metric.mem_closedBall]; exact hX
  have hc : cubeRep ∈ Metric.closedBall cubeRep (1 / 20) := by
    rw [Metric.mem_closedBall]; simp
  have h := hK.dist_le_mul X hX' cubeRep hc
  rwa [parityProjection_cubeRep] at h

lemma exists_upper_coord_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : Points 8, dist X cubeRep ≤ 1 / 20 →
      ‖cubeA X‖ + ‖cubeD X‖ + dist X (parityProjection X) ≤ C * dist X cubeRep := by
  obtain ⟨KA, hKA0, hKA⟩ := exists_cubeA_norm_le
  obtain ⟨KD, hKD0, hKD⟩ := exists_cubeD_norm_le
  obtain ⟨KP, hKP0, hKP⟩ := exists_dist_parityProjection_cubeRep_le
  refine ⟨KA + KD + KP + 1, by linarith, ?_⟩
  intro X hX
  have hA := hKA X hX
  have hD := hKD X hX
  have hP := hKP X hX
  have hPX : dist X (parityProjection X) ≤
      dist X cubeRep + dist (parityProjection X) cubeRep := by
    calc dist X (parityProjection X) ≤ dist X cubeRep + dist cubeRep (parityProjection X) :=
          dist_triangle _ _ _
      _ = dist X cubeRep + dist (parityProjection X) cubeRep := by
          rw [dist_comm cubeRep (parityProjection X)]
  nlinarith [hA, hD, hP, hPX, dist_nonneg (x := X) (y := cubeRep)]

lemma coord_comparable :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ X : Points 8, dist X cubeRep ≤ 1 / 20 →
      (1 / 3) * dist X cubeRep ≤
          ‖cubeA X‖ + ‖cubeD X‖ + dist X (parityProjection X) ∧
        ‖cubeA X‖ + ‖cubeD X‖ + dist X (parityProjection X) ≤ C * dist X cubeRep := by
  obtain ⟨C, hC0, hC⟩ := exists_upper_coord_le
  refine ⟨max C 1, le_max_right _ _, ?_⟩
  intro X hX
  constructor
  · have hlow := dist_cubeRep_le (X := X)
    have hlow2 : dist X cubeRep ≤
        3 * (‖cubeA X‖ + ‖cubeD X‖ + dist X (parityProjection X)) := by
      nlinarith [hlow, dist_nonneg (x := X) (y := parityProjection X)]
    nlinarith
  · have h := hC X hX
    have hle : C * dist X cubeRep ≤ max C 1 * dist X cubeRep :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (dist_nonneg)
    linarith

end ParityAlg
end Sphere.Work.M574.M2



noncomputable section
open scoped BigOperators RealInnerProductSpace Topology NNReal
open Filter Set Sphere
namespace Sphere.Work.M574.M2
namespace ParityAlg
open Sphere.Tasks

lemma sqrt_paritySq_eq_div {X : Points 8} {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10)
    (h : dist X cubeRep < r) (k : Fin 2) (a : Fin 3) :
    Real.sqrt (paritySq X k a) = parityMean X k a / Real.sqrt (parityDen X k) := by
  have hmean := parityMean_bounds_of_nearCube hr hr' h k a
  have hmean_pos : 0 < parityMean X k a := by linarith
  have hden_pos := parityDen_pos_of_nearCube hr hr' h k
  have hsq : (parityMean X k a / Real.sqrt (parityDen X k)) ^ 2 = paritySq X k a := by
    rw [div_pow, Real.sq_sqrt (le_of_lt hden_pos), paritySq_eq]
  rw [← hsq, Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]

lemma paritySq_lower_of_nearCube {X : Points 8} {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10)
    (h : dist X cubeRep < r) (k : Fin 2) (a : Fin 3) :
    (1 / 25 : ℝ) ≤ paritySq X k a := by
  have hb := parityMean_bounds_of_nearCube hr hr' h k a
  have hmean_pos : 0 < parityMean X k a := by linarith
  have hden_pos := parityDen_pos_of_nearCube hr hr' h k
  have hm_low : (8 / 5 : ℝ) ^ 2 ≤ (parityMean X k a) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [hb.1]) 2
  have hden_ub : parityDen X k ≤ 3 * (22 / 5 : ℝ) ^ 2 := by
    unfold parityDen
    calc ∑ b : Fin 3, (parityMean X k b) ^ 2
        ≤ ∑ _b : Fin 3, (22 / 5 : ℝ) ^ 2 := by
          apply Finset.sum_le_sum
          intro b _
          have hbb := parityMean_bounds_of_nearCube hr hr' h k b
          have hbpos : 0 < parityMean X k b := by linarith [hbb.1]
          exact pow_le_pow_left₀ (le_of_lt hbpos) (le_of_lt hbb.2) 2
      _ = 3 * (22 / 5 : ℝ) ^ 2 := by norm_num
  rw [paritySq_eq, le_div_iff₀ hden_pos]
  nlinarith

lemma paritySq_upper_of_nearCube {X : Points 8} {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10)
    (h : dist X cubeRep < r) (k : Fin 2) (a : Fin 3) :
    paritySq X k a ≤ 23 / 25 := by
  have hden_pos := parityDen_pos_of_nearCube hr hr' h k
  have hsum := sum_paritySq X k (ne_of_gt hden_pos)
  have hsum' : paritySq X k a + ∑ b ∈ Finset.univ.erase a, paritySq X k b = 1 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ a), hsum]
  have hcard : (Finset.univ.erase a).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a)]
    simp
  have hlow_other : (2 / 25 : ℝ) ≤ ∑ b ∈ Finset.univ.erase a, paritySq X k b := by
    calc (2 / 25 : ℝ) = ∑ _b ∈ Finset.univ.erase a, (1 / 25 : ℝ) := by
          rw [Finset.sum_const, hcard]
          norm_num
      _ ≤ ∑ b ∈ Finset.univ.erase a, paritySq X k b := by
          apply Finset.sum_le_sum
          intro b _
          exact paritySq_lower_of_nearCube hr hr' h k b
  linarith

lemma paritySq_bounds_of_nearCube {X : Points 8} {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10)
    (h : dist X cubeRep < r) (k : Fin 2) (a : Fin 3) :
    (1 / 25 : ℝ) ≤ paritySq X k a ∧ paritySq X k a ≤ 23 / 25 :=
  ⟨paritySq_lower_of_nearCube hr hr' h k a, paritySq_upper_of_nearCube hr hr' h k a⟩

lemma exists_nearCube_parityProjection :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : Points 8) (r : ℝ), 0 < r → r ≤ 1 / 20 →
      dist X cubeRep < r → nearCube (parityProjection X) (C * r) := by
  obtain ⟨K, hK0, hK⟩ := exists_dist_parityProjection_cubeRep_le
  refine ⟨K + 1, by linarith, ?_⟩
  intro X r hr0 hr hdist
  have hle20 : dist X cubeRep ≤ 1 / 20 := le_of_lt (lt_of_lt_of_le hdist hr)
  have hP := hK X hle20
  have hlt : dist (parityProjection X) cubeRep < (K + 1) * r := by
    by_cases hKzero : K = 0
    · rw [hKzero] at hP ⊢
      have hnon : 0 ≤ dist (parityProjection X) cubeRep := dist_nonneg
      have hzero : dist (parityProjection X) cubeRep = 0 := le_antisymm (by simpa using hP) hnon
      rw [hzero]
      nlinarith [hr0]
    · have hKpos : 0 < K := lt_of_le_of_ne hK0 (Ne.symm hKzero)
      have h1 : K * dist X cubeRep < K * r := mul_lt_mul_of_pos_left hdist hKpos
      have h2 : K * r < (K + 1) * r := by nlinarith [hr0]
      linarith
  exact ⟨cubeSection_parityProjection X, hlt⟩

end ParityAlg
end Sphere.Work.M574.M2



noncomputable section
open scoped BigOperators RealInnerProductSpace Topology NNReal
open Filter Set Sphere
namespace Sphere.Work.M574.M2
namespace ParityAlg
open Sphere.Tasks

/-- Independent scaling of the two parity groups. -/
def parityScale (lam : Fin 2 → ℝ) (X : Points 8) : Points 8 :=
  fun i => lam (if i.val < 4 then 0 else 1) • X i

lemma parityMean_parityScale (lam : Fin 2 → ℝ) (X : Points 8) (k : Fin 2) (a : Fin 3) :
    parityMean (parityScale lam X) k a = lam k * parityMean X k a := by
  unfold parityMean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hri : ringShift (parityScale lam X) k j a = lam k * ringShift X k j a := by
    simp only [ringShift, parityScale, ite_group_eq, PiLp.smul_apply, smul_eq_mul]
  rw [hri]
  ring

lemma paritySq_parityScale (lam : Fin 2 → ℝ) (X : Points 8) (hlam : ∀ k, lam k ≠ 0)
    (k : Fin 2) (a : Fin 3) :
    paritySq (parityScale lam X) k a = paritySq X k a := by
  rw [paritySq_eq, paritySq_eq]
  simp only [parityDen, parityMean_parityScale, mul_pow]
  have hlamk : (lam k) ^ 2 ≠ 0 := pow_ne_zero 2 (hlam k)
  have hden : (∑ b : Fin 3, (lam k) ^ 2 * (parityMean X k b) ^ 2) =
      (lam k) ^ 2 * ∑ b : Fin 3, (parityMean X k b) ^ 2 := by
    rw [Finset.mul_sum]
  rw [hden]
  rw [mul_div_mul_left _ _ hlamk]

lemma parityProjection_parityScale (lam : Fin 2 → ℝ) (X : Points 8)
    (hlam : ∀ k, lam k ≠ 0) :
    parityProjection (parityScale lam X) = parityProjection X := by
  funext i
  apply PiLp.ext
  intro a
  rw [parityProjection_apply, parityProjection_apply]
  by_cases h : i.val < 4
  · simp only [h, ite_true, paritySq_parityScale lam X hlam 0 a]
  · simp only [h, ite_false, paritySq_parityScale lam X hlam 1 a]

lemma cubeA_parityScale (lam : Fin 2 → ℝ) (X : Points 8) (hlam : ∀ k, lam k ≠ 0) :
    cubeA (parityScale lam X) = cubeA X := by
  funext a
  simp only [cubeA, paritySq_parityScale lam X hlam 0 a, paritySq_parityScale lam X hlam 1 a]

lemma cubeD_parityScale (lam : Fin 2 → ℝ) (X : Points 8) (hlam : ∀ k, lam k ≠ 0) :
    cubeD (parityScale lam X) = cubeD X := by
  funext a
  simp only [cubeD, paritySq_parityScale lam X hlam 0 a, paritySq_parityScale lam X hlam 1 a]

end ParityAlg
end Sphere.Work.M574.M2



noncomputable section
open scoped BigOperators RealInnerProductSpace Topology NNReal
open Filter Set Sphere
namespace Sphere.Work.M574.M2
namespace ParityAlg
open Sphere.Tasks

lemma nearCube_parityProjection_package {Y : Points 8} {delta : ℝ} (hdelta0 : 0 < delta)
    (hdelta : delta ≤ 1 / 20) (hY : nearCube Y delta) :
    ∃ C : ℝ, 0 < C ∧
      nearCube (parityProjection Y) (C * delta) ∧
      UnitPoints (parityProjection Y) ∧
      Centered (parityProjection Y) ∧
      cubeA (parityProjection Y) = cubeA Y ∧
      cubeD (parityProjection Y) = cubeD Y ∧
      dist Y (parityProjection Y) ≤ C * delta := by
  have hdist : dist Y cubeRep < delta := hY.2
  have hdist20 : dist Y cubeRep ≤ 1 / 20 := le_of_lt (lt_of_lt_of_le hdist hdelta)
  have hden0 : parityDen Y 0 ≠ 0 :=
    parityDen_ne_zero_of_dist (r := 1 / 10) (by norm_num) le_rfl
      (lt_of_lt_of_le hdist (by linarith)) 0
  have hden1 : parityDen Y 1 ≠ 0 :=
    parityDen_ne_zero_of_dist (r := 1 / 10) (by norm_num) le_rfl
      (lt_of_lt_of_le hdist (by linarith)) 1
  obtain ⟨C1, hC1pos, hC1⟩ := exists_nearCube_parityProjection
  obtain ⟨K, hK0, hK⟩ := exists_dist_parityProjection_cubeRep_le
  refine ⟨max C1 (K + 1), lt_of_lt_of_le hC1pos (le_max_left _ _), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := hC1 Y delta hdelta0 hdelta hdist
    refine ⟨h1.1, ?_⟩
    have hle : C1 * delta ≤ max C1 (K + 1) * delta :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hdelta0.le
    exact lt_of_lt_of_le h1.2 hle
  · exact unitPoints_parityProjection Y hden0 hden1
  · exact centered_parityProjection Y
  · exact cubeA_parityProjection Y hden0 hden1
  · exact cubeD_parityProjection Y hden0 hden1
  · have hP := hK Y hdist20
    have htri : dist Y (parityProjection Y) ≤
        dist Y cubeRep + dist (parityProjection Y) cubeRep := by
      calc dist Y (parityProjection Y)
          ≤ dist Y cubeRep + dist cubeRep (parityProjection Y) := dist_triangle _ _ _
        _ = dist Y cubeRep + dist (parityProjection Y) cubeRep := by
            rw [dist_comm cubeRep (parityProjection Y)]
    have hbound : dist Y (parityProjection Y) ≤ (K + 1) * delta := by
      nlinarith [htri, hP, hdist, hK0]
    exact le_trans hbound (mul_le_mul_of_nonneg_right (le_max_right _ _) hdelta0.le)

end ParityAlg
end Sphere.Work.M574.M2


/-!
# Second-order expansion of the frame error near the cube

These lemmas provide the quantitative second-order comparison used in M574:
the diagonal entries of `vFrame` of a near-cube configuration differ from
`4 * (paritySq 0 + paritySq 1)` by a term quadratic in the distance to
`parityProjection`, and consequently the energy upper bound from `M569`
forces both `∑ (cubeA / ε)^2 = 6 + o(1)` and vanishing of the off-diagonal
frame entries to higher order.
-/

noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Filter Set Sphere
namespace Sphere.Work.M574.M2
open Sphere.Tasks

lemma parityProjection_coord_sq (Y : Points 8) (k : Fin 2) (j : Fin 4) (a : Fin 3) :
    (ringShift (parityProjection Y) k j a) ^ 2 = paritySq Y k a := by
  have hidx : (⟨4 * k.val + j.val, by omega⟩ : Fin 8).val < 4 ↔ k = 0 := by
    fin_cases k <;> fin_cases j <;> decide
  have hite : (if (⟨4 * k.val + j.val, by omega⟩ : Fin 8).val < 4 then (0 : Fin 2) else 1) = k :=
    ParityAlg.ite_group_eq k j
  unfold ringShift
  rw [ParityAlg.parityProjection_apply]
  have h1 : (if (⟨4 * k.val + j.val, by omega⟩ : Fin 8).val < 4 then (0 : Fin 2) else 1) = k := hite
  rw [h1]
  rw [mul_pow, sq, ParityAlg.cubeSigns_sq, one_mul]
  exact Real.sq_sqrt (paritySq_nonneg Y k a)

lemma sum_group_parityProjection_sq (Y : Points 8) (k : Fin 2) (a : Fin 3) :
    (∑ j : Fin 4, (ringShift (parityProjection Y) k j a) ^ 2) = 4 * paritySq Y k a := by
  simp only [parityProjection_coord_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

lemma sum_split_eight (f : Fin 8 → ℝ) :
    (∑ i : Fin 8, f i) = (∑ j : Fin 4, f ⟨j.val, by omega⟩) +
      (∑ j : Fin 4, f ⟨4 + j.val, by omega⟩) := by
  rw [Fin.sum_univ_eight, Fin.sum_univ_four, Fin.sum_univ_four]
  norm_num
  ring

lemma vFrame_parityProjection_diag (Y : Points 8) (a : Fin 3) :
    vFrame (parityProjection Y) a a = 8 / 3 + 4 * cubeA Y a := by
  unfold vFrame
  simp only [Matrix.of_apply]
  rw [sum_split_eight (fun i => parityProjection Y i a * parityProjection Y i a)]
  have h0 : (∑ j : Fin 4, parityProjection Y ⟨j.val, by omega⟩ a * parityProjection Y ⟨j.val, by omega⟩ a)
      = 4 * paritySq Y 0 a := by
    simpa [ringShift, sq] using sum_group_parityProjection_sq Y 0 a
  have h1 : (∑ j : Fin 4, parityProjection Y ⟨4 + j.val, by omega⟩ a * parityProjection Y ⟨4 + j.val, by omega⟩ a)
      = 4 * paritySq Y 1 a := by
    have := sum_group_parityProjection_sq Y 1 a
    simpa [ringShift, sq] using this
  rw [h0, h1]
  unfold cubeA
  ring

lemma parityProjection_ringShift_apply (Y : Points 8) (k : Fin 2) (j : Fin 4) (a : Fin 3) :
    ringShift (parityProjection Y) k j a =
      cubeSigns ⟨4 * k.val + j.val, by omega⟩ a * Real.sqrt (paritySq Y k a) := by
  unfold ringShift
  rw [ParityAlg.parityProjection_apply, ParityAlg.ite_group_eq]

lemma sum_group_cross (Y : Points 8) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10)
    (hdist : dist Y cubeRep < r) (hY : UnitPoints Y)
    (k : Fin 2) (a : Fin 3) :
    (∑ j : Fin 4, ringShift (parityProjection Y) k j a *
        (ringShift Y k j a - ringShift (parityProjection Y) k j a))
      = -(1 / 2) * paritySq Y k a *
        (∑ j : Fin 4, ‖ringShift Y k j - ringShift (parityProjection Y) k j‖ ^ 2) := by
  classical
  set Z : Points 8 := parityProjection Y with hZdef
  set W : Fin 8 → E := fun i => Y i - Z i with hWdef
  have hden0 : parityDen Y 0 ≠ 0 := ParityAlg.parityDen_ne_zero_of_dist hr hr' hdist 0
  have hden1 : parityDen Y 1 ≠ 0 := ParityAlg.parityDen_ne_zero_of_dist hr hr' hdist 1
  have hunitZ : UnitPoints Z := ParityAlg.unitPoints_parityProjection Y hden0 hden1
  have hRpos : 0 < Real.sqrt (parityDen Y k) := Real.sqrt_pos.mpr
    (ParityAlg.parityDen_pos_of_nearCube hr hr' hdist k)
  have hRsq : (Real.sqrt (parityDen Y k)) ^ 2 = parityDen Y k :=
    Real.sq_sqrt (parityDen_nonneg Y k)
  have hsqrt (b : Fin 3) : Real.sqrt (paritySq Y k b) =
      parityMean Y k b / Real.sqrt (parityDen Y k) :=
    ParityAlg.sqrt_paritySq_eq_div hr hr' hdist k b
  -- inner product identity from unit norms
  have hinner_j : ∀ j : Fin 4,
      ⟪Z ⟨4 * k.val + j.val, by omega⟩, W ⟨4 * k.val + j.val, by omega⟩⟫ =
        - ‖W ⟨4 * k.val + j.val, by omega⟩‖ ^ 2 / 2 := by
    intro j
    let i : Fin 8 := ⟨4 * k.val + j.val, by omega⟩
    have hsum : Z i + W i = Y i := by
      simp [W]
    have hn := norm_add_sq_real (Z i) (W i)
    rw [hsum, hY i, hunitZ i] at hn
    linarith
  -- rewrite cross inner products as coordinate sums
  have hinner_eq : ∀ j : Fin 4,
      ⟪Z ⟨4 * k.val + j.val, by omega⟩, W ⟨4 * k.val + j.val, by omega⟩⟫ =
        ∑ b : Fin 3, Z ⟨4 * k.val + j.val, by omega⟩ b *
          W ⟨4 * k.val + j.val, by omega⟩ b := by
    intro j
    rw [PiLp.inner_apply]
    simp [RCLike.inner_apply, mul_comm]
  have hsum_coord : (∑ b : Fin 3, ∑ j : Fin 4,
        Z ⟨4 * k.val + j.val, by omega⟩ b * W ⟨4 * k.val + j.val, by omega⟩ b)
      = -(1 / 2) * (∑ j : Fin 4,
        ‖W ⟨4 * k.val + j.val, by omega⟩‖ ^ 2) := by
    calc (∑ b : Fin 3, ∑ j : Fin 4,
          Z ⟨4 * k.val + j.val, by omega⟩ b * W ⟨4 * k.val + j.val, by omega⟩ b)
        = ∑ j : Fin 4, ∑ b : Fin 3,
            Z ⟨4 * k.val + j.val, by omega⟩ b * W ⟨4 * k.val + j.val, by omega⟩ b :=
          Finset.sum_comm
      _ = ∑ j : Fin 4, ⟪Z ⟨4 * k.val + j.val, by omega⟩, W ⟨4 * k.val + j.val, by omega⟩⟫ := by
          apply Finset.sum_congr rfl; intro j _; rw [hinner_eq j]
      _ = ∑ j : Fin 4, - ‖W ⟨4 * k.val + j.val, by omega⟩‖ ^ 2 / 2 := by
          apply Finset.sum_congr rfl; intro j _; rw [hinner_j j]
      _ = -(1 / 2) * (∑ j : Fin 4, ‖W ⟨4 * k.val + j.val, by omega⟩‖ ^ 2) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
  -- coordinate of the projection
  have hZcoord : ∀ (j : Fin 4) (b : Fin 3),
      Z ⟨4 * k.val + j.val, by omega⟩ b =
        cubeSigns ⟨4 * k.val + j.val, by omega⟩ b *
          (parityMean Y k b / Real.sqrt (parityDen Y k)) := by
    intro j b
    have h := parityProjection_ringShift_apply Y k j b
    rw [hsqrt b] at h
    simpa [Z, hZdef, ringShift] using h
  -- direct coordinate computation
  have hdirect : ∀ b : Fin 3,
      (∑ j : Fin 4, Z ⟨4 * k.val + j.val, by omega⟩ b *
          W ⟨4 * k.val + j.val, by omega⟩ b)
        = (parityMean Y k b / Real.sqrt (parityDen Y k)) * parityMean Y k b
          - 4 * (parityMean Y k b / Real.sqrt (parityDen Y k)) ^ 2 := by
    intro b
    have hsplit : (∑ j : Fin 4, Z ⟨4 * k.val + j.val, by omega⟩ b *
          W ⟨4 * k.val + j.val, by omega⟩ b)
        = (∑ j : Fin 4,
            (cubeSigns ⟨4 * k.val + j.val, by omega⟩ b *
                (parityMean Y k b / Real.sqrt (parityDen Y k))) *
              ringShift Y k j b)
          - ∑ j : Fin 4,
              (cubeSigns ⟨4 * k.val + j.val, by omega⟩ b *
                (parityMean Y k b / Real.sqrt (parityDen Y k))) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [W, hWdef, ringShift, Pi.sub_apply, PiLp.sub_apply, hZcoord j b]
      ring
    rw [hsplit]
    have hfac : (∑ j : Fin 4,
          (cubeSigns ⟨4 * k.val + j.val, by omega⟩ b *
              (parityMean Y k b / Real.sqrt (parityDen Y k))) *
            ringShift Y k j b)
        = (parityMean Y k b / Real.sqrt (parityDen Y k)) *
            (∑ j : Fin 4,
              cubeSigns ⟨4 * k.val + j.val, by omega⟩ b * ringShift Y k j b) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    have hsqsum : (∑ j : Fin 4,
          (cubeSigns ⟨4 * k.val + j.val, by omega⟩ b *
            (parityMean Y k b / Real.sqrt (parityDen Y k))) ^ 2)
        = 4 * (parityMean Y k b / Real.sqrt (parityDen Y k)) ^ 2 := by
      have hterm : ∀ j : Fin 4,
          (cubeSigns ⟨4 * k.val + j.val, by omega⟩ b *
            (parityMean Y k b / Real.sqrt (parityDen Y k))) ^ 2
            = (parityMean Y k b / Real.sqrt (parityDen Y k)) ^ 2 := by
        intro j
        rw [mul_pow, sq, ParityAlg.cubeSigns_sq, one_mul]
      rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      norm_num
    rw [hfac, hsqsum]
    have hmean : (∑ j : Fin 4,
        cubeSigns ⟨4 * k.val + j.val, by omega⟩ b * ringShift Y k j b) =
        parityMean Y k b := rfl
    rw [hmean]
  -- sum over coordinates equals R - 4
  have hsum_R : (∑ b : Fin 3, ((parityMean Y k b / Real.sqrt (parityDen Y k)) *
        parityMean Y k b - 4 * (parityMean Y k b / Real.sqrt (parityDen Y k)) ^ 2))
      = Real.sqrt (parityDen Y k) - 4 := by
    have hmu : (∑ b : Fin 3, (parityMean Y k b) ^ 2) = (Real.sqrt (parityDen Y k)) ^ 2 := by
      rw [hRsq]; rfl
    have hRne : Real.sqrt (parityDen Y k) ≠ 0 := ne_of_gt hRpos
    have hrew : ∀ b : Fin 3,
        (parityMean Y k b / Real.sqrt (parityDen Y k)) * parityMean Y k b -
          4 * (parityMean Y k b / Real.sqrt (parityDen Y k)) ^ 2 =
        (parityMean Y k b) ^ 2 / Real.sqrt (parityDen Y k) -
          4 * ((parityMean Y k b) ^ 2 / (Real.sqrt (parityDen Y k)) ^ 2) := by
      intro b; field_simp
    rw [Finset.sum_congr rfl (fun b _ => hrew b), Finset.sum_sub_distrib]
    have hsum1 : (∑ b : Fin 3, (parityMean Y k b) ^ 2 / Real.sqrt (parityDen Y k))
        = (∑ b : Fin 3, (parityMean Y k b) ^ 2) / Real.sqrt (parityDen Y k) :=
      (Finset.sum_div _ _ _).symm
    have hsum2 : (∑ b : Fin 3, 4 * ((parityMean Y k b) ^ 2 / (Real.sqrt (parityDen Y k)) ^ 2))
        = 4 * ((∑ b : Fin 3, (parityMean Y k b) ^ 2) / (Real.sqrt (parityDen Y k)) ^ 2) := by
      rw [← Finset.mul_sum, Finset.sum_div]
    rw [hsum1, hsum2, hmu]
    field_simp [hRne]
  have hRsub : Real.sqrt (parityDen Y k) - 4 =
      -(1 / 2) * (∑ j : Fin 4, ‖W ⟨4 * k.val + j.val, by omega⟩‖ ^ 2) := by
    rw [← hsum_R, ← hsum_coord]
    apply Finset.sum_congr rfl
    intro b _
    rw [hdirect b]
  -- final substitution for fixed a
  calc (∑ j : Fin 4, ringShift Z k j a * (ringShift Y k j a - ringShift Z k j a))
      = ∑ j : Fin 4, Z ⟨4 * k.val + j.val, by omega⟩ a *
          W ⟨4 * k.val + j.val, by omega⟩ a := by
        apply Finset.sum_congr rfl
        intro j _
        simp [Z, W, hZdef, hWdef, ringShift]
    _ = (parityMean Y k a / Real.sqrt (parityDen Y k)) * parityMean Y k a
          - 4 * (parityMean Y k a / Real.sqrt (parityDen Y k)) ^ 2 := hdirect a
    _ = paritySq Y k a * (Real.sqrt (parityDen Y k) - 4) := by
        have hrew : (parityMean Y k a / Real.sqrt (parityDen Y k)) * parityMean Y k a
            - 4 * (parityMean Y k a / Real.sqrt (parityDen Y k)) ^ 2
            = ((parityMean Y k a) ^ 2 / (Real.sqrt (parityDen Y k)) ^ 2) *
                (Real.sqrt (parityDen Y k) - 4) := by
          field_simp
        rw [hrew, paritySq_eq, hRsq]
    _ = paritySq Y k a * (-(1 / 2) *
          (∑ j : Fin 4, ‖W ⟨4 * k.val + j.val, by omega⟩‖ ^ 2)) := by rw [hRsub]
    _ = -(1 / 2) * paritySq Y k a *
          (∑ j : Fin 4, ‖ringShift Y k j - ringShift Z k j‖ ^ 2) := by
        have hW : ∀ j : Fin 4, W ⟨4 * k.val + j.val, by omega⟩ =
            ringShift Y k j - ringShift Z k j := by
          intro j; simp [W, hWdef, ringShift]
        simp only [hW]
        ring

lemma vFrame_diag_eq (Y : Points 8) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10)
    (hdist : dist Y cubeRep < r) (hY : UnitPoints Y) (a : Fin 3) :
    vFrame Y a a - (8 / 3 + 4 * cubeA Y a)
      = (∑ i : Fin 8, (Y i a - parityProjection Y i a) ^ 2)
        - ∑ k : Fin 2, paritySq Y k a *
            (∑ j : Fin 4, ‖ringShift Y k j - ringShift (parityProjection Y) k j‖ ^ 2) := by
  classical
  set Z : Points 8 := parityProjection Y with hZdef
  set W : Fin 8 → E := fun i => Y i - Z i with hWdef
  have hZdiag : vFrame Z a a = 8 / 3 + 4 * cubeA Y a := by
    simpa [Z, hZdef] using vFrame_parityProjection_diag Y a
  have hexpand : vFrame Y a a = vFrame Z a a + 2 * (∑ i : Fin 8, Z i a * W i a)
      + ∑ i : Fin 8, (W i a) ^ 2 := by
    unfold vFrame
    simp only [Matrix.of_apply]
    have hfun : ∀ i : Fin 8, Y i a * Y i a =
        Z i a * Z i a + 2 * (Z i a * W i a) + (W i a) ^ 2 := by
      intro i
      have hi : Z i + W i = Y i := by simp [W]
      have hc := congrArg (fun x : E => x a) hi
      simp only [PiLp.add_apply] at hc
      rw [← hc]
      ring
    rw [Finset.sum_congr rfl (fun i _ => hfun i)]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcross : (∑ i : Fin 8, Z i a * W i a)
      = -(1 / 2) * (∑ k : Fin 2, paritySq Y k a *
          (∑ j : Fin 4, ‖ringShift Y k j - ringShift Z k j‖ ^ 2)) := by
    rw [sum_split_eight (fun i => Z i a * W i a)]
    have h0 : (∑ j : Fin 4, Z ⟨j.val, by omega⟩ a * W ⟨j.val, by omega⟩ a)
        = ∑ j : Fin 4, ringShift Z 0 j a * (ringShift Y 0 j a - ringShift Z 0 j a) := by
      apply Finset.sum_congr rfl
      intro j _
      simp [W, ringShift]
    have h1 : (∑ j : Fin 4, Z ⟨4 + j.val, by omega⟩ a * W ⟨4 + j.val, by omega⟩ a)
        = ∑ j : Fin 4, ringShift Z 1 j a * (ringShift Y 1 j a - ringShift Z 1 j a) := by
      apply Finset.sum_congr rfl
      intro j _
      simp [W, ringShift]
    rw [h0, h1, sum_group_cross Y hr hr' hdist hY 0 a, sum_group_cross Y hr hr' hdist hY 1 a,
      Fin.sum_univ_two]
    have hZ0 : ringShift (parityProjection Y) 0 = ringShift Z 0 := rfl
    have hZ1 : ringShift (parityProjection Y) 1 = ringShift Z 1 := rfl
    simp only [hZ0, hZ1]
    ring
  rw [hexpand, hZdiag, hcross]
  have hsq : (∑ i : Fin 8, (W i a) ^ 2) =
      (∑ i : Fin 8, (Y i a) ^ 2) - 2 * (∑ i : Fin 8, (Y i a) * (Z i a)) +
        (∑ i : Fin 8, (Z i a) ^ 2) := by
    have hpt : ∀ i : Fin 8, (W i a) ^ 2 =
        (Y i a) ^ 2 - 2 * ((Y i a) * (Z i a)) + (Z i a) ^ 2 := by
      intro i
      simp only [W, PiLp.sub_apply]
      ring
    rw [Finset.sum_congr rfl (fun i _ => hpt i)]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsq' : (∑ i : Fin 8, (Y i a - Z i a) ^ 2) =
      (∑ i : Fin 8, (Y i a) ^ 2) - 2 * (∑ i : Fin 8, (Y i a) * (Z i a)) +
        (∑ i : Fin 8, (Z i a) ^ 2) := by
    have hpt : ∀ i : Fin 8, (Y i a - Z i a) ^ 2 =
        (Y i a) ^ 2 - 2 * ((Y i a) * (Z i a)) + (Z i a) ^ 2 := by
      intro i; ring
    rw [Finset.sum_congr rfl (fun i _ => hpt i)]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsq, hsq']
  ring

lemma sq_coord_le_norm_sq (x : E) (a : Fin 3) : (x a) ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [ParityAlg.norm_sq_eq_sum_coord x]
  exact Finset.single_le_sum (fun b _ => sq_nonneg (x b)) (Finset.mem_univ a)

lemma sum_group_norm_sq_split (W : Fin 8 → E) :
    (∑ k : Fin 2, ∑ j : Fin 4, ‖ringShift W k j‖ ^ 2) = ∑ i : Fin 8, ‖W i‖ ^ 2 := by
  have h := sum_split_eight (fun i => ‖W i‖ ^ 2)
  have h0 : (∑ j : Fin 4, ‖W ⟨j.val, by omega⟩‖ ^ 2) =
      ∑ j : Fin 4, ‖ringShift W 0 j‖ ^ 2 := by
    apply Finset.sum_congr rfl; intro j _; simp [ringShift]
  have h1 : (∑ j : Fin 4, ‖W ⟨4 + j.val, by omega⟩‖ ^ 2) =
      ∑ j : Fin 4, ‖ringShift W 1 j‖ ^ 2 := by
    apply Finset.sum_congr rfl; intro j _; simp [ringShift]
  rw [Fin.sum_univ_two]
  rw [← h0, ← h1, ← h]

lemma abs_vFrame_diag_sub_le (Y : Points 8) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10)
    (hdist : dist Y cubeRep < r) (hY : UnitPoints Y) (a : Fin 3) :
    |vFrame Y a a - (8 / 3 + 4 * cubeA Y a)| ≤
      2 * (∑ i : Fin 8, ‖Y i - parityProjection Y i‖ ^ 2) := by
  classical
  set W : Fin 8 → E := fun i => Y i - parityProjection Y i with hWdef
  have hD : (∑ k : Fin 2, ∑ j : Fin 4, ‖ringShift W k j‖ ^ 2) = ∑ i : Fin 8, ‖W i‖ ^ 2 :=
    sum_group_norm_sq_split W
  have hA : (∑ i : Fin 8, (W i a) ^ 2) ≤ ∑ i : Fin 8, ‖W i‖ ^ 2 :=
    Finset.sum_le_sum (fun i _ => sq_coord_le_norm_sq (W i) a)
  have hAnonneg : 0 ≤ ∑ i : Fin 8, (W i a) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hBnonneg : 0 ≤ ∑ k : Fin 2, paritySq Y k a *
      (∑ j : Fin 4, ‖ringShift W k j‖ ^ 2) := by
    apply Finset.sum_nonneg
    intro k _
    exact mul_nonneg (paritySq_nonneg Y k a) (Finset.sum_nonneg (fun j _ => sq_nonneg _))
  have hBle : (∑ k : Fin 2, paritySq Y k a *
      (∑ j : Fin 4, ‖ringShift W k j‖ ^ 2)) ≤ ∑ k : Fin 2, ∑ j : Fin 4, ‖ringShift W k j‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro k _
    have hle1 : paritySq Y k a ≤ 1 := paritySq_le_one Y k a
    have hsum : 0 ≤ ∑ j : Fin 4, ‖ringShift W k j‖ ^ 2 :=
      Finset.sum_nonneg (fun j _ => sq_nonneg _)
    calc paritySq Y k a * (∑ j : Fin 4, ‖ringShift W k j‖ ^ 2)
        ≤ 1 * (∑ j : Fin 4, ‖ringShift W k j‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hle1 hsum
      _ = ∑ j : Fin 4, ‖ringShift W k j‖ ^ 2 := one_mul _
  have hmain := vFrame_diag_eq Y hr hr' hdist hY a
  rw [hmain]
  have hWcoord : (∑ i : Fin 8, (Y i a - parityProjection Y i a) ^ 2) =
      ∑ i : Fin 8, (W i a) ^ 2 := by
    apply Finset.sum_congr rfl; intro i _
    simp only [W, PiLp.sub_apply]
  have hWnorm : (∑ k : Fin 2, paritySq Y k a *
        (∑ j : Fin 4, ‖ringShift Y k j - ringShift (parityProjection Y) k j‖ ^ 2)) =
      ∑ k : Fin 2, paritySq Y k a * (∑ j : Fin 4, ‖ringShift W k j‖ ^ 2) := by
    apply Finset.sum_congr rfl; intro k _
    apply congrArg (fun x : ℝ => paritySq Y k a * x)
    apply Finset.sum_congr rfl; intro j _
    simp only [W, ringShift, PiLp.sub_apply]
  rw [hWcoord, hWnorm]
  have hAB : |(∑ i : Fin 8, (W i a) ^ 2) -
      ∑ k : Fin 2, paritySq Y k a * (∑ j : Fin 4, ‖ringShift W k j‖ ^ 2)| ≤
      (∑ i : Fin 8, (W i a) ^ 2) +
        ∑ k : Fin 2, paritySq Y k a * (∑ j : Fin 4, ‖ringShift W k j‖ ^ 2) := by
    rw [abs_le]
    constructor <;> linarith [hAnonneg, hBnonneg]
  calc |(∑ i : Fin 8, (W i a) ^ 2) -
        ∑ k : Fin 2, paritySq Y k a * (∑ j : Fin 4, ‖ringShift W k j‖ ^ 2)|
      ≤ (∑ i : Fin 8, (W i a) ^ 2) +
          ∑ k : Fin 2, paritySq Y k a * (∑ j : Fin 4, ‖ringShift W k j‖ ^ 2) := hAB
    _ ≤ (∑ k : Fin 2, ∑ j : Fin 4, ‖ringShift W k j‖ ^ 2) +
          (∑ k : Fin 2, ∑ j : Fin 4, ‖ringShift W k j‖ ^ 2) := by
        apply add_le_add
        · rw [hD]; exact hA
        · exact hBle
    _ = 2 * (∑ i : Fin 8, ‖W i‖ ^ 2) := by rw [hD]; ring
    _ = 2 * (∑ i : Fin 8, ‖Y i - parityProjection Y i‖ ^ 2) := rfl

/-- Off-diagonal part of the frame error, as a sum of squares of `vFrame` entries. -/
def offDiagSq (Y : Points 8) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3, if a = b then 0 else (vFrame Y a b) ^ 2

lemma frameError_eq_diag_add_offdiag (Y : Points 8) :
    frameError Y = (∑ a : Fin 3, (vFrame Y a a - 8 / 3) ^ 2) + offDiagSq Y := by
  unfold frameError offDiagSq vFrame
  simp only [Matrix.of_apply]
  have hinner : ∀ a : Fin 3,
      (∑ b : Fin 3, ((∑ i, Y i a * Y i b) - (if a = b then (8 : ℝ) / 3 else 0)) ^ 2)
      = ((∑ i, Y i a * Y i a) - 8 / 3) ^ 2 +
        ∑ b : Fin 3, if a = b then 0 else (∑ i, Y i a * Y i b) ^ 2 := by
    intro a
    have hrhs : (∑ b : Fin 3, if a = b then 0 else (∑ i, Y i a * Y i b) ^ 2)
        = ∑ b ∈ Finset.univ.erase a, (∑ i, Y i a * Y i b) ^ 2 := by
      nth_rewrite 1 [← Finset.sum_erase_add (s := Finset.univ)
        (f := fun b => if a = b then 0 else (∑ i, Y i a * Y i b) ^ 2)
        (a := a) (Finset.mem_univ a)]
      have h0 : (if a = a then (0 : ℝ) else (∑ i, Y i a * Y i a) ^ 2) = 0 := by simp
      rw [h0, add_zero]
      apply Finset.sum_congr rfl
      intro b hb
      have hne : a ≠ b := Ne.symm (Finset.mem_erase.mp hb).1
      simp [hne]
    rw [hrhs, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have hdiag : ((∑ i, Y i a * Y i a) - (if a = a then (8 : ℝ) / 3 else 0)) ^ 2 =
        ((∑ i, Y i a * Y i a) - 8 / 3) ^ 2 := by simp
    rw [hdiag]
    congr 1
    apply Finset.sum_congr rfl
    intro b hb
    have hne : a ≠ b := Ne.symm (Finset.mem_erase.mp hb).1
    simp [hne]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  exact hinner a

/-- The diagonal entries of `vFrame` differ from `8/3 + 4 cubeA` by a quantity
bounded by twice the squared distance to the parity projection. -/
lemma abs_diag_error_le (Y : Points 8) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10)
    (hdist : dist Y cubeRep < r) (hY : UnitPoints Y) (a : Fin 3) :
    |vFrame Y a a - (8 / 3 + 4 * cubeA Y a)| ≤
      2 * (∑ i : Fin 8, ‖Y i - parityProjection Y i‖ ^ 2) :=
  abs_vFrame_diag_sub_le Y hr hr' hdist hY a

/-- Quantitative second-order comparison of `frameError` with `8 ∑ cubeA²` and the
off-diagonal frame entries. -/
lemma frameError_second_order (Y : Points 8) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10)
    (hdist : dist Y cubeRep < r) (hY : UnitPoints Y) :
    |frameError Y / 2 - (8 * (∑ a : Fin 3, (cubeA Y a) ^ 2) + (1 / 2) * offDiagSq Y)| ≤
      24 * ‖cubeA Y‖ * (∑ i : Fin 8, ‖Y i - parityProjection Y i‖ ^ 2) +
        6 * (∑ i : Fin 8, ‖Y i - parityProjection Y i‖ ^ 2) ^ 2 := by
  classical
  set D2 : ℝ := ∑ i : Fin 8, ‖Y i - parityProjection Y i‖ ^ 2 with hD2def
  have hD2nonneg : 0 ≤ D2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  set E : Fin 3 → ℝ := fun a => vFrame Y a a - (8 / 3 + 4 * cubeA Y a) with hEdef
  have hE : ∀ a : Fin 3, |E a| ≤ 2 * D2 := by
    intro a
    exact abs_diag_error_le Y hr hr' hdist hY a
  set A : Fin 3 → ℝ := fun a => cubeA Y a with hAdef
  have hAnorm : ∀ a : Fin 3, |A a| ≤ ‖cubeA Y‖ := by
    intro a
    exact norm_le_pi_norm (cubeA Y) a
  have hframe := frameError_eq_diag_add_offdiag Y
  have hdiag : (∑ a : Fin 3, (vFrame Y a a - 8 / 3) ^ 2) =
      16 * (∑ a : Fin 3, (A a) ^ 2) + ∑ a : Fin 3, (8 * A a * E a + (E a) ^ 2) := by
    have hpt : ∀ a : Fin 3, (vFrame Y a a - 8 / 3) ^ 2 =
        16 * (A a) ^ 2 + (8 * A a * E a + (E a) ^ 2) := by
      intro a
      simp only [hEdef, hAdef]
      ring
    rw [Finset.sum_congr rfl (fun a _ => hpt a)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hrew : frameError Y / 2 - (8 * (∑ a : Fin 3, (cubeA Y a) ^ 2) + (1 / 2) * offDiagSq Y)
      = (1 / 2) * (∑ a : Fin 3, (8 * A a * E a + (E a) ^ 2)) := by
    rw [hframe, hdiag]
    simp only [hAdef]
    ring
  rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hsum_abs : |∑ a : Fin 3, (8 * A a * E a + (E a) ^ 2)|
      ≤ ∑ a : Fin 3, |8 * A a * E a + (E a) ^ 2| := Finset.abs_sum_le_sum_abs _ _
  have hterm (a : Fin 3) : |8 * A a * E a + (E a) ^ 2| ≤
      16 * ‖cubeA Y‖ * D2 + 4 * D2 ^ 2 := by
    have h1 : |8 * A a * E a + (E a) ^ 2| ≤ 8 * |A a| * |E a| + |E a| ^ 2 := by
      have := abs_add_le (8 * A a * E a) ((E a) ^ 2)
      simpa [abs_mul, abs_pow, mul_assoc] using this
    have hAabs := hAnorm a
    have hEabs := hE a
    have hEA : 8 * |A a| * |E a| ≤ 8 * ‖cubeA Y‖ * (2 * D2) := by
      have h1 : 0 ≤ |A a| := abs_nonneg _
      have h2 : |A a| ≤ ‖cubeA Y‖ := hAabs
      have h3 : 0 ≤ |E a| := abs_nonneg _
      have h4 : |E a| ≤ 2 * D2 := hEabs
      nlinarith [mul_nonneg h1 h3, norm_nonneg (cubeA Y), hD2nonneg]
    have hE2 : |E a| ^ 2 ≤ (2 * D2) ^ 2 := by
      have := hEabs
      have hpos : 0 ≤ 2 * D2 := by linarith
      nlinarith [sq_abs (E a), abs_nonneg (E a), hD2nonneg]
    nlinarith [h1, hEA, hE2, hD2nonneg, norm_nonneg (cubeA Y)]
  have hsum_le : (∑ a : Fin 3, |8 * A a * E a + (E a) ^ 2|)
      ≤ ∑ _a : Fin 3, (16 * ‖cubeA Y‖ * D2 + 4 * D2 ^ 2) :=
    Finset.sum_le_sum (fun a _ => hterm a)
  have hsum_le3 : (∑ a : Fin 3, |8 * A a * E a + (E a) ^ 2|)
      ≤ 3 * (16 * ‖cubeA Y‖ * D2 + 4 * D2 ^ 2) := by
    calc (∑ a : Fin 3, |8 * A a * E a + (E a) ^ 2|)
        ≤ ∑ _a : Fin 3, (16 * ‖cubeA Y‖ * D2 + 4 * D2 ^ 2) := hsum_le
      _ = 3 * (16 * ‖cubeA Y‖ * D2 + 4 * D2 ^ 2) := by simp; ring
  calc (1 / 2) * |∑ a : Fin 3, (8 * A a * E a + (E a) ^ 2)|
      ≤ (1 / 2) * ∑ a : Fin 3, |8 * A a * E a + (E a) ^ 2| := by gcongr
    _ ≤ (1 / 2) * (3 * (16 * ‖cubeA Y‖ * D2 + 4 * D2 ^ 2)) := by gcongr
    _ = 24 * ‖cubeA Y‖ * D2 + 6 * D2 ^ 2 := by ring


lemma inner_eq_sum3' (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [RCLike.inner_apply]
  ring

lemma sum_comm4 (f : Fin 8 → Fin 8 → Fin 3 → Fin 3 → ℝ) :
    (∑ i, ∑ j, ∑ a, ∑ b, f i j a b) = ∑ a, ∑ b, ∑ i, ∑ j, f i j a b := by
  calc (∑ i, ∑ j, ∑ a, ∑ b, f i j a b)
      = ∑ i, ∑ a, ∑ j, ∑ b, f i j a b := by
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_comm]
    _ = ∑ a, ∑ i, ∑ j, ∑ b, f i j a b := Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ b, ∑ j, f i j a b := by
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_comm]
    _ = ∑ a, ∑ b, ∑ i, ∑ j, f i j a b := by
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_comm]

lemma sum_ordered_inner_sq (X : Points 8) :
    (∑ i : Fin 8, ∑ j : Fin 8, ⟪X i, X j⟫ ^ 2)
      = ∑ a : Fin 3, ∑ b : Fin 3, (vFrame X a b) ^ 2 := by
  unfold vFrame
  simp only [Matrix.of_apply]
  calc (∑ i : Fin 8, ∑ j : Fin 8, ⟪X i, X j⟫ ^ 2)
      = ∑ i, ∑ j, ∑ a : Fin 3, ∑ b : Fin 3,
          (X i a * X j a) * (X i b * X j b) := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        have hsqexp : ⟪X i, X j⟫ ^ 2 =
            ∑ a : Fin 3, ∑ b : Fin 3, (X i a * X j a) * (X i b * X j b) := by
          rw [sq, inner_eq_sum3']
          simp only [Fin.sum_univ_three]
          ring
        rw [hsqexp]
    _ = ∑ a : Fin 3, ∑ b : Fin 3, ∑ i : Fin 8, ∑ j : Fin 8,
          (X i a * X j a) * (X i b * X j b) := sum_comm4 _
    _ = ∑ a : Fin 3, ∑ b : Fin 3, (∑ i : Fin 8, X i a * X i b) ^ 2 := by
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        rw [sq, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        ring

lemma double_energy_sq (X : Points 8) :
    moment X 2 + moment X 2 = ∑ i : Fin 8, ∑ j : Fin 8,
      if i = j then (0 : ℝ) else ⟪X i, X j⟫ ^ 2 := by
  unfold moment Energy dot
  have alt : (∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j => i < j), ⟪X i, X j⟫ ^ 2)
      = ∑ i : Fin 8, ∑ j : Fin 8,
          if j < i then ⟪X i, X j⟫ ^ 2 else 0 := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [real_inner_comm (X j) (X i)]
  conv => lhs; lhs; rw [alt]
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rcases lt_trichotomy i j with h | rfl | h
  · have h1 : ¬ j < i := not_lt.mpr h.le
    simp [h, h.ne, h1]
  · simp
  · have h1 : ¬ i < j := not_lt.mpr h.le
    simp [h, h.ne', h1]

lemma moment_two_eq (X : Points 8) (hX : UnitPoints X) :
    moment X 2 = 20 / 3 + frameError X / 2 := by
  have hts := sum_ordered_inner_sq X
  have hframe : frameError X = (∑ a : Fin 3, ∑ b : Fin 3, (vFrame X a b) ^ 2) - 64 / 3 := by
    unfold frameError vFrame
    simp only [Matrix.of_apply, Nat.cast_ofNat]
    have hexp (a b : Fin 3) :
        ((∑ i : Fin 8, X i a * X i b) - (if a = b then (8 : ℝ) / 3 else 0)) ^ 2 =
        (∑ i : Fin 8, X i a * X i b) ^ 2 -
          2 * (if a = b then (8 : ℝ) / 3 else 0) * (∑ i : Fin 8, X i a * X i b) +
          (if a = b then (8 : ℝ) / 3 else 0) ^ 2 := by ring
    have hexp_sum : (∑ a : Fin 3, ∑ b : Fin 3,
        ((∑ i : Fin 8, X i a * X i b) - (if a = b then (8 : ℝ) / 3 else 0)) ^ 2) =
        ∑ a : Fin 3, ∑ b : Fin 3,
          ((∑ i : Fin 8, X i a * X i b) ^ 2 -
            2 * (if a = b then (8 : ℝ) / 3 else 0) * (∑ i : Fin 8, X i a * X i b) +
            (if a = b then (8 : ℝ) / 3 else 0) ^ 2) := by
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      exact hexp a b
    rw [hexp_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have htrace : (∑ a : Fin 3, ∑ i : Fin 8, X i a * X i a) = 8 := by
      rw [Finset.sum_comm]
      have h1 (i : Fin 8) : (∑ a : Fin 3, X i a * X i a) = 1 := by
        have hsq : (∑ a : Fin 3, X i a * X i a) = ∑ a : Fin 3, (X i a) ^ 2 := by
          apply Finset.sum_congr rfl; intro a _; ring
        rw [hsq, ← ParityAlg.norm_sq_eq_sum_coord (X i), hX i]
        norm_num
      simp [h1]
    have hcross : (∑ a : Fin 3, ∑ b : Fin 3,
          2 * (if a = b then (8 : ℝ) / 3 else 0) *
            (∑ i : Fin 8, X i a * X i b)) = 128 / 3 := by
      have hrow (a : Fin 3) : (∑ b : Fin 3,
          2 * (if a = b then (8 : ℝ) / 3 else 0) *
            (∑ i : Fin 8, X i a * X i b)) =
          2 * ((8 : ℝ) / 3) * (∑ i : Fin 8, X i a * X i a) := by
        simp
      simp_rw [hrow, ← Finset.mul_sum, htrace]
      ring
    have hconst : (∑ a : Fin 3, ∑ b : Fin 3,
          (if a = b then (8 : ℝ) / 3 else 0) ^ 2) = 64 / 3 := by
      simp
      ring
    rw [hcross, hconst]
    ring
  have hm := double_energy_sq X
  have hdiag : (∑ i : Fin 8, ⟪X i, X i⟫ ^ 2) = 8 := by
    have h1 (i : Fin 8) : ⟪X i, X i⟫ ^ 2 = 1 := by
      rw [real_inner_self_eq_norm_sq, hX i]
      norm_num
    calc (∑ i : Fin 8, ⟪X i, X i⟫ ^ 2) = ∑ _i : Fin 8, (1 : ℝ) := by
          apply Finset.sum_congr rfl; intro i _; exact h1 i
      _ = 8 := by simp
  have hsum : (∑ i : Fin 8, ∑ j : Fin 8, ⟪X i, X j⟫ ^ 2) =
      (∑ i : Fin 8, ∑ j : Fin 8, if i = j then (0 : ℝ) else ⟪X i, X j⟫ ^ 2) + 8 := by
    have hrow (i : Fin 8) :
        (∑ j : Fin 8, ⟪X i, X j⟫ ^ 2) =
          (∑ j : Fin 8, if i = j then (0 : ℝ) else ⟪X i, X j⟫ ^ 2) + ⟪X i, X i⟫ ^ 2 := by
      have h1 : (∑ j : Fin 8, if i = j then (0 : ℝ) else ⟪X i, X j⟫ ^ 2)
          = ∑ j ∈ Finset.univ.erase i, ⟪X i, X j⟫ ^ 2 := by
        nth_rewrite 1 [← Finset.add_sum_erase (s := Finset.univ)
          (f := fun j => if i = j then (0 : ℝ) else ⟪X i, X j⟫ ^ 2)
          (a := i) (Finset.mem_univ i)]
        have h0 : (if i = i then (0 : ℝ) else ⟪X i, X i⟫ ^ 2) = 0 := by simp
        rw [h0, zero_add]
        apply Finset.sum_congr rfl
        intro j hj
        have hne : i ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
        simp [hne]
      rw [h1, ← Finset.sum_erase_add (s := Finset.univ)
        (f := fun j => ⟪X i, X j⟫ ^ 2) (a := i) (Finset.mem_univ i)]
    simp_rw [hrow, Finset.sum_add_distrib, hdiag]
  linarith [hts, hm, hsum, hframe]

lemma unitPoints_of_shape_eq {X Y : Points 8} (h : shape X = shape Y) (hX : UnitPoints X) :
    UnitPoints Y := by
  obtain ⟨Q, σ, he⟩ := (shape_eq_iff X Y).mp h
  intro j
  have h1 : X (σ.symm j) = Q (Y j) := by
    have := he (σ.symm j)
    simpa using this
  rw [← Q.norm_map (Y j), ← h1]
  exact hX (σ.symm j)

lemma maxLe_of_shape_eq {X Y : Points 8} (h : shape X = shape Y) {q : ℝ}
    (hmax : MaxLe X q) : MaxLe Y q := by
  obtain ⟨Q, σ, he⟩ := (shape_eq_iff X Y).mp h
  intro i j hij
  have hne : σ.symm i ≠ σ.symm j := by
    intro hEq
    exact (ne_of_lt hij) (σ.symm.injective hEq)
  have hxi := he (σ.symm i)
  have hxj := he (σ.symm j)
  simp only [Equiv.apply_symm_apply] at hxi hxj
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := hmax (σ.symm i) (σ.symm j) hlt
    rw [hxi, hxj, Q.inner_map_map] at h1
    exact h1
  · have h1 := hmax (σ.symm j) (σ.symm i) hgt
    rw [hxj, hxi, Q.inner_map_map] at h1
    rw [real_inner_comm]
    exact h1

lemma moment_shape_eq {X Y : Points 8} (h : shape X = shape Y) (k : ℕ) :
    moment X k = moment Y k := by
  unfold moment
  refine energy_eq_of_shape_eq (dot (fun t : ℝ => t ^ k)) ?_ ?_ h
  · intro x y; unfold dot; rw [real_inner_comm]
  · intro Q x y; unfold dot; rw [Q.inner_map_map]

lemma frameError_shape_eq {X Y : Points 8} (h : shape X = shape Y)
    (hX : UnitPoints X) (hY : UnitPoints Y) :
    frameError X = frameError Y := by
  have hxy := moment_shape_eq h 2
  rw [moment_two_eq X hX, moment_two_eq Y hY] at hxy
  linarith


lemma sum_sq_dist_le (Y Z : Points 8) :
    (∑ i : Fin 8, ‖Y i - Z i‖ ^ 2) ≤ 8 * dist Y Z ^ 2 := by
  have hi : ∀ i : Fin 8, ‖Y i - Z i‖ ≤ dist Y Z := by
    intro i
    have h := (dist_pi_le_iff (dist_nonneg : 0 ≤ dist Y Z)).mp le_rfl i
    simpa [dist_eq_norm] using h
  calc (∑ i : Fin 8, ‖Y i - Z i‖ ^ 2) ≤ ∑ _i : Fin 8, (dist Y Z) ^ 2 := by
        apply Finset.sum_le_sum; intro i _
        exact pow_le_pow_left₀ (norm_nonneg _) (hi i) 2
    _ = 8 * dist Y Z ^ 2 := by simp [mul_comm]

lemma offDiagSq_nonneg (Y : Points 8) : 0 ≤ offDiagSq Y := by
  unfold offDiagSq
  apply Finset.sum_nonneg; intro a _
  apply Finset.sum_nonneg; intro b _
  split_ifs <;> positivity

lemma boundZ_one_third_sub (ε : ℝ) :
    boundZ (1 / 3 - ε) = 12 * (2 * ε - 3 * ε ^ 2) ^ 2 := by
  unfold boundZ
  ring

/-- The energy upper bound of `M569`, combined with the second-order expansion of
`frameError`, gives an upper bound `8 ∑ cubeA² ≤ boundZ q + K ε³`. -/
theorem second_order_upper_eventually
    (hM569 : M569) {s : ℝ → ℝ} (hs : smallPath s) {C : ℝ} (hC : 0 < C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < ε → ∀ (X Y : Points 8),
        centerCapMin (s ε) (1 / 3 - ε) X →
        shape X = shape Y →
        nearCube Y (C * Real.sqrt ε) →
        ‖cubeA Y‖ + dist Y (parityProjection Y) ≤ C * ε →
        8 * (∑ a : Fin 3, (cubeA Y a) ^ 2) ≤ boundZ (1 / 3 - ε) + K * ε ^ 3 := by
  refine ⟨1 + 192 * C ^ 3 + 384 * C ^ 4, by positivity, ?_⟩
  have h569 := hM569 s hs 1 (by norm_num)
  have hsqrt : Tendsto (fun ε : ℝ => Real.sqrt ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have hr : Tendsto (fun ε : ℝ => C * Real.sqrt ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hsqrt.const_mul C
  have hr10 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), C * Real.sqrt ε < 1 / 10 :=
    hr.eventually (Iio_mem_nhds (by norm_num))
  have hr20 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), C * Real.sqrt ε < 1 / 20 :=
    hr.eventually (Iio_mem_nhds (by norm_num))
  have hε1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 := by
    have te : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    exact te.eventually_lt_const zero_lt_one
  filter_upwards [h569, self_mem_nhdsWithin, hr10, hε1] with ε h569ε hεpos hrlt hεlt
  intro hεpos X Y hX hshape hnear hbound
  have hXunit : UnitPoints X := hX.1.1.2
  have hYunit : UnitPoints Y := unitPoints_of_shape_eq hshape hXunit
  have hrpos : 0 < C * Real.sqrt ε := mul_pos hC (Real.sqrt_pos.mpr hεpos)
  have hr' : C * Real.sqrt ε ≤ 1 / 10 := le_of_lt hrlt
  have hYdist : dist Y cubeRep < C * Real.sqrt ε := hnear.2
  have hA_le : ‖cubeA Y‖ ≤ C * ε := by
    have hdist_nonneg : 0 ≤ dist Y (parityProjection Y) := dist_nonneg
    have : ‖cubeA Y‖ ≤ ‖cubeA Y‖ + dist Y (parityProjection Y) := by linarith
    exact this.trans hbound
  have hD_le : dist Y (parityProjection Y) ≤ C * ε := by
    have hA_nonneg : 0 ≤ ‖cubeA Y‖ := norm_nonneg _
    have : dist Y (parityProjection Y) ≤ ‖cubeA Y‖ + dist Y (parityProjection Y) := by linarith
    exact this.trans hbound
  have hCε_nonneg : 0 ≤ C * ε := by positivity
  have hD2_le : (∑ i : Fin 8, ‖Y i - parityProjection Y i‖ ^ 2) ≤ 8 * (C * ε) ^ 2 := by
    calc (∑ i : Fin 8, ‖Y i - parityProjection Y i‖ ^ 2)
        ≤ 8 * dist Y (parityProjection Y) ^ 2 := sum_sq_dist_le Y (parityProjection Y)
      _ ≤ 8 * (C * ε) ^ 2 := by
          gcongr
  have hfe_upper : frameError Y / 2 ≤ boundZ (1 / 3 - ε) + ε ^ 3 := by
    have h569X := (h569ε.2 X hX).1
    have hm_eq := moment_two_eq Y hYunit
    have hm_shape := moment_shape_eq hshape 2
    linarith
  have hsecond := frameError_second_order Y hrpos (by linarith) hYdist hYunit
  have hhalf : -(24 * ‖cubeA Y‖ * (∑ i : Fin 8, ‖Y i - parityProjection Y i‖ ^ 2) +
        6 * (∑ i : Fin 8, ‖Y i - parityProjection Y i‖ ^ 2) ^ 2) ≤
      frameError Y / 2 - (8 * (∑ a : Fin 3, (cubeA Y a) ^ 2) + (1 / 2) * offDiagSq Y) :=
    (abs_le.mp hsecond).1
  have hoff := offDiagSq_nonneg Y
  have herr_le : 24 * ‖cubeA Y‖ * (∑ i : Fin 8, ‖Y i - parityProjection Y i‖ ^ 2) +
        6 * (∑ i : Fin 8, ‖Y i - parityProjection Y i‖ ^ 2) ^ 2 ≤
      192 * C ^ 3 * ε ^ 3 + 384 * C ^ 4 * ε ^ 3 := by
    have h1 : 24 * ‖cubeA Y‖ * (∑ i : Fin 8, ‖Y i - parityProjection Y i‖ ^ 2) ≤
        24 * (C * ε) * (8 * (C * ε) ^ 2) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hA_le (by norm_num)
      · exact hD2_le
      · exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
      · positivity
    have h2 : 6 * (∑ i : Fin 8, ‖Y i - parityProjection Y i‖ ^ 2) ^ 2 ≤
        6 * (8 * (C * ε) ^ 2) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact pow_le_pow_left₀ (Finset.sum_nonneg (fun i _ => sq_nonneg _)) hD2_le 2
    have h3 : 24 * (C * ε) * (8 * (C * ε) ^ 2) = 192 * C ^ 3 * ε ^ 3 := by ring
    have h4 : 6 * (8 * (C * ε) ^ 2) ^ 2 = 384 * C ^ 4 * ε ^ 4 := by ring
    have hεpow : ε ^ 4 ≤ ε ^ 3 := by
      have hnonneg : 0 ≤ ε ^ 3 := pow_nonneg hεpos.le 3
      nlinarith [sq_nonneg ε, hεpos, hεlt]
    nlinarith [h1, h2, h3, h4, hεpow, hCε_nonneg]
  have h8 : 8 * (∑ a : Fin 3, (cubeA Y a) ^ 2) ≤
      frameError Y / 2 + 192 * C ^ 3 * ε ^ 3 + 384 * C ^ 4 * ε ^ 3 := by
    linarith [hhalf, hoff, herr_le]
  have hK : ε ^ 3 + 192 * C ^ 3 * ε ^ 3 + 384 * C ^ 4 * ε ^ 3 =
      (1 + 192 * C ^ 3 + 384 * C ^ 4) * ε ^ 3 := by ring
  linarith [hfe_upper, h8, hK]


lemma parityProjection_group_apply (Y : Points 8) (k : Fin 2) (j : Fin 4) (a : Fin 3) :
    parityProjection Y ⟨4 * k.val + j.val, by omega⟩ a =
      cubeSigns ⟨4 * k.val + j.val, by omega⟩ a * Real.sqrt (paritySq Y k a) := by
  simpa [ringShift] using parityProjection_ringShift_apply Y k j a

lemma parityProjection_group0_apply (Y : Points 8) (j : Fin 4) (a : Fin 3) :
    parityProjection Y ⟨j.val, by omega⟩ a =
      cubeSigns ⟨j.val, by omega⟩ a * Real.sqrt (paritySq Y 0 a) := by
  have h := parityProjection_group_apply Y 0 j a
  simpa using h

lemma parityProjection_group1_apply (Y : Points 8) (j : Fin 4) (a : Fin 3) :
    parityProjection Y ⟨4 + j.val, by omega⟩ a =
      cubeSigns ⟨4 + j.val, by omega⟩ a * Real.sqrt (paritySq Y 1 a) := by
  have h := parityProjection_group_apply Y 1 j a
  simpa using h

lemma sum_group_signs_apply (k : Fin 2) (a : Fin 3) :
    (∑ j : Fin 4, cubeSigns ⟨4 * k.val + j.val, by omega⟩ a) = 0 :=
  sum_group_signs_one k a

lemma vFrame_parityProjection_offdiag (Y : Points 8) {a b : Fin 3} (hab : a ≠ b) :
    vFrame (parityProjection Y) a b = 0 := by
  unfold vFrame
  simp only [Matrix.of_apply]
  rw [sum_split_eight (fun i => parityProjection Y i a * parityProjection Y i b)]
  have h0 : (∑ j : Fin 4, parityProjection Y ⟨j.val, by omega⟩ a *
      parityProjection Y ⟨j.val, by omega⟩ b) = 0 := by
    have hpt : ∀ j : Fin 4,
        parityProjection Y ⟨j.val, by omega⟩ a * parityProjection Y ⟨j.val, by omega⟩ b =
        (cubeSigns ⟨j.val, by omega⟩ a * cubeSigns ⟨j.val, by omega⟩ b) *
          (Real.sqrt (paritySq Y 0 a) * Real.sqrt (paritySq Y 0 b)) := by
      intro j
      have ha := parityProjection_group0_apply Y j a
      have hb := parityProjection_group0_apply Y j b
      rw [ha, hb]
      ring
    rw [Finset.sum_congr rfl (fun j _ => hpt j), ← Finset.sum_mul]
    have hs : (∑ j : Fin 4, cubeSigns ⟨j.val, by omega⟩ a * cubeSigns ⟨j.val, by omega⟩ b) = 0 := by
      have hs0 := sum_group_signs 0 a b
      simp only [Nat.mul_zero, Nat.zero_add] at hs0
      simpa [hab] using hs0
    rw [hs, zero_mul]
  have h1 : (∑ j : Fin 4, parityProjection Y ⟨4 + j.val, by omega⟩ a *
      parityProjection Y ⟨4 + j.val, by omega⟩ b) = 0 := by
    have hpt : ∀ j : Fin 4,
        parityProjection Y ⟨4 + j.val, by omega⟩ a *
          parityProjection Y ⟨4 + j.val, by omega⟩ b =
        (cubeSigns ⟨4 + j.val, by omega⟩ a * cubeSigns ⟨4 + j.val, by omega⟩ b) *
          (Real.sqrt (paritySq Y 1 a) * Real.sqrt (paritySq Y 1 b)) := by
      intro j
      have ha := parityProjection_group1_apply Y j a
      have hb := parityProjection_group1_apply Y j b
      rw [ha, hb]
      ring
    rw [Finset.sum_congr rfl (fun j _ => hpt j), ← Finset.sum_mul]
    have hs : (∑ j : Fin 4, cubeSigns ⟨4 + j.val, by omega⟩ a *
        cubeSigns ⟨4 + j.val, by omega⟩ b) = 0 := by
      have hs1 := sum_group_signs 1 a b
      simp only [Nat.mul_one] at hs1
      simpa [hab] using hs1
    rw [hs, zero_mul]
  rw [h0, h1, add_zero]

lemma frameError_parityProjection (Y : Points 8) :
    frameError (parityProjection Y) = 16 * (∑ a : Fin 3, (cubeA Y a) ^ 2) := by
  rw [frameError_eq_diag_add_offdiag]
  have hoff : offDiagSq (parityProjection Y) = 0 := by
    unfold offDiagSq
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    by_cases h : a = b
    · simp [h]
    · simp [h, vFrame_parityProjection_offdiag Y h]
  rw [hoff, add_zero]
  have hdiag : ∀ a : Fin 3, (vFrame (parityProjection Y) a a - 8 / 3) ^ 2 =
      16 * (cubeA Y a) ^ 2 := by
    intro a
    rw [vFrame_parityProjection_diag Y a]
    ring
  rw [Finset.sum_congr rfl (fun a _ => hdiag a), Finset.mul_sum]

lemma sum_group_zero_parityProjection (Y : Points 8) (k : Fin 2) :
    (∑ j : Fin 4, parityProjection Y ⟨4 * k.val + j.val, by omega⟩) = 0 := by
  apply PiLp.ext
  intro a
  change (∑ j : Fin 4, parityProjection Y ⟨4 * k.val + j.val, by omega⟩ a) = 0
  have hpt : ∀ j : Fin 4,
      parityProjection Y ⟨4 * k.val + j.val, by omega⟩ a =
      cubeSigns ⟨4 * k.val + j.val, by omega⟩ a * Real.sqrt (paritySq Y k a) :=
    fun j => parityProjection_group_apply Y k j a
  rw [Finset.sum_congr rfl (fun j _ => hpt j), ← Finset.sum_mul, sum_group_signs_one]
  simp

lemma cubeSigns_injective : Function.Injective cubeSigns := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [cubeSigns] at h
  all_goals first | rfl | norm_num at h

lemma injective_parityProjection (Y : Points 8) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10)
    (hdist : dist Y cubeRep < r) : Function.Injective (parityProjection Y) := by
  intro i j heq
  have hcoord : ∀ a : Fin 3,
      parityProjection Y i a = parityProjection Y j a := by
    intro a
    exact congrArg (fun x : E => x a) heq
  have hsign : ∀ a : Fin 3, cubeSigns i a = cubeSigns j a := by
    intro a
    have h := hcoord a
    rw [ParityAlg.parityProjection_apply, ParityAlg.parityProjection_apply] at h
    have hsq : paritySq Y (if i.val < 4 then (0 : Fin 2) else 1) a =
        paritySq Y (if j.val < 4 then (0 : Fin 2) else 1) a := by
      have h2 := congrArg (fun x : ℝ => x ^ 2) h
      rw [mul_pow, mul_pow] at h2
      have hci : (cubeSigns i a) ^ 2 = 1 := by rw [sq, ParityAlg.cubeSigns_sq]
      have hcj : (cubeSigns j a) ^ 2 = 1 := by rw [sq, ParityAlg.cubeSigns_sq]
      rw [hci, hcj, one_mul, one_mul,
        Real.sq_sqrt (paritySq_nonneg Y _ a), Real.sq_sqrt (paritySq_nonneg Y _ a)] at h2
      exact h2
    have hpa : Real.sqrt (paritySq Y (if i.val < 4 then (0 : Fin 2) else 1) a) =
        Real.sqrt (paritySq Y (if j.val < 4 then (0 : Fin 2) else 1) a) := by rw [hsq]
    rw [hpa] at h
    have hsne : Real.sqrt (paritySq Y (if j.val < 4 then (0 : Fin 2) else 1) a) ≠ 0 := by
      apply ne_of_gt
      exact Real.sqrt_pos.mpr (ParityAlg.paritySq_pos_of_nearCube hr hr' hdist _ a)
    exact mul_right_cancel₀ hsne h
  exact cubeSigns_injective (funext hsign)

lemma configuration_parityProjection (Y : Points 8) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10)
    (hdist : dist Y cubeRep < r) : Configuration (parityProjection Y) := by
  have hden0 := ParityAlg.parityDen_ne_zero_of_dist hr hr' hdist 0
  have hden1 := ParityAlg.parityDen_ne_zero_of_dist hr hr' hdist 1
  exact ⟨injective_parityProjection Y hr hr' hdist,
    ParityAlg.unitPoints_parityProjection Y hden0 hden1⟩


lemma sum_group0_zero (Y : Points 8) :
    parityProjection Y 0 + parityProjection Y 1 + parityProjection Y 2 + parityProjection Y 3 = 0 := by
  have h := sum_group_zero_parityProjection Y 0
  rw [Fin.sum_univ_four] at h
  simpa using h

lemma zeroBlock_parityProjection (Y : Points 8) : zeroBlock (parityProjection Y) := by
  let I : Finset (Fin 8) := {0, 1, 2, 3}
  refine ⟨I, ?_, ?_⟩
  · unfold fourSubsets
    rw [Finset.mem_powersetCard]
    constructor
    · intro x hx; simp
    · decide
  · have hsum : (∑ i ∈ I, parityProjection Y i) =
        parityProjection Y 0 + parityProjection Y 1 + parityProjection Y 2 + parityProjection Y 3 := by
      simp [I, add_assoc]
    rw [hsum]
    exact sum_group0_zero Y

lemma blockDomain_parityProjection (Y : Points 8) {r q' : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10)
    (hdist : dist Y cubeRep < r) (hmax : MaxLe (parityProjection Y) q') :
    blockDomain (parityProjection Y) q' :=
  ⟨configuration_parityProjection Y hr hr' hdist, ParityAlg.centered_parityProjection Y, hmax,
    zeroBlock_parityProjection Y⟩

lemma sqMin_lt_one_third : sqMin < 1 / 3 := by
  unfold sqMin
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

lemma jointQ_lt_one_third : jointQ < 1 / 3 := by
  unfold jointQ
  have h : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have h2 : 0 ≤ Real.sqrt 17 := Real.sqrt_nonneg 17
  nlinarith

lemma lower_bound_of_M356
    (hM356 : M356) (Y : Points 8) {r K1 ε : ℝ}
    (hε : 0 < ε) (hεhalf : ε ≤ 1 / 4) (hr : 0 < r) (hr' : r ≤ 1 / 10)
    (hdist : dist Y cubeRep < r) (hK1 : 0 ≤ K1)
    (hmax : MaxLe (parityProjection Y) (1 / 3 - ε + K1 * ε ^ 2))
    (hq_lt : 1 / 3 - ε + K1 * ε ^ 2 < 1 / 3)
    (hq_gt : jointQ < 1 / 3 - ε + K1 * ε ^ 2)
    (hq_sq : sqMin ≤ 1 / 3 - ε + K1 * ε ^ 2) :
    boundZ (1 / 3 - ε) - (96 * K1 + 144 * K1 ^ 2) * ε ^ 3 ≤
      8 * (∑ a : Fin 3, (cubeA Y a) ^ 2) := by
  set q' : ℝ := 1 / 3 - ε + K1 * ε ^ 2 with hq'def
  have hblock : blockDomain (parityProjection Y) q' :=
    blockDomain_parityProjection Y hr hr' hdist hmax
  have h356 := (hM356.1 q' hq_sq hq_lt).2 (parityProjection Y) hblock
  have hfeZ := frameError_parityProjection Y
  have hZ : frameError (parityProjection Y) / 2 = 8 * (∑ a : Fin 3, (cubeA Y a) ^ 2) := by
    rw [hfeZ]
    ring
  have hbound : boundZ q' ≤ 8 * (∑ a : Fin 3, (cubeA Y a) ^ 2) := by
    have hb := h356.1
    rw [show blockBound q' = boundZ q' from by
      unfold blockBound
      simp [not_le.mpr hq_gt]] at hb
    rwa [hZ] at hb
  -- compare boundZ q' with boundZ q
  have hδeq : 1 / 3 - 3 * q' ^ 2 =
      (2 * ε - 3 * ε ^ 2) - (6 * (1 / 3 - ε) * (K1 * ε ^ 2) + 3 * (K1 * ε ^ 2) ^ 2) := by
    rw [hq'def]; ring
  have hq_nonneg : 0 ≤ 1 / 3 - ε := by linarith
  have hq_le : 1 / 3 - ε ≤ 1 / 3 := by linarith
  have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
  have hε4 : 0 ≤ ε ^ 4 := by positivity
  set D : ℝ := 6 * (1 / 3 - ε) * (K1 * ε ^ 2) + 3 * (K1 * ε ^ 2) ^ 2 with hDdef
  have hD_nonneg : 0 ≤ D := by
    rw [hDdef]
    have h1 : 0 ≤ K1 * ε ^ 2 := mul_nonneg hK1 hε2
    have h2 : 0 ≤ 6 * (1 / 3 - ε) := by linarith
    have h3 : 0 ≤ 3 * (K1 * ε ^ 2) ^ 2 := by positivity
    have h4 : 0 ≤ 6 * (1 / 3 - ε) * (K1 * ε ^ 2) := mul_nonneg h2 h1
    linarith
  have hD_le : D ≤ (2 * K1 + 3 * K1 ^ 2) * ε ^ 2 := by
    rw [hDdef]
    have h1 : 6 * (1 / 3 - ε) * (K1 * ε ^ 2) ≤ 6 * (1 / 3) * (K1 * ε ^ 2) := by
      gcongr
    have h2 : 3 * (K1 * ε ^ 2) ^ 2 ≤ 3 * K1 ^ 2 * ε ^ 2 := by
      have hε24 : ε ^ 4 ≤ ε ^ 2 := by
        have : ε ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg (ε ^ 2), hε2, this, sq_nonneg ε]
      have : (K1 * ε ^ 2) ^ 2 = K1 ^ 2 * ε ^ 4 := by ring
      rw [this]
      nlinarith [sq_nonneg K1, hK1, hε24]
    have hsum : 6 * (1 / 3) * (K1 * ε ^ 2) + 3 * K1 ^ 2 * ε ^ 2 = (2 * K1 + 3 * K1 ^ 2) * ε ^ 2 := by ring
    linarith
  have hδ_le : 2 * ε - 3 * ε ^ 2 ≤ 2 * ε := by nlinarith [sq_nonneg ε]
  have hδ_nonneg : 0 ≤ 2 * ε - 3 * ε ^ 2 := by nlinarith
  have hboundZ : boundZ (1 / 3 - ε) - (96 * K1 + 144 * K1 ^ 2) * ε ^ 3 ≤ boundZ q' := by
    rw [boundZ_one_third_sub ε]
    unfold boundZ
    change 12 * (2 * ε - 3 * ε ^ 2) ^ 2 - (96 * K1 + 144 * K1 ^ 2) * ε ^ 3 ≤
      12 * (1 / 3 - 3 * q' ^ 2) ^ 2
    rw [hδeq]
    have hprod : 24 * (2 * ε - 3 * ε ^ 2) * D ≤ (96 * K1 + 144 * K1 ^ 2) * ε ^ 3 := by
      have h1 : 24 * (2 * ε - 3 * ε ^ 2) * D ≤ 24 * (2 * ε) * ((2 * K1 + 3 * K1 ^ 2) * ε ^ 2) := by
        gcongr
      have h2 : 24 * (2 * ε) * ((2 * K1 + 3 * K1 ^ 2) * ε ^ 2) = (96 * K1 + 144 * K1 ^ 2) * ε ^ 3 := by ring
      linarith
    have hD2 : 0 ≤ 12 * D ^ 2 := by positivity
    nlinarith [sq_nonneg (2 * ε - 3 * ε ^ 2 - D), hprod, hD2]
  linarith


lemma sum_cubeA_div_sq (Y : Points 8) (ε : ℝ) :
    (∑ a : Fin 3, (cubeA Y a / ε) ^ 2) = (∑ a : Fin 3, (cubeA Y a) ^ 2) / ε ^ 2 := by
  simp_rw [div_pow]
  rw [Finset.sum_div]

lemma offDiagSq_entry_le (Y : Points 8) {a b : Fin 3} (hab : a ≠ b) :
    (vFrame Y a b) ^ 2 ≤ offDiagSq Y := by
  unfold offDiagSq
  calc (vFrame Y a b) ^ 2
      ≤ ∑ b' : Fin 3, (if a = b' then (0 : ℝ) else (vFrame Y a b') ^ 2) := by
        have hnonneg : ∀ b' : Fin 3, 0 ≤ (if a = b' then (0 : ℝ) else (vFrame Y a b') ^ 2) := by
          intro b'; split_ifs <;> positivity
        have hle := Finset.single_le_sum (f := fun b' : Fin 3 =>
          if a = b' then (0 : ℝ) else (vFrame Y a b') ^ 2)
          (fun b' _ => hnonneg b') (Finset.mem_univ b)
        simpa [hab] using hle
    _ ≤ ∑ a' : Fin 3, ∑ b' : Fin 3,
          (if a' = b' then (0 : ℝ) else (vFrame Y a' b') ^ 2) := by
        have hnonneg : ∀ a' : Fin 3, 0 ≤ ∑ b' : Fin 3,
            (if a' = b' then (0 : ℝ) else (vFrame Y a' b') ^ 2) := by
          intro a'; exact Finset.sum_nonneg fun b' _ => by split_ifs <;> positivity
        exact Finset.single_le_sum (fun a' _ => hnonneg a') (Finset.mem_univ a)

set_option maxHeartbeats 2000000 in
/-- Combined second-order estimates: the `M356` lower bound, the `M569` energy upper
bound and the frame expansion give `∑ (cubeA / ε)² → 6` together with an `O(ε³)`
bound on the off-diagonal frame entries. -/
theorem second_order_bounds_of_M356
    (hM356 : M356) (hM569 : M569) {s : ℝ → ℝ} (hs : smallPath s)
    {C : ℝ} (hC : 0 < C) {K1 : ℝ} (hK1 : 0 ≤ K1)
    (hMax : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε → ∀ Y : Points 8,
      UnitPoints Y → MaxLe Y (1 / 3 - ε) → nearCube Y (C * Real.sqrt ε) →
      ‖cubeA Y‖ + dist Y (parityProjection Y) ≤ C * ε →
      dist (parityProjection Y) cubeRep ≤ 1 / 10 →
      MaxLe (parityProjection Y) (1 / 3 - ε + K1 * ε ^ 2)) :
    ∃ K3 : ℝ, 0 ≤ K3 ∧
      (∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε → ∀ (X Y : Points 8),
        centerCapMin (s ε) (1 / 3 - ε) X →
        shape X = shape Y →
        nearCube Y (C * Real.sqrt ε) →
        ‖cubeA Y‖ + dist Y (parityProjection Y) ≤ C * ε →
        |(∑ a : Fin 3, (cubeA Y a / ε) ^ 2) - 6| < η ∧
        offDiagSq Y ≤ K3 * ε ^ 3) := by
  obtain ⟨K, hK0, hUpper⟩ := second_order_upper_eventually hM569 hs hC
  let K2 : ℝ := 96 * K1 + 144 * K1 ^ 2
  let K3 : ℝ := 2 * (1 + K2 + 192 * C ^ 3 + 384 * C ^ 4)
  have hK2nonneg : 0 ≤ K2 := by
    rw [show K2 = 96 * K1 + 144 * K1 ^ 2 from rfl]
    positivity
  have hK3nonneg : 0 ≤ K3 := by
    rw [show K3 = 2 * (1 + K2 + 192 * C ^ 3 + 384 * C ^ 4) from rfl]
    positivity
  refine ⟨K3, hK3nonneg, ?_⟩
  intro η hη
  have h569 := hM569 s hs 1 (by norm_num)
  have te : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hsqrt : Tendsto (fun ε : ℝ => Real.sqrt ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have hr : Tendsto (fun ε : ℝ => C * Real.sqrt ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hsqrt.const_mul C
  have hr10 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), C * Real.sqrt ε < 1 / 10 :=
    hr.eventually (Iio_mem_nhds (by norm_num))
  have hr20 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), C * Real.sqrt ε < 1 / 20 :=
    hr.eventually (Iio_mem_nhds (by norm_num))
  have hev_lt (c : ℝ) (hc : 0 < c) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < c :=
    te.eventually_lt_const hc
  have hev14 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 / 4 := hev_lt (1 / 4) (by norm_num)
  have hev_sqmin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 / 3 - sqMin :=
    hev_lt (1 / 3 - sqMin) (by linarith [sqMin_lt_one_third])
  have hev_joint : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 / 3 - jointQ :=
    hev_lt (1 / 3 - jointQ) (by linarith [jointQ_lt_one_third])
  have hev_K1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), K1 * ε < 1 := by
    have h : Tendsto (fun ε : ℝ => K1 * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := K1)).mul te
    exact h.eventually_lt_const zero_lt_one
  have hev_K : ∀ᶠ ε in 𝓝[>] (0 : ℝ), K * ε < 8 * η := by
    have h : Tendsto (fun ε : ℝ => K * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := K)).mul te
    exact h.eventually_lt_const (by positivity : (0 : ℝ) < 8 * η)
  have hev_K2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (144 + K2) * ε < 8 * η := by
    have hpos : (0 : ℝ) < 8 * η := by positivity
    have h : Tendsto (fun ε : ℝ => (144 + K2) * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 144 + K2)).mul te
    exact h.eventually_lt_const hpos
  have hCeps : ∀ᶠ ε in 𝓝[>] (0 : ℝ), C * ε < 1 / 20 := by
    have h : Tendsto (fun ε : ℝ => C * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C)).mul te
    exact h.eventually_lt_const (by norm_num)
  filter_upwards [h569, hUpper, hMax, self_mem_nhdsWithin, hr20, hCeps, hev14,
    hev_sqmin, hev_joint, hev_K1, hev_K, hev_K2] with ε h569ε hUpε hMaxε hεpos hrlt
    hCepsε hε14 hε_sqmin hε_joint hε_K1 hε_K hε_K2
  intro hεpos X Y hX hshape hnear hbound
  have hXunit : UnitPoints X := hX.1.1.2
  have hYunit : UnitPoints Y := unitPoints_of_shape_eq hshape hXunit
  have hrpos : 0 < C * Real.sqrt ε := mul_pos hC (Real.sqrt_pos.mpr hεpos)
  have hr' : C * Real.sqrt ε ≤ 1 / 20 := le_of_lt hrlt
  have hYdist : dist Y cubeRep < C * Real.sqrt ε := hnear.2
  have hεsmall : ε ≤ 1 / 4 := le_of_lt hε14
  have hXmax : MaxLe X (1 / 3 - ε) := hX.1.2.2
  have hYmax : MaxLe Y (1 / 3 - ε) := maxLe_of_shape_eq hshape hXmax
  have hD_le0 : dist Y (parityProjection Y) ≤ C * ε := by
    have hA_nonneg : 0 ≤ ‖cubeA Y‖ := norm_nonneg _
    have : dist Y (parityProjection Y) ≤ ‖cubeA Y‖ + dist Y (parityProjection Y) := by linarith
    exact this.trans hbound
  have hdistPcube : dist (parityProjection Y) cubeRep ≤ 1 / 10 := by
    have htri : dist (parityProjection Y) cubeRep ≤
        dist (parityProjection Y) Y + dist Y cubeRep := dist_triangle _ _ _
    rw [dist_comm (parityProjection Y) Y] at htri
    linarith [hD_le0, hnear.2, hrlt, hCepsε]
  have hq'def : 1 / 3 - ε + K1 * ε ^ 2 = 1 / 3 - ε + K1 * ε ^ 2 := rfl
  have hq_lt : 1 / 3 - ε + K1 * ε ^ 2 < 1 / 3 := by
    have h1 : K1 * ε ^ 2 = (K1 * ε) * ε := by ring
    rw [h1]
    nlinarith [hεpos, hε_K1]
  have hq_gt : jointQ < 1 / 3 - ε + K1 * ε ^ 2 := by
    have hnonneg : 0 ≤ K1 * ε ^ 2 := mul_nonneg hK1 (sq_nonneg ε)
    linarith
  have hq_sq : sqMin ≤ 1 / 3 - ε + K1 * ε ^ 2 := by
    have hnonneg : 0 ≤ K1 * ε ^ 2 := mul_nonneg hK1 (sq_nonneg ε)
    linarith
  have hA_le : ‖cubeA Y‖ ≤ C * ε := by
    have hdist_nonneg : 0 ≤ dist Y (parityProjection Y) := dist_nonneg
    have : ‖cubeA Y‖ ≤ ‖cubeA Y‖ + dist Y (parityProjection Y) := by linarith
    exact this.trans hbound
  have hD_le : dist Y (parityProjection Y) ≤ C * ε := by
    have hA_nonneg : 0 ≤ ‖cubeA Y‖ := norm_nonneg _
    have : dist Y (parityProjection Y) ≤ ‖cubeA Y‖ + dist Y (parityProjection Y) := by linarith
    exact this.trans hbound
  have hCε_nonneg : 0 ≤ C * ε := by positivity
  have hD2_le : (∑ i : Fin 8, ‖Y i - parityProjection Y i‖ ^ 2) ≤ 8 * (C * ε) ^ 2 := by
    calc (∑ i : Fin 8, ‖Y i - parityProjection Y i‖ ^ 2)
        ≤ 8 * dist Y (parityProjection Y) ^ 2 := sum_sq_dist_le Y (parityProjection Y)
      _ ≤ 8 * (C * ε) ^ 2 := by gcongr
  have hfe_upper : frameError Y / 2 ≤ boundZ (1 / 3 - ε) + ε ^ 3 := by
    have h569X := (h569ε.2 X hX).1
    have hm_eq := moment_two_eq Y hYunit
    have hm_shape := moment_shape_eq hshape 2
    linarith
  have hsecond := frameError_second_order Y hrpos (by linarith) hYdist hYunit
  have herr_le : 24 * ‖cubeA Y‖ * (∑ i : Fin 8, ‖Y i - parityProjection Y i‖ ^ 2) +
        6 * (∑ i : Fin 8, ‖Y i - parityProjection Y i‖ ^ 2) ^ 2 ≤
      192 * C ^ 3 * ε ^ 3 + 384 * C ^ 4 * ε ^ 3 := by
    have h1 : 24 * ‖cubeA Y‖ * (∑ i : Fin 8, ‖Y i - parityProjection Y i‖ ^ 2) ≤
        24 * (C * ε) * (8 * (C * ε) ^ 2) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hA_le (by norm_num)
      · exact hD2_le
      · exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
      · positivity
    have h2 : 6 * (∑ i : Fin 8, ‖Y i - parityProjection Y i‖ ^ 2) ^ 2 ≤
        6 * (8 * (C * ε) ^ 2) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact pow_le_pow_left₀ (Finset.sum_nonneg (fun i _ => sq_nonneg _)) hD2_le 2
    have h3 : 24 * (C * ε) * (8 * (C * ε) ^ 2) = 192 * C ^ 3 * ε ^ 3 := by ring
    have h4 : 6 * (8 * (C * ε) ^ 2) ^ 2 = 384 * C ^ 4 * ε ^ 4 := by ring
    have hεpow : ε ^ 4 ≤ ε ^ 3 := by
      have hnonneg : 0 ≤ ε ^ 3 := pow_nonneg hεpos.le 3
      have hle : ε ≤ 1 := by linarith
      nlinarith [sq_nonneg ε, hεpos, hle]
    nlinarith [h1, h2, h3, h4, hεpow, hCε_nonneg]
  -- lower bound from M356
  have hlow : boundZ (1 / 3 - ε) - K2 * ε ^ 3 ≤
      8 * (∑ a : Fin 3, (cubeA Y a) ^ 2) := by
    have hmax := hMaxε hεpos Y hYunit hYmax hnear hbound hdistPcube
    exact lower_bound_of_M356 hM356 Y hεpos hεsmall hrpos (by linarith) hYdist hK1 hmax hq_lt hq_gt hq_sq
  -- off-diagonal bound
  have hoff_bound : offDiagSq Y ≤ K3 * ε ^ 3 := by
    have hhalf1 : -(24 * ‖cubeA Y‖ * (∑ i : Fin 8, ‖Y i - parityProjection Y i‖ ^ 2) +
        6 * (∑ i : Fin 8, ‖Y i - parityProjection Y i‖ ^ 2) ^ 2) ≤
        frameError Y / 2 - (8 * (∑ a : Fin 3, (cubeA Y a) ^ 2) + (1 / 2) * offDiagSq Y) :=
      (abs_le.mp hsecond).1
    have hoff2 : offDiagSq Y ≤ 2 * (1 + K2 + 192 * C ^ 3 + 384 * C ^ 4) * ε ^ 3 := by
      have h8S : 8 * (∑ a : Fin 3, (cubeA Y a) ^ 2) ≤ boundZ (1 / 3 - ε) + K * ε ^ 3 :=
        hUpε hεpos X Y hX hshape hnear hbound
      have hlow' : boundZ (1 / 3 - ε) - K2 * ε ^ 3 ≤
          8 * (∑ a : Fin 3, (cubeA Y a) ^ 2) := hlow
      have herr' := herr_le
      nlinarith [hhalf1, hfe_upper, h8S, hlow', herr', pow_pos hεpos 3]
    simpa [K3] using hoff2
  -- |sum - 6| < η
  have hsum_abs : |(∑ a : Fin 3, (cubeA Y a / ε) ^ 2) - 6| < η := by
    rw [sum_cubeA_div_sq]
    rw [abs_lt]
    constructor
    · -- lower
      have h8 : 48 * ε ^ 2 - (144 + K2) * ε ^ 3 ≤
          8 * (∑ a : Fin 3, (cubeA Y a) ^ 2) := by
        have hb : 48 * ε ^ 2 - (144 + K2) * ε ^ 3 ≤ boundZ (1 / 3 - ε) - K2 * ε ^ 3 := by
          rw [boundZ_one_third_sub ε]
          have hnonneg : 0 ≤ ε ^ 4 := by positivity
          nlinarith
        linarith
      have hpos : 0 < ε ^ 2 := pow_pos hεpos 2
      have hdiv : 6 - η < (∑ a : Fin 3, (cubeA Y a) ^ 2) / ε ^ 2 := by
        rw [lt_div_iff₀ hpos]
        have hK2e := hε_K2
        have hmul : (144 + K2) * ε ^ 3 < 8 * η * ε ^ 2 := by
          have h := mul_lt_mul_of_pos_right hK2e hpos
          nlinarith [h]
        nlinarith [h8, hmul]
      linarith
    · -- upper
      have h8 : 8 * (∑ a : Fin 3, (cubeA Y a) ^ 2) ≤ 48 * ε ^ 2 + K * ε ^ 3 := by
        have hb : boundZ (1 / 3 - ε) ≤ 48 * ε ^ 2 := by
          rw [boundZ_one_third_sub ε]
          have hsq : (2 * ε - 3 * ε ^ 2) ^ 2 ≤ (2 * ε) ^ 2 := by
            have h1 : 2 * ε - 3 * ε ^ 2 ≤ 2 * ε := by nlinarith [sq_nonneg ε]
            have h2 : 0 ≤ 2 * ε - 3 * ε ^ 2 := by nlinarith
            nlinarith [sq_nonneg (2 * ε), sq_nonneg ε, hεpos]
          nlinarith
        have hU := hUpε hεpos X Y hX hshape hnear hbound
        linarith
      have hpos : 0 < ε ^ 2 := pow_pos hεpos 2
      have hKe := hε_K
      have hdiv : (∑ a : Fin 3, (cubeA Y a) ^ 2) / ε ^ 2 < 6 + η := by
        rw [div_lt_iff₀ hpos]
        nlinarith [h8, hpos]
      linarith
  exact ⟨hsum_abs, hoff_bound⟩


/-- Wrapper extracting the energy conclusion of `M574` from `M573`: the `Y` produced
by `M573` has the required shape and near-cube property, and the second-order
estimate gives the `ℓ²` bound on `cubeA / ε`. -/
theorem m574_sum_estimate
    (hM356 : M356) (hM569 : M569) (hM573 : M573) {s : ℝ → ℝ} (hs : smallPath s)
    (hMax : ∀ C : ℝ, 0 < C → ∃ K1 : ℝ, 0 ≤ K1 ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε → ∀ Y : Points 8,
        UnitPoints Y → MaxLe Y (1 / 3 - ε) → nearCube Y (C * Real.sqrt ε) →
        ‖cubeA Y‖ + dist Y (parityProjection Y) ≤ C * ε →
        dist (parityProjection Y) cubeRep ≤ 1 / 10 →
        MaxLe (parityProjection Y) (1 / 3 - ε + K1 * ε ^ 2)) :
    ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε → ∀ X : Points 8,
      centerCapMin (s ε) (1 / 3 - ε) X →
      ∃ Y : Points 8, shape X = shape Y ∧ nearCube Y η ∧
        |(∑ a : Fin 3, (cubeA Y a / ε) ^ 2) - 6| < η := by
  intro η hη
  obtain ⟨C0, hC0pos, h573⟩ := hM573 s hs
  obtain ⟨K1, hK1, hMaxC⟩ := hMax C0 hC0pos
  obtain ⟨K3, hK3, hB⟩ :=
    second_order_bounds_of_M356 hM356 hM569 hs hC0pos hK1 hMaxC
  have hsqrt : Tendsto (fun ε : ℝ => Real.sqrt ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have hCroot : Tendsto (fun ε : ℝ => C0 * Real.sqrt ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hsqrt.const_mul C0
  have hCη : ∀ᶠ ε in 𝓝[>] (0 : ℝ), C0 * Real.sqrt ε < η :=
    hCroot.eventually (Iio_mem_nhds hη)
  have hBη := hB η hη
  filter_upwards [h573, hBη, hCη, self_mem_nhdsWithin] with ε h573ε hBε hCηε hεmem
  intro hεpos X hX
  obtain ⟨Y, hshape, hnear, - , hbound⟩ := h573ε X hX
  refine ⟨Y, hshape, ?_, (hBε hεpos X Y hX hshape hnear hbound).1⟩
  exact ⟨hnear.1, lt_trans hnear.2 hCηε⟩


end Sphere.Work.M574.M2
