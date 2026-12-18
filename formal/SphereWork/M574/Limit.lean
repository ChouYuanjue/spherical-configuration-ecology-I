import SphereWork.M574.ParityEdge
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.InnerProductSpace.Basic

noncomputable section

open scoped BigOperators RealInnerProductSpace Topology
open Filter

namespace Sphere.Work.M574.Limit

open Sphere Sphere.Tasks
open Sphere.Work.M574.ParityEdge

/-- Exact scaled identity behind `D_a^2 = (4/3)(A_a + 2 + 2 R_a)`. -/
lemma scaled_D_identity (X : Points 8) (a : Fin 3) {ε : ℝ} (hε : 0 < ε) :
    (cubeD X a / Real.sqrt ε)^2 =
      (4/3 : ℝ) * (cubeA X a / ε + 2 + 2 * (parityR (1/3 - ε) X a / ε)) +
        ε * ((cubeA X a / ε)^2 - 4 * (1 + parityR (1/3 - ε) X a / ε)^2) := by
  have hεne : ε ≠ 0 := hε.ne'
  have hsq : (Real.sqrt ε)^2 = ε := Real.sq_sqrt hε.le
  have h4 := four_parityP_sq X a
  unfold parityR
  field_simp [hεne, (Real.sqrt_pos.mpr hε).ne']
  nlinarith [h4, hsq]

/-- Limit form of the relation between `D_a`, `A_a` and the remainder limit `R_a`. -/
lemma limit_D_sq_eq (X : ℕ → Points 8) (ε : ℕ → ℝ)
    (hε0 : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0))
    (A R D : Fin 3 → ℝ)
    (hA : ∀ a : Fin 3,
      Tendsto (fun n => cubeA (X n) a / ε n) atTop (𝓝 (A a)))
    (hR : ∀ a : Fin 3,
      Tendsto (fun n => parityR (1/3 - ε n) (X n) a / ε n) atTop (𝓝 (R a)))
    (hD : ∀ a : Fin 3,
      Tendsto (fun n => cubeD (X n) a / Real.sqrt (ε n)) atTop (𝓝 (D a))) :
    ∀ a : Fin 3, (D a)^2 = (4/3 : ℝ) * (A a + 2 + 2 * R a) := by
  intro a
  have hsq_tendsto : Tendsto
      (fun n => (cubeD (X n) a / Real.sqrt (ε n))^2) atTop (𝓝 ((D a)^2)) :=
    (hD a).pow 2
  have hA2 : Tendsto (fun n => cubeA (X n) a / ε n) atTop (𝓝 (A a)) := hA a
  have hR2 : Tendsto (fun n => parityR (1/3 - ε n) (X n) a / ε n) atTop (𝓝 (R a)) := hR a
  have hsumT : Tendsto
      (fun n => cubeA (X n) a / ε n + 2 +
        2 * (parityR (1/3 - ε n) (X n) a / ε n))
      atTop (𝓝 (A a + 2 + 2 * R a)) :=
    (hA2.add tendsto_const_nhds).add (hR2.const_mul 2)
  have hlin : Tendsto
      (fun n => (4/3 : ℝ) *
        (cubeA (X n) a / ε n + 2 + 2 * (parityR (1/3 - ε n) (X n) a / ε n)))
      atTop (𝓝 ((4/3 : ℝ) * (A a + 2 + 2 * R a))) :=
    tendsto_const_nhds.mul hsumT
  have hquad : Tendsto
      (fun n => ε n * ((cubeA (X n) a / ε n)^2 -
        4 * (1 + parityR (1/3 - ε n) (X n) a / ε n)^2))
      atTop (𝓝 (0 * ((A a)^2 - 4 * (1 + R a)^2))) :=
    hε.mul (((hA2.pow 2).sub ((tendsto_const_nhds.add hR2).pow 2 |>.const_mul 4)))
  have hrhs : Tendsto
      (fun n => (4/3 : ℝ) *
          (cubeA (X n) a / ε n + 2 + 2 * (parityR (1/3 - ε n) (X n) a / ε n)) +
        ε n * ((cubeA (X n) a / ε n)^2 -
          4 * (1 + parityR (1/3 - ε n) (X n) a / ε n)^2))
      atTop (𝓝 ((4/3 : ℝ) * (A a + 2 + 2 * R a) +
        0 * ((A a)^2 - 4 * (1 + R a)^2))) := hlin.add hquad
  have hcongr : (fun n => (cubeD (X n) a / Real.sqrt (ε n))^2) =
      (fun n => (4/3 : ℝ) *
          (cubeA (X n) a / ε n + 2 + 2 * (parityR (1/3 - ε n) (X n) a / ε n)) +
        ε n * ((cubeA (X n) a / ε n)^2 -
          4 * (1 + parityR (1/3 - ε n) (X n) a / ε n)^2)) := by
    funext n
    exact scaled_D_identity (X n) a (hε0 n)
  have h0 : Tendsto
      (fun n => (4/3 : ℝ) *
          (cubeA (X n) a / ε n + 2 + 2 * (parityR (1/3 - ε n) (X n) a / ε n)) +
        ε n * ((cubeA (X n) a / ε n)^2 -
          4 * (1 + parityR (1/3 - ε n) (X n) a / ε n)^2))
      atTop (𝓝 ((D a)^2)) := by
    rw [← hcongr]
    exact hsq_tendsto
  have heq := tendsto_nhds_unique h0 hrhs
  simpa using heq

end Sphere.Work.M574.Limit

namespace Sphere.Work.M574.Limit

open Sphere Sphere.Tasks
open Sphere.Work.M574.ParityEdge

/-- If the scaled parity remainders are uniformly bounded, their limits are
given by `R_a = 3/8 D_a^2 - A_a/2 - 1`. -/
lemma parityR_tendsto_of_bounded
    (X : ℕ → Points 8) (ε : ℕ → ℝ) (hε0 : ∀ n, 0 < ε n)
    (hε : Tendsto ε atTop (𝓝 0)) (A D : Fin 3 → ℝ)
    (hA : ∀ a : Fin 3,
      Tendsto (fun n => cubeA (X n) a / ε n) atTop (𝓝 (A a)))
    (hD : ∀ a : Fin 3,
      Tendsto (fun n => cubeD (X n) a / Real.sqrt (ε n)) atTop (𝓝 (D a)))
    {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ n (a : Fin 3), |parityR (1 / 3 - ε n) (X n) a / ε n| ≤ K) :
    ∀ a : Fin 3, Tendsto
      (fun n => parityR (1 / 3 - ε n) (X n) a / ε n) atTop
      (𝓝 ((3 / 8 : ℝ) * (D a)^2 - (A a) / 2 - 1)) := by
  intro a
  let Rn : ℕ → ℝ := fun n => parityR (1 / 3 - ε n) (X n) a / ε n
  let An : ℕ → ℝ := fun n => cubeA (X n) a / ε n
  let Dn : ℕ → ℝ := fun n => cubeD (X n) a / Real.sqrt (ε n)
  let Fn : ℕ → ℝ := fun n => (3 / 8 : ℝ) * (Dn n)^2 - An n / 2 - 1
  have hF : Tendsto Fn atTop (𝓝 ((3 / 8 : ℝ) * (D a)^2 - A a / 2 - 1)) := by
    have hDsq : Tendsto (fun n => (Dn n)^2) atTop (𝓝 ((D a)^2)) := (hD a).pow 2
    have hF' : Tendsto (fun n => (3 / 8 : ℝ) * (Dn n)^2 - An n / 2 - 1) atTop
        (𝓝 ((3 / 8 : ℝ) * (D a)^2 - A a / 2 - 1)) :=
      ((tendsto_const_nhds.mul hDsq).sub ((hA a).div_const 2)).sub tendsto_const_nhds
    simpa [Fn] using hF'
  have hdiff_eq : ∀ n, Rn n - Fn n =
      -((3 / 8 : ℝ) * ε n * ((An n)^2 - 4 * (1 + Rn n)^2)) := by
    intro n
    have hεn := hε0 n
    have hsq : (Real.sqrt (ε n))^2 = ε n := Real.sq_sqrt hεn.le
    have hid := scaled_D_identity (X n) a hεn
    have hAn : cubeA (X n) a / ε n = An n := rfl
    have hRn : parityR (1 / 3 - ε n) (X n) a / ε n = Rn n := rfl
    have hDn : cubeD (X n) a / Real.sqrt (ε n) = Dn n := rfl
    rw [hAn, hRn, hDn] at hid
    simp only [Fn]
    field_simp [hεn.ne'] at hid ⊢
    nlinarith [hid, hsq]
  have hA_bound : ∀ᶠ n in atTop, |An n| ≤ |A a| + 1 := by
    have hcont : Tendsto (fun n => |An n|) atTop (𝓝 |A a|) := (hA a).abs
    filter_upwards [hcont.eventually (Iio_mem_nhds
      (show |A a| < |A a| + 1 by linarith))] with n hn
    linarith
  let M : ℝ := max (|A a| + 1) (1 + K)
  have hM0 : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  have hR_bound : ∀ n, |Rn n| ≤ K := fun n => hK n a
  have hbound_event : ∀ᶠ n in atTop,
      |Rn n - Fn n| ≤ ((3 / 8 : ℝ) * (M^2 + 4 * (1 + K)^2)) * ε n := by
    filter_upwards [hA_bound] with n hAn
    have hεn := hε0 n
    have hAnM : |An n| ≤ M := le_trans hAn (le_max_left _ _)
    have hRnM : |Rn n| ≤ 1 + K := le_trans (hR_bound n) (by linarith [le_max_right (|A a| + 1) (1 + K)])
    have hsqAn : (An n)^2 = |An n|^2 := (sq_abs (An n)).symm
    have hsqRn : (Rn n)^2 = |Rn n|^2 := (sq_abs (Rn n)).symm
    have hinside : |(An n)^2 - 4 * (1 + Rn n)^2| ≤ M^2 + 4 * (1 + K)^2 := by
      have h1 : |(An n)^2| ≤ M^2 := by
        rw [abs_of_nonneg (sq_nonneg (An n))]
        have hp := pow_le_pow_left₀ (abs_nonneg (An n)) hAnM 2
        nlinarith [sq_abs (An n)]
      have h2 : |(1 + Rn n)^2| ≤ (1 + K)^2 := by
        rw [abs_of_nonneg (sq_nonneg (1 + Rn n))]
        have h3 : |1 + Rn n| ≤ 1 + K := by
          calc |1 + Rn n| ≤ |1| + |Rn n| := abs_add_le _ _
            _ = 1 + |Rn n| := by rw [abs_one]
            _ ≤ 1 + K := by linarith [hR_bound n]
        have hp := pow_le_pow_left₀ (abs_nonneg (1 + Rn n)) h3 2
        nlinarith [sq_abs (1 + Rn n)]
      have h4 : |4 * (1 + Rn n)^2| ≤ 4 * (1 + K)^2 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
        exact mul_le_mul_of_nonneg_left h2 (by norm_num)
      have hle := abs_add_le ((An n)^2) (-(4 * (1 + Rn n)^2))
      have hrew : (An n)^2 - 4 * (1 + Rn n)^2 =
          (An n)^2 + (-(4 * (1 + Rn n)^2)) := by ring
      rw [hrew]
      have hneg : |-(4 * (1 + Rn n)^2)| = |4 * (1 + Rn n)^2| := abs_neg _
      linarith [hle, h1, h4, hneg]
    rw [hdiff_eq n, abs_neg, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3 / 8), abs_of_nonneg hεn.le]
    have hcoef : 0 ≤ (3 / 8 : ℝ) := by norm_num
    have hεnn : 0 ≤ ε n := hεn.le
    calc (3 / 8 : ℝ) * ε n * |(An n)^2 - 4 * (1 + Rn n)^2|
        ≤ (3 / 8 : ℝ) * ε n * (M^2 + 4 * (1 + K)^2) := by
          gcongr
      _ = ((3 / 8 : ℝ) * (M^2 + 4 * (1 + K)^2)) * ε n := by ring
  have hC : Tendsto (fun n => ((3 / 8 : ℝ) * (M^2 + 4 * (1 + K)^2)) * ε n)
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := ((3 / 8 : ℝ) * (M^2 + 4 * (1 + K)^2)))).mul hε
  have hdiff : Tendsto (fun n => Rn n - Fn n) atTop (𝓝 0) := by
    apply squeeze_zero_norm'
    · filter_upwards [hbound_event] with n hn
      simpa [Real.norm_eq_abs] using hn
    · exact hC
  have hsum : Tendsto (fun n => (Rn n - Fn n) + Fn n) atTop
      (𝓝 (0 + ((3 / 8 : ℝ) * (D a)^2 - A a / 2 - 1))) := hdiff.add hF
  have hR : Tendsto Rn atTop (𝓝 ((3 / 8 : ℝ) * (D a)^2 - A a / 2 - 1)) := by
    simpa [sub_add_cancel] using hsum
  simpa [Rn] using hR

end Sphere.Work.M574.Limit
