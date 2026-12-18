/- Adapted from SphereWork/M537/Spec.lean by @Fenyutanchan,
   Phat-137/spherical-configuration-ecology-I #826, CC BY-NC 4.0.
   Source tree 49a0b18657115d659975d253bac5a0cf8c05683c.
   M549 uses local names and imports. -/
import SphereWork.M549.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# M537：有限正谱的原子分解

在 `t < 1` 上 `f = c + ∑ w_j e^{λ_j t}`，故 `f' = ∑ w_j λ_j softExp'_{λ_j}`，
`f'' = ∑ w_j λ_j softExp''_{λ_j}`。于是构型上的一阶、二阶变分都按原子线性分解。
由 M535，编码处 `firstVar f = -β_f ∑ edgeD (i, i+2)`，其中 `β_f = ∑ w_j λ_j eightBeta λ_j > 0`；
半转奇方向上的约束二阶型为各原子 `oddCurvature` 的正组合。
-/

noncomputable section
open scoped RealInnerProductSpace
open Filter Topology

namespace Sphere.Proofs.M549Work
open Sphere Sphere.Tasks

/-! ## 光滑代表 -/

theorem hasDerivAt_exp_mul (s t : ℝ) :
    HasDerivAt (fun x => Real.exp (s * x)) (Real.exp (s * t) * s) t := by
  have h1 : HasDerivAt (fun x => s * x) s t := by simpa using (hasDerivAt_id' t).const_mul s
  exact h1.exp

section gsum
variable {k : ℕ} (w lam : Fin k → ℝ) (c : ℝ)

/-- 有限指数和。 -/
def gsum (t : ℝ) : ℝ := c + ∑ j, w j * Real.exp (lam j * t)

theorem hasDerivAt_gsum (t : ℝ) :
    HasDerivAt (gsum w lam c) (∑ j, w j * lam j * Real.exp (lam j * t)) t := by
  unfold gsum
  have : HasDerivAt (fun t => ∑ j, w j * Real.exp (lam j * t))
      (∑ j, w j * (Real.exp (lam j * t) * lam j)) t := by
    apply HasDerivAt.fun_sum
    intro j _
    exact (hasDerivAt_exp_mul (lam j) t).const_mul (w j)
  convert this.const_add c using 1
  refine Finset.sum_congr rfl fun j _ => by ring

theorem deriv_gsum : deriv (gsum w lam c) = fun t => ∑ j, w j * lam j * Real.exp (lam j * t) :=
  funext fun t => (hasDerivAt_gsum w lam c t).deriv

theorem hasDerivAt_dgsum (t : ℝ) :
    HasDerivAt (fun t => ∑ j, w j * lam j * Real.exp (lam j * t))
      (∑ j, w j * lam j ^ 2 * Real.exp (lam j * t)) t := by
  have : HasDerivAt (fun t => ∑ j, w j * lam j * Real.exp (lam j * t))
      (∑ j, w j * lam j * (Real.exp (lam j * t) * lam j)) t := by
    apply HasDerivAt.fun_sum
    intro j _
    exact (hasDerivAt_exp_mul (lam j) t).const_mul (w j * lam j)
  convert this using 1
  refine Finset.sum_congr rfl fun j _ => by ring

end gsum

/-! ## `softExp` 的导数 -/

theorem hasDerivAt_softExp {s : ℝ} (hs : s ≠ 0) (t : ℝ) :
    HasDerivAt (softExp s) (Real.exp (s * t)) t := by
  unfold softExp
  have h := (hasDerivAt_exp_mul s t).sub_const 1
  convert h.div_const s using 1
  field_simp

theorem deriv_softExp {s : ℝ} (hs : s ≠ 0) : deriv (softExp s) = fun t => Real.exp (s * t) :=
  funext fun t => (hasDerivAt_softExp hs t).deriv

theorem deriv2_softExp {s : ℝ} (hs : s ≠ 0) (t : ℝ) :
    iteratedDeriv 2 (softExp s) t = s * Real.exp (s * t) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_softExp hs, (hasDerivAt_exp_mul s t).deriv]
  ring

/-! ## 有限正谱 -/

section fs
variable {k : ℕ} {f : ℝ → ℝ} {w lam : Fin k → ℝ} {c : ℝ}
  (hf : ∀ t : ℝ, t < 1 → f t = c + ∑ j, w j * expPot (lam j) t)
include hf

theorem f_eq_near {t : ℝ} (ht : t < 1) : f =ᶠ[𝓝 t] gsum w lam c := by
  filter_upwards [Iio_mem_nhds ht] with x hx
  rw [hf x hx]
  rfl

theorem hasDerivAt_f {t : ℝ} (ht : t < 1) :
    HasDerivAt f (∑ j, w j * lam j * Real.exp (lam j * t)) t :=
  (hasDerivAt_gsum w lam c t).congr_of_eventuallyEq (f_eq_near hf ht)

theorem deriv_f {t : ℝ} (ht : t < 1) : deriv f t = ∑ j, w j * lam j * Real.exp (lam j * t) :=
  (hasDerivAt_f hf ht).deriv

theorem deriv2_f {t : ℝ} (ht : t < 1) :
    iteratedDeriv 2 f t = ∑ j, w j * lam j ^ 2 * Real.exp (lam j * t) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hev : deriv f =ᶠ[𝓝 t] fun x => ∑ j, w j * lam j * Real.exp (lam j * x) := by
    filter_upwards [Iio_mem_nhds ht] with x hx
    exact deriv_f hf hx
  rw [hev.deriv_eq]
  exact (hasDerivAt_dgsum w lam t).deriv

variable (hl : ∀ j, 0 < lam j)
include hl

theorem deriv_f_atoms {t : ℝ} (ht : t < 1) :
    deriv f t = ∑ j, w j * lam j * deriv (softExp (lam j)) t := by
  rw [deriv_f hf ht]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [deriv_softExp (hl j).ne']

theorem deriv2_f_atoms {t : ℝ} (ht : t < 1) :
    iteratedDeriv 2 f t = ∑ j, w j * lam j * iteratedDeriv 2 (softExp (lam j)) t := by
  rw [deriv2_f hf ht]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [deriv2_softExp (hl j).ne']
  ring

/-- 一阶变分按原子分解。 -/
theorem firstVar_atoms {n : ℕ} {X : Points n} (hX : ∀ i j, i < j → ⟪X i, X j⟫ < 1)
    (v : Points n) :
    firstVar f X v = ∑ l, w l * lam l * firstVar (softExp (lam l)) X v := by
  unfold firstVar
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hij : i < j := (Finset.mem_filter.mp hj).2
  rw [deriv_f_atoms hf hl (hX i j hij), Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => by ring

/-- 二阶变分按原子分解。 -/
theorem secondVar_atoms {n : ℕ} {X : Points n} (hX : ∀ i j, i < j → ⟪X i, X j⟫ < 1)
    (v : Points n) :
    secondVar f X v = ∑ l, w l * lam l * secondVar (softExp (lam l)) X v := by
  unfold secondVar
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hij : i < j := (Finset.mem_filter.mp hj).2
  rw [deriv_f_atoms hf hl (hX i j hij), deriv2_f_atoms hf hl (hX i j hij), Finset.sum_mul,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => by ring

end fs

end Sphere.Proofs.M549Work
