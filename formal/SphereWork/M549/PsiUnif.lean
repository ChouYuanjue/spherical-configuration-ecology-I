/- Adapted from SphereWork/M537/PsiUnif.lean by @Fenyutanchan,
   Phat-137/spherical-configuration-ecology-I #826, CC BY-NC 4.0.
   Source tree 49a0b18657115d659975d253bac5a0cf8c05683c.
   M549 uses local names and imports. -/
import SphereWork.M549.PsiPos

/-!
# M537：`Ψ` 在编码附近一致为正

`Ψ` 关于点组与水平轴 `(k₁, k₂)` 联合连续（`f'`、`f''` 在小于一处连续，其余为多项式）。
单位圆紧致，编码处 `Ψ` 在单位圆上取正的最小值 `m`，于是在编码附近对所有水平单位轴都有 `Ψ > m/2`。
-/

noncomputable section
open scoped RealInnerProductSpace
open Filter Topology

namespace Sphere.Proofs.M549Work
open Sphere Sphere.Tasks

/-- 单位圆。 -/
def circ : Set (ℝ × ℝ) := {k | k.1 ^ 2 + k.2 ^ 2 = 1}

theorem circ_compact : IsCompact circ := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_eq (by fun_prop) continuous_const
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun k hk => ?_⟩
    have h : k.1 ^ 2 + k.2 ^ 2 = 1 := hk
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Real.norm_eq_abs,
      Real.norm_eq_abs]
    constructor
    · exact abs_le.mpr ⟨by nlinarith [sq_nonneg k.2], by nlinarith [sq_nonneg k.2]⟩
    · exact abs_le.mpr ⟨by nlinarith [sq_nonneg k.1], by nlinarith [sq_nonneg k.1]⟩

/-! ## 连续性 -/

theorem cont_kx : Continuous (fun p : ℝ × ℝ × E => kx p.1 p.2.1 p.2.2) := by
  unfold kx xyz; fun_prop

theorem cont_kv : Continuous (fun p : ℝ × ℝ => kv p.1 p.2) := by
  unfold kv xyz; fun_prop

/-- 点组与轴的联合变量。 -/
abbrev PK := Points 8 × (ℝ × ℝ)

theorem cont_kxW (j : Fin 8) : Continuous (fun z : PK => kx z.2.1 z.2.2 (z.1 j)) :=
  cont_kx.comp (f := fun z : PK => (z.2.1, z.2.2, z.1 j)) (by fun_prop)

theorem cont_Dk (i j : Fin 8) : Continuous (fun z : PK => Dk z.2.1 z.2.2 z.1 i j) := by
  have hi : Continuous (fun z : PK => z.1 i) := by fun_prop
  have hj : Continuous (fun z : PK => z.1 j) := by fun_prop
  have h1 : Continuous (fun z : PK => ⟪z.1 i, kx z.2.1 z.2.2 (z.1 j)⟫) := hi.inner (cont_kxW j)
  have h2 : Continuous (fun z : PK => ⟪z.1 j, kx z.2.1 z.2.2 (z.1 i)⟫) := hj.inner (cont_kxW i)
  have h0 : Continuous (fun _ : PK => (0 : ℝ)) := continuous_const
  unfold Dk
  exact Continuous.if_const _ h1 (Continuous.if_const _ h2 h0)

theorem cont_DDk (i j : Fin 8) : Continuous (fun z : PK => DDk z.2.1 z.2.2 z.1 i j) := by
  have hi : Continuous (fun z : PK => z.1 i) := by fun_prop
  have hj : Continuous (fun z : PK => z.1 j) := by fun_prop
  have hk : Continuous (fun z : PK => kv z.2.1 z.2.2) :=
    cont_kv.comp (f := fun z : PK => (z.2.1, z.2.2)) (by fun_prop)
  have h1 : Continuous (fun z : PK =>
      ⟪kv z.2.1 z.2.2, z.1 i⟫ * ⟪kv z.2.1 z.2.2, z.1 j⟫ - ⟪z.1 i, z.1 j⟫) :=
    ((hk.inner hi).mul (hk.inner hj)).sub (hi.inner hj)
  have h0 : Continuous (fun _ : PK => (0 : ℝ)) := continuous_const
  unfold DDk
  exact Continuous.if_const _ h0 h1

theorem contAt_sumPK {ι : Type*} {s : Finset ι} {F : ι → PK → ℝ} {x : PK}
    (h : ∀ i ∈ s, ContinuousAt (F i) x) : ContinuousAt (fun X => ∑ i ∈ s, F i X) x :=
  tendsto_finsetSum s h

section cont
variable {k : ℕ} {f : ℝ → ℝ} {w lam : Fin k → ℝ} {c : ℝ}
  (hf : ∀ t : ℝ, t < 1 → f t = c + ∑ j, w j * expPot (lam j) t)
include hf

theorem contAt_deriv2_f {t : ℝ} (ht : t < 1) : ContinuousAt (iteratedDeriv 2 f) t := by
  have hev : iteratedDeriv 2 f =ᶠ[𝓝 t] fun x => ∑ j, w j * lam j ^ 2 * Real.exp (lam j * x) := by
    filter_upwards [Iio_mem_nhds ht] with x hx
    exact deriv2_f hf hx
  refine ContinuousAt.congr ?_ hev.symm
  fun_prop

/-- `Ψ` 关于点组与轴联合连续。 -/
theorem contAt_PsiK (k0 : ℝ × ℝ) :
    ContinuousAt (fun z : PK => Psi f z.2.1 z.2.2 z.1) (optEight, k0) := by
  simp only [Psi_eq]
  apply contAt_sumPK
  intro i _
  apply contAt_sumPK
  intro j hj
  have hij : i < j := (Finset.mem_filter.mp hj).2
  have hlt := optEight_inner_lt i j hij
  have hG : Continuous (fun z : PK => ⟪z.1 i, z.1 j⟫) := by fun_prop
  have h2 : ContinuousAt (fun z : PK => iteratedDeriv 2 f ⟪z.1 i, z.1 j⟫) (optEight, k0) :=
    ContinuousAt.comp (g := iteratedDeriv 2 f) (f := fun z : PK => ⟪z.1 i, z.1 j⟫)
      (x := (optEight, k0)) (contAt_deriv2_f hf hlt) hG.continuousAt
  have h1 : ContinuousAt (fun z : PK => deriv f ⟪z.1 i, z.1 j⟫) (optEight, k0) :=
    ContinuousAt.comp (g := deriv f) (f := fun z : PK => ⟪z.1 i, z.1 j⟫)
      (x := (optEight, k0)) (contAt_deriv_f hf hlt) hG.continuousAt
  exact (h2.mul ((cont_Dk i j).continuousAt.pow 2)).add (h1.mul (cont_DDk i j).continuousAt)

end cont

/-! ## 一致下界 -/

section unif
variable {k : ℕ} {f : ℝ → ℝ} {w lam : Fin k → ℝ} {c : ℝ}
  (hM535 : M535) (hM519 : M519)
  (hf : ∀ t : ℝ, t < 1 → f t = c + ∑ j, w j * expPot (lam j) t)
  (hpos : ∀ j, 0 < w j ∧ 0 < lam j) (hk0 : 0 < k)
include hM535 hM519 hf hpos hk0

theorem Psi_unif : ∃ m : ℝ, 0 < m ∧ ∀ᶠ W in 𝓝 optEight, ∀ k1 k2 : ℝ, k1 ^ 2 + k2 ^ 2 = 1 →
    m < Psi f k1 k2 W := by
  have hne : circ.Nonempty := ⟨(1, 0), by simp [circ]⟩
  have hcont : ContinuousOn (fun k : ℝ × ℝ => Psi f k.1 k.2 optEight) circ := by
    intro k0 _
    have := contAt_PsiK hf k0
    have hc : Continuous fun k : ℝ × ℝ => ((optEight, k) : PK) := by fun_prop
    exact (this.comp (f := fun k : ℝ × ℝ => ((optEight, k) : PK))
      hc.continuousAt).continuousWithinAt
  obtain ⟨k0, hk0c, hmin⟩ := circ_compact.exists_isMinOn hne hcont
  set m := Psi f k0.1 k0.2 optEight with hm
  have hmpos : 0 < m := Psi_O_pos hM535 hM519 hf hpos hk0 hk0c
  refine ⟨m / 2, by linarith, ?_⟩
  have key : ∀ y ∈ circ, ∀ᶠ z : PK in 𝓝 (optEight, y), m / 2 < Psi f z.2.1 z.2.2 z.1 := by
    intro y hy
    have h1 : m ≤ Psi f y.1 y.2 optEight := hmin hy
    exact continuousAt_const.eventually_lt (contAt_PsiK hf y)
      (show m / 2 < Psi f y.1 y.2 optEight by linarith)
  have := circ_compact.eventually_forall_of_forall_eventually
    (P := fun W k => m / 2 < Psi f k.1 k.2 W) key
  filter_upwards [this] with W hW k1 k2 hk
  exact hW (k1, k2) hk

end unif

end Sphere.Proofs.M549Work
