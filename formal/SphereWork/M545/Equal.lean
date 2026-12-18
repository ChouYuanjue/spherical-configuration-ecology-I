import SphereWork.M545.Witness
import SphereAudit

/-!
# M545：见证切向量与编码处的内积

全等不变性、见证切向量 `wit` 的切向性、编码各点为单位向量且两两内积小于一（并给出远端
两类内积），以及编码附近原势导数与一阶变分的连续性。
本文件复制自本人已合并的 `SphereWork/M537/` 同名文件（PR #826），删去了推出八个步距二等式
的部分。
-/

noncomputable section
open scoped RealInnerProductSpace
open Filter Topology

namespace Sphere.Work.M545
open Sphere Sphere.Tasks

/-! ## 全等不变性（取自本人 PR #821 中的 `Sym.lean`） -/

theorem energy_shape (f : ℝ → ℝ) {n : ℕ} {X Y : Points n} (h : shape X = shape Y) :
    Energy (dot f) X = Energy (dot f) Y :=
  Sphere.energy_eq_of_shape_eq _ (fun x y => by simp [dot, real_inner_comm x y])
    (fun Q x y => by simp [dot, Q.inner_map_map]) h

theorem capMin_shape {f : ℝ → ℝ} {M : ℝ} {n : ℕ} {X Y : Points n} (hX : capMin f M X)
    (h : shape X = shape Y) : capMin f M Y := by
  obtain ⟨Q, σ, hY⟩ := (shape_eq_iff Y X).mp h.symm
  obtain ⟨⟨hinj, hnorm⟩, hmax, hmin⟩ := hX
  refine ⟨⟨fun i j hij => ?_, fun i => by rw [hY, Q.norm_map, hnorm]⟩, ?_, ?_⟩
  · rw [hY, hY] at hij
    exact σ.injective (hinj (Q.injective hij))
  · intro i j hij
    rw [hY, hY, Q.inner_map_map]
    have hne : σ i ≠ σ j := σ.injective.ne hij.ne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact hmax _ _ h1
    · rw [real_inner_comm]; exact hmax _ _ h1
  · intro Z hZ hZM
    rw [← energy_shape f h]
    exact hmin Z hZ hZM

/-! ## 投影后的见证向量 -/

/-- 投影到切空间。 -/
def vf (i₀ : Fin 8) (X : Points 8) : Points 8 := fun j => wv i₀ j - ⟪wv i₀ j, X j⟫ • X j

theorem vf_tangent {X : Points 8} (hX : ∀ j, ‖X j‖ = 1) (i₀ : Fin 8) : Tangent X (vf i₀ X) := by
  intro j
  unfold vf
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hX j, real_inner_comm]
  ring

theorem ip_self (x : E) : ⟪x, x⟫ = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by rw [ip]; ring

theorem Zv_tangent {Y : Points 8} (hY : ∀ j, ‖Y j‖ = 1) (j : Fin 8) : ⟪Y j, Zv Y j⟫ = 0 := by
  have h2 := ip_self (Y j)
  rw [real_inner_self_eq_norm_sq, hY j] at h2
  rw [ip]
  simp only [Zv, xyz_apply0, xyz_apply1, xyz_apply2]
  linear_combination (Y j 2) * h2

theorem Fv_tangent (Y : Points 8) (j : Fin 8) : ⟪Y j, Fv Y j⟫ = 0 := by
  rw [ip]
  simp only [Fv, xyz_apply0, xyz_apply1, xyz_apply2]
  ring

theorem wit_tangent {Y : Points 8} (hY : ∀ j, ‖Y j‖ = 1) (a b : Fin 8 → ℝ) :
    Tangent Y (wit Y a b) := by
  intro j
  simp only [wit, inner_add_right, real_inner_smul_right, Zv_tangent hY, Fv_tangent]
  ring

theorem optEight_norm (j : Fin 8) : ‖optEight j‖ = 1 := by
  have hz : zq ^ 2 ≤ 1 := by unfold zq; rw [sq_sqrt_q]; linarith [q_bounds.2]
  have hc : cq ^ 2 + cq ^ 2 = 1 := by linarith [cq_sq]
  rw [optEight_ring8]
  exact ring8_norm hz hz hz hz hc j

theorem vf_O (i₀ : Fin 8) : vf i₀ optEight = wv i₀ := by
  funext j
  simp only [vf]
  rw [real_inner_comm, wv, wit_tangent optEight_norm (aS i₀) (bS i₀) j, zero_smul, sub_zero]

theorem q_half' : (1 - codeQ) * (Real.sqrt 2 / 2) = 2 * codeQ := by
  have h := q_mul
  have hs := sqrt2_sq
  linear_combination (-(Real.sqrt 2 / 2)) * h + codeQ * hs

/-! ## 连续性 -/

theorem cont_vf (i₀ : Fin 8) : Continuous (vf i₀) := by
  unfold vf
  fun_prop

theorem cont_edgeD_vf (i₀ i j : Fin 8) : Continuous (fun X => edgeD X (vf i₀ X) i j) := by
  unfold edgeD
  have := cont_vf i₀
  fun_prop

section near
variable {k : ℕ} {f : ℝ → ℝ} {w lam : Fin k → ℝ} {c : ℝ}
  (hf : ∀ t : ℝ, t < 1 → f t = c + ∑ j, w j * expPot (lam j) t)

include hf in
theorem contAt_deriv_f {t : ℝ} (ht : t < 1) : ContinuousAt (deriv f) t := by
  have hev : deriv f =ᶠ[𝓝 t] fun x => ∑ j, w j * lam j * Real.exp (lam j * x) := by
    filter_upwards [Iio_mem_nhds ht] with x hx
    exact deriv_f hf hx
  refine ContinuousAt.congr ?_ hev.symm
  fun_prop

theorem contAt_sum {ι : Type*} {s : Finset ι} {F : ι → Points 8 → ℝ} {x : Points 8}
    (h : ∀ i ∈ s, ContinuousAt (F i) x) : ContinuousAt (fun X => ∑ i ∈ s, F i X) x :=
  tendsto_finsetSum s h

/-- 编码处的全部内积。 -/
theorem code_facts : zq * zq = codeQ ∧ R zq * R zq * cq = 2 * codeQ ∧ zq ^ 2 ≤ 1 ∧
    cq ^ 2 + cq ^ 2 = 1 := by
  have hz2 : zq ^ 2 = codeQ := by unfold zq; rw [sq_sqrt_q]
  refine ⟨by rw [← sq, hz2], ?_, by rw [hz2]; linarith [q_bounds.2], by linarith [cq_sq]⟩
  rw [← sq, Rzq_sq, hz2]
  unfold cq
  exact q_half'

theorem optEight_inner_lt (i j : Fin 8) (hij : i < j) : ⟪optEight i, optEight j⟫ < 1 := by
  obtain ⟨hzz, hRR, hz, hc⟩ := code_facts
  have hq := q_bounds
  rw [optEight_ring8, ip_ring8 hz hz hz hz hc]
  fin_cases i <;> fin_cases j <;> simp at hij <;> simp [tab, Qp, Qm] <;> nlinarith

include hf in
theorem contAt_firstVar_vf (i₀ : Fin 8) :
    ContinuousAt (fun X => firstVar f X (vf i₀ X)) optEight := by
  unfold firstVar
  apply contAt_sum
  intro i _
  apply contAt_sum
  intro j hj
  have hij : i < j := (Finset.mem_filter.mp hj).2
  have h1 : ContinuousAt (fun X : Points 8 => deriv f ⟪X i, X j⟫) optEight := by
    have hc : Continuous (fun X : Points 8 => ⟪X i, X j⟫) := by fun_prop
    exact ContinuousAt.comp (g := deriv f) (f := fun X : Points 8 => ⟪X i, X j⟫)
      (x := optEight) (contAt_deriv_f hf (optEight_inner_lt i j hij)) hc.continuousAt
  exact h1.mul (cont_edgeD_vf i₀ i j).continuousAt

end near

/-! ## 编码处的远端内积 -/

theorem far_O (i : Fin 8) : ⟪optEight i, optEight (i + 3)⟫ = -3 * codeQ ∧
    ⟪optEight i, optEight (i + 4)⟫ = 2 * codeQ - 1 := by
  obtain ⟨hzz, hRR, hz, hc⟩ := code_facts
  have hz2 : zq ^ 2 = codeQ := by rw [sq, hzz]
  rw [optEight_ring8, ip_ring8 hz hz hz hz hc, ip_ring8 hz hz hz hz hc]
  fin_cases i <;> simp [tab, Qm] <;> constructor <;> linarith

/-! ## 编码附近的符号 -/

theorem edgeD_symm {n : ℕ} (X v : Points n) (i j : Fin n) : edgeD X v i j = edgeD X v j i := by
  unfold edgeD
  rw [real_inner_comm (v i), real_inner_comm (X i)]
  ring

theorem near_far : ∀ᶠ X in 𝓝 optEight, ∀ i : Fin 8,
    ⟪X i, X (i + 3)⟫ < codeQ ∧ ⟪X i, X (i + 4)⟫ < codeQ := by
  have hq := q_bounds
  refine Filter.eventually_all.mpr fun i => ?_
  have h3 : Continuous (fun X : Points 8 => ⟪X i, X (i + 3)⟫) := by fun_prop
  have h4 : Continuous (fun X : Points 8 => ⟪X i, X (i + 4)⟫) := by fun_prop
  obtain ⟨e3, e4⟩ := far_O i
  have a3 := h3.continuousAt.eventually_lt continuousAt_const
    (show ⟪optEight i, optEight (i + 3)⟫ < codeQ by rw [e3]; linarith)
  have a4 := h4.continuousAt.eventually_lt continuousAt_const
    (show ⟪optEight i, optEight (i + 4)⟫ < codeQ by rw [e4]; linarith)
  filter_upwards [a3, a4] with X h1 h2
  exact ⟨h1, h2⟩


end Sphere.Work.M545
