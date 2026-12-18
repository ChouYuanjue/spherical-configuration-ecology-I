import SphereWork.M541.B.Solve

/-!
# M541（B）：两个方向的移动

在编码点附近，能量关于 `x = u + v`（`y` 固定）与 `y = u - v`（`x` 固定）都是偶函数且二阶导数为负，
故 `x, y ≥ 0` 时沿 `(u, v) ↦ (u + d, v + d)` 或 `(u + d, v - d)` 移动严格降低能量。
移动后的点仍满足内积上界：被移动的近端边若原有余量则仍不超过 `M`，另一条近端边不增，
其余跨环正号边由单调性控制。
本文件复制自本人已合并的 `SphereWork/M538/` 同名文件（PR #820）。
-/

noncomputable section
open Filter Topology

namespace Sphere.Work.M541.B
open Sphere Sphere.Tasks

/-! ## 能量的对称 -/

theorem F_swap (f : ℝ → ℝ) (M u v ψ : ℝ) : F f (M, v, u, ψ) = F f (M, u, v, ψ) :=
  energy_shape f (shape_swap M u v ψ)

theorem F_negswap (f : ℝ → ℝ) (M u v ψ : ℝ) : F f (M, -v, -u, ψ) = F f (M, u, v, ψ) := by
  rw [← F_swap f M u v ψ]
  exact energy_shape f (shape_neg M v u ψ)

theorem line_wx (M a b ψ t : ℝ) : ((M, a, b, ψ) : P4) + t • wx = (M, a + t / 2, b + t / 2, ψ) := by
  simp only [wx, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl)) <;> simp <;> ring

theorem line_wy (M a b ψ t : ℝ) :
    ((M, a, b, ψ) : P4) + t • wy = (M, a + t / 2, b - t / 2, ψ) := by
  simp only [wy, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl)) <;> simp <;> ring

theorem dist_base_lt {p : P4} {ε : ℝ} (h1 : |p.1 - codeQ| < ε) (h2 : |p.2.1| < ε)
    (h3 : |p.2.2.1| < ε) (h4 : |p.2.2.2| < ε) : dist p base < ε := by
  obtain ⟨M, u, v, ψ⟩ := p
  simp only [base, Prod.dist_eq, Real.dist_eq, sub_zero] at *
  exact max_lt h1 (max_lt h2 (max_lt h3 h4))

/-! ## 严格下降 -/

section descent
variable {f : ℝ → ℝ} {ε : ℝ}

/-- 局部条件：光滑球与两个方向的负二阶导数。 -/
structure LocalOK (f : ℝ → ℝ) (ε : ℝ) : Prop where
  pos : 0 < ε
  le : ε ≤ 1 / 2
  good : ∀ p, dist p base < ε → Good (hA p) (hB p) (hH p) (hE p) (hC p) (hS p)
  smooth : ContDiffOn ℝ 2 (F f) (Metric.ball base ε)
  negx : ∀ p, dist p base < ε → fderiv ℝ (fderiv ℝ (F f)) p wx wx < 0
  negy : ∀ p, dist p base < ε → fderiv ℝ (fderiv ℝ (F f)) p wy wy < 0

theorem move_x (hL : LocalOK f ε) {M u v ψ d : ℝ} (hM : |M - codeQ| < ε / 8)
    (hu : |u| < ε / 8) (hv : |v| < ε / 8) (hψ : |ψ| < ε / 8) (hv0 : 0 ≤ v) (hvu : v ≤ u)
    (hd : 0 < d) (hd' : d < ε / 8) :
    F f (M, u + d, v + d, ψ) < F f (M, u, v, ψ) := by
  have hε := hL.pos
  set r := ε / 2 with hr
  set p0 : P4 := (M, (u - v) / 2, (v - u) / 2, ψ) with hp0
  have hu' := abs_lt.mp hu; have hv' := abs_lt.mp hv
  have hseg : ∀ t ∈ Set.Icc (-r) r, p0 + t • wx ∈ Metric.ball base ε := by
    intro t ht
    rw [Metric.mem_ball, hp0, line_wx]
    apply dist_base_lt <;> simp only <;> rw [abs_lt] <;> constructor <;>
      linarith [ht.1, ht.2, abs_lt.mp hM, abs_lt.mp hψ]
  have hneg : ∀ t ∈ Set.Icc 0 r, fderiv ℝ (fderiv ℝ (F f)) (p0 + t • wx) wx wx < 0 := by
    intro t ht
    exact hL.negx _ (hseg t ⟨by linarith [ht.1], ht.2⟩)
  have heven : ∀ t : ℝ, F f (p0 + (-t) • wx) = F f (p0 + t • wx) := by
    intro t
    have e1 : p0 + (-t) • wx = (M, -((v - u) / 2 + t / 2), -((u - v) / 2 + t / 2), ψ) := by
      rw [hp0, line_wx]
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl)) <;> simp <;> ring
    have e2 : p0 + t • wx = (M, (u - v) / 2 + t / 2, (v - u) / 2 + t / 2, ψ) := by
      rw [hp0, line_wx]
    rw [e1, e2]
    exact F_negswap f M _ _ ψ
  have hanti := strictAnti_of_D2 hL.smooth Metric.isOpen_ball (by positivity) hseg hneg heven
  have hx0 : 0 ≤ u + v := by linarith
  have h1 : u + v ∈ Set.Icc 0 r := ⟨hx0, by linarith⟩
  have h2 : u + v + 2 * d ∈ Set.Icc 0 r := ⟨by linarith, by linarith⟩
  have := hanti h1 h2 (by linarith)
  simp only [hp0, line_wx] at this
  convert this using 2 <;> refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl)) <;> simp <;> ring

theorem move_y (hL : LocalOK f ε) {M u v ψ d : ℝ} (hM : |M - codeQ| < ε / 8)
    (hu : |u| < ε / 8) (hv : |v| < ε / 8) (hψ : |ψ| < ε / 8) (hvu : v ≤ u)
    (hd : 0 < d) (hd' : d < ε / 8) :
    F f (M, u + d, v - d, ψ) < F f (M, u, v, ψ) := by
  have hε := hL.pos
  set r := ε / 2 with hr
  set p0 : P4 := (M, (u + v) / 2, (u + v) / 2, ψ) with hp0
  have hu' := abs_lt.mp hu; have hv' := abs_lt.mp hv
  have hseg : ∀ t ∈ Set.Icc (-r) r, p0 + t • wy ∈ Metric.ball base ε := by
    intro t ht
    rw [Metric.mem_ball, hp0, line_wy]
    apply dist_base_lt <;> simp only <;> rw [abs_lt] <;> constructor <;>
      linarith [ht.1, ht.2, abs_lt.mp hM, abs_lt.mp hψ]
  have hneg : ∀ t ∈ Set.Icc 0 r, fderiv ℝ (fderiv ℝ (F f)) (p0 + t • wy) wy wy < 0 := by
    intro t ht
    exact hL.negy _ (hseg t ⟨by linarith [ht.1], ht.2⟩)
  have heven : ∀ t : ℝ, F f (p0 + (-t) • wy) = F f (p0 + t • wy) := by
    intro t
    have e1 : p0 + (-t) • wy = (M, (u + v) / 2 - t / 2, (u + v) / 2 + t / 2, ψ) := by
      rw [hp0, line_wy]
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl)) <;> simp <;> ring
    have e2 : p0 + t • wy = (M, (u + v) / 2 + t / 2, (u + v) / 2 - t / 2, ψ) := by
      rw [hp0, line_wy]
    rw [e1, e2]
    exact F_swap f M _ _ ψ
  have hanti := strictAnti_of_D2 hL.smooth Metric.isOpen_ball (by positivity) hseg hneg heven
  have hy0 : 0 ≤ u - v := by linarith
  have h1 : u - v ∈ Set.Icc 0 r := ⟨hy0, by linarith⟩
  have h2 : u - v + 2 * d ∈ Set.Icc 0 r := ⟨by linarith, by linarith⟩
  have := hanti h1 h2 (by linarith)
  simp only [hp0, line_wy] at this
  convert this using 2 <;> refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl)) <;> simp <;> ring

end descent

end Sphere.Work.M541.B
