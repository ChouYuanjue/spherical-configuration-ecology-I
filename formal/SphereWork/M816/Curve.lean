import SphereWork.M816.Setup

/-!
# M816：保持约束的曲线

固定 `e`，把第三个投影在镜面内转动角 `t`：`P₃(t) = cos t p₃ + sin t (u × p₃)`。
前两个投影之和 `M(t) = -e/2 - P₃(t)` 随之确定，取
`P₁, P₂ = M/2 ± ν(t) (u × M)`，`ν(t)² = (r² - |M|²/4)/|M|²`，
则三个投影长度仍为 `r`、和仍为 `-e/2`，且 `t = 0` 时回到原投影。
沿这条曲线七点仍是中心化、以 `u` 为镜面、各点法向高度不变的构型。
-/

noncomputable section
open scoped RealInnerProductSpace Topology

namespace Sphere.Work.M816
open Sphere Sphere.Tasks

/-- 曲线需要的数据。 -/
structure Hyp (e p1 p2 p3 u : E) (r : ℝ) : Prop where
  huu : ⟪u, u⟫ = 1
  heu : ⟪e, u⟫ = 0
  h1u : ⟪p1, u⟫ = 0
  h2u : ⟪p2, u⟫ = 0
  h3u : ⟪p3, u⟫ = 0
  hee : ⟪e, e⟫ = 1
  h11 : ⟪p1, p1⟫ = r ^ 2
  h22 : ⟪p2, p2⟫ = r ^ 2
  h33 : ⟪p3, p3⟫ = r ^ 2
  hsum : e + (2 : ℝ) • (p1 + p2 + p3) = 0
  hm : p1 + p2 ≠ 0
  d12 : p1 ≠ p2

/-- 第三个投影的转动。 -/
def P3t (u p3 : E) (t : ℝ) : E := Real.cos t • p3 + Real.sin t • cross u p3

/-- 前两个投影之和。 -/
def Mt (e u p3 : E) (t : ℝ) : E := (-(1 / 2 : ℝ)) • e - P3t u p3 t

/-- `u × M(t)` 的显式形式。 -/
def JMt (e u p3 : E) (t : ℝ) : E :=
  (-(1 / 2 : ℝ)) • cross u e - Real.cos t • cross u p3 + Real.sin t • p3

def Nt (e u p3 : E) (t : ℝ) : ℝ := ⟪Mt e u p3 t, Mt e u p3 t⟫

def Rt (r : ℝ) (e u p3 : E) (t : ℝ) : ℝ := (r ^ 2 - Nt e u p3 t / 4) / Nt e u p3 t

def nut (lam r : ℝ) (e u p3 : E) (t : ℝ) : ℝ :=
  lam / 2 * Real.sqrt (Rt r e u p3 t / Rt r e u p3 0)

def P1t (lam r : ℝ) (e u p3 : E) (t : ℝ) : E :=
  (1 / 2 : ℝ) • Mt e u p3 t + nut lam r e u p3 t • JMt e u p3 t

def P2t (lam r : ℝ) (e u p3 : E) (t : ℝ) : E :=
  (1 / 2 : ℝ) • Mt e u p3 t - nut lam r e u p3 t • JMt e u p3 t

/-- 前两个投影之差在 `u × (p₁ + p₂)` 方向上的系数。 -/
def lamOf (p1 p2 u : E) : ℝ := ⟪p1 - p2, cross u (p1 + p2)⟫ / ⟪p1 + p2, p1 + p2⟫

/-- 曲线。 -/
def curve (e p1 p2 p3 u : E) (r h : ℝ) (t : ℝ) : Points 7 :=
  canon e (P1t (lamOf p1 p2 u) r e u p3 t) (P2t (lamOf p1 p2 u) r e u p3 t) (P3t u p3 t) u h

section facts

variable {e p1 p2 p3 u : E} {r : ℝ}

theorem JMt_eq (H : Hyp e p1 p2 p3 u r) (t : ℝ) : cross u (Mt e u p3 t) = JMt e u p3 t := by
  simp only [Mt, P3t, JMt, cross_sub, cross_add, cross_smul, cross_cross H.huu H.h3u]
  module

theorem P3t_u (H : Hyp e p1 p2 p3 u r) (t : ℝ) : ⟪P3t u p3 t, u⟫ = 0 := by
  simp only [P3t, inner_add_left, real_inner_smul_left, H.h3u, cross_u]; ring

theorem Mt_u (H : Hyp e p1 p2 p3 u r) (t : ℝ) : ⟪Mt e u p3 t, u⟫ = 0 := by
  simp only [Mt, inner_sub_left, real_inner_smul_left, H.heu, P3t_u H]; ring

theorem JMt_u (H : Hyp e p1 p2 p3 u r) (t : ℝ) : ⟪JMt e u p3 t, u⟫ = 0 := by
  rw [← JMt_eq H]; exact cross_u u _

theorem P3t_norm (H : Hyp e p1 p2 p3 u r) (t : ℝ) : ⟪P3t u p3 t, P3t u p3 t⟫ = r ^ 2 := by
  have h1 : ⟪cross u p3, cross u p3⟫ = r ^ 2 := by rw [cross_norm H.huu H.h3u, H.h33]
  have h2 : ⟪p3, cross u p3⟫ = 0 := by rw [real_inner_comm]; exact cross_f u p3
  have h3 : ⟪cross u p3, p3⟫ = 0 := cross_f u p3
  simp only [P3t, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    H.h33, h1, h2, h3]
  have := Real.cos_sq_add_sin_sq t
  linear_combination r ^ 2 * this

theorem Nt_eq (H : Hyp e p1 p2 p3 u r) (t : ℝ) :
    Nt e u p3 t = 1 / 4 + r ^ 2 + Real.cos t * ⟪e, p3⟫ + Real.sin t * ⟪e, cross u p3⟫ := by
  have hn := P3t_norm H t
  simp only [Nt, Mt] at *
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, H.hee, hn,
    real_inner_comm e (P3t u p3 t)]
  simp only [P3t, inner_add_right, real_inner_smul_right]
  ring

theorem Mt_JMt (H : Hyp e p1 p2 p3 u r) (t : ℝ) : ⟪Mt e u p3 t, JMt e u p3 t⟫ = 0 := by
  rw [← JMt_eq H, real_inner_comm]; exact cross_f u _

theorem JMt_norm (H : Hyp e p1 p2 p3 u r) (t : ℝ) :
    ⟪JMt e u p3 t, JMt e u p3 t⟫ = Nt e u p3 t := by
  rw [← JMt_eq H, cross_norm H.huu (Mt_u H t)]; rfl

theorem P3t_zero : P3t u p3 0 = p3 := by
  simp [P3t]

theorem Mt_zero (H : Hyp e p1 p2 p3 u r) : Mt e u p3 0 = p1 + p2 := by
  have hs := H.hsum
  simp only [Mt, P3t_zero]
  have : e = (-2 : ℝ) • (p1 + p2 + p3) := by
    rw [eq_neg_of_add_eq_zero_left hs]; module
  rw [this]; module

theorem Nt_zero (H : Hyp e p1 p2 p3 u r) : Nt e u p3 0 = ⟪p1 + p2, p1 + p2⟫ := by
  simp only [Nt, Mt_zero H]

theorem Nt_zero_pos (H : Hyp e p1 p2 p3 u r) : 0 < Nt e u p3 0 := by
  rw [Nt_zero H]
  exact real_inner_self_pos.mpr H.hm

theorem diff_sq (H : Hyp e p1 p2 p3 u r) :
    ⟪p1 - p2, p1 - p2⟫ = 4 * r ^ 2 - ⟪p1 + p2, p1 + p2⟫ := by
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, H.h11, H.h22,
    real_inner_comm p1 p2]
  ring

theorem Rt_zero_pos (H : Hyp e p1 p2 p3 u r) : 0 < Rt r e u p3 0 := by
  have hN := Nt_zero_pos H
  have hd : 0 < ⟪p1 - p2, p1 - p2⟫ := real_inner_self_pos.mpr (sub_ne_zero.mpr H.d12)
  rw [diff_sq H, ← Nt_zero H] at hd
  unfold Rt
  apply div_pos _ hN
  linarith

/-- `p₁ - p₂ = λ (u × (p₁ + p₂))`。 -/
theorem lam_eq (H : Hyp e p1 p2 p3 u r) :
    lamOf p1 p2 u • cross u (p1 + p2) = p1 - p2 := by
  have hmu : ⟪p1 + p2, u⟫ = 0 := by rw [inner_add_left, H.h1u, H.h2u, add_zero]
  have hz : ⟪p1 - p2, p1 + p2⟫ = 0 := by
    simp only [inner_add_right, inner_sub_left, H.h11, H.h22, real_inner_comm p1 p2]
    ring
  have hzu : ⟪p1 - p2, u⟫ = 0 := by rw [inner_sub_left, H.h1u, H.h2u, sub_zero]
  have key := frame_expand H.huu hmu (p1 - p2)
  rw [hz, hzu, zero_smul, zero_add, mul_zero, zero_smul, add_zero] at key
  have hN : ⟪p1 + p2, p1 + p2⟫ ≠ 0 := (real_inner_self_pos.mpr H.hm).ne'
  unfold lamOf
  rw [div_eq_inv_mul, mul_smul, ← key, smul_smul, inv_mul_cancel₀ hN, one_smul]

theorem lam_sq (H : Hyp e p1 p2 p3 u r) : (lamOf p1 p2 u / 2) ^ 2 = Rt r e u p3 0 := by
  have hmu : ⟪p1 + p2, u⟫ = 0 := by rw [inner_add_left, H.h1u, H.h2u, add_zero]
  have hl := lam_eq H
  have hnorm : ⟪p1 - p2, p1 - p2⟫ = lamOf p1 p2 u ^ 2 * ⟪p1 + p2, p1 + p2⟫ := by
    rw [← hl, real_inner_smul_left, real_inner_smul_right, cross_norm H.huu hmu]; ring
  rw [diff_sq H] at hnorm
  have hN := Nt_zero_pos H
  unfold Rt
  rw [Nt_zero H] at hN ⊢
  field_simp
  linarith

theorem nut_zero (H : Hyp e p1 p2 p3 u r) : nut (lamOf p1 p2 u) r e u p3 0 = lamOf p1 p2 u / 2 := by
  unfold nut
  rw [div_self (Rt_zero_pos H).ne', Real.sqrt_one, mul_one]

theorem lam_half (H : Hyp e p1 p2 p3 u r) :
    (lamOf p1 p2 u / 2) • cross u (p1 + p2) = (1 / 2 : ℝ) • (p1 - p2) := by
  rw [← lam_eq H, smul_smul]; congr 1; ring

theorem P1t_zero (H : Hyp e p1 p2 p3 u r) : P1t (lamOf p1 p2 u) r e u p3 0 = p1 := by
  unfold P1t
  rw [nut_zero H, ← JMt_eq H, Mt_zero H, lam_half H]
  module

theorem P2t_zero (H : Hyp e p1 p2 p3 u r) : P2t (lamOf p1 p2 u) r e u p3 0 = p2 := by
  unfold P2t
  rw [nut_zero H, ← JMt_eq H, Mt_zero H, lam_half H]
  module

theorem curve_zero (H : Hyp e p1 p2 p3 u r) (h : ℝ) :
    curve e p1 p2 p3 u r h 0 = canon e p1 p2 p3 u h := by
  unfold curve
  rw [P1t_zero H, P2t_zero H, P3t_zero]

theorem P12t_u (H : Hyp e p1 p2 p3 u r) (lam : ℝ) (t : ℝ) :
    ⟪P1t lam r e u p3 t, u⟫ = 0 ∧ ⟪P2t lam r e u p3 t, u⟫ = 0 := by
  constructor
  · simp only [P1t, inner_add_left, real_inner_smul_left, Mt_u H, JMt_u H]; ring
  · simp only [P2t, inner_sub_left, real_inner_smul_left, Mt_u H, JMt_u H]; ring

theorem Psum (lam : ℝ) (t : ℝ) :
    P1t lam r e u p3 t + P2t lam r e u p3 t + P3t u p3 t = (-(1 / 2 : ℝ)) • e := by
  simp only [P1t, P2t, Mt]
  module

/-- `ν² N = r² - N/4` 时前两个投影的长度与内积。 -/
theorem P12t_inner (H : Hyp e p1 p2 p3 u r) {lam t : ℝ} (hN : Nt e u p3 t ≠ 0)
    (hnu : nut lam r e u p3 t ^ 2 = Rt r e u p3 t) :
    ⟪P1t lam r e u p3 t, P1t lam r e u p3 t⟫ = r ^ 2 ∧
      ⟪P2t lam r e u p3 t, P2t lam r e u p3 t⟫ = r ^ 2 ∧
      ⟪P1t lam r e u p3 t, P2t lam r e u p3 t⟫ = Nt e u p3 t / 2 - r ^ 2 := by
  have h1 := Mt_JMt H t
  have h2 := JMt_norm H t
  have h3 : ⟪JMt e u p3 t, Mt e u p3 t⟫ = 0 := by rw [real_inner_comm]; exact h1
  have hR : nut lam r e u p3 t ^ 2 * Nt e u p3 t = r ^ 2 - Nt e u p3 t / 4 := by
    rw [hnu]; unfold Rt; field_simp
  have hMM : ⟪Mt e u p3 t, Mt e u p3 t⟫ = Nt e u p3 t := rfl
  refine ⟨?_, ?_, ?_⟩
  · simp only [P1t, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, h1, h2, h3, hMM]
    linear_combination hR
  · simp only [P2t, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, h1, h2, h3, hMM]
    linear_combination hR
  · simp only [P1t, P2t, inner_add_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, h1, h2, h3, hMM]
    linear_combination -hR

end facts

end Sphere.Work.M816
