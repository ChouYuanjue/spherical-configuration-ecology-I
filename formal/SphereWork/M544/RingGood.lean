import SphereWork.M544.Ring

/-!
# M544：数值界

对满足数值界 `Good` 的 `ring8 a b h e c s`：点两两不同、单位长度。
本文件取自本人在 PR #820（M538）中的 `GroupBase.lean`（删去完整群与线性等距部分）。
本文件复制自本人已合并的 `SphereWork/M550/Good.lean`（PR #822）。
本文件复制自本人在 PR #831（M543）中的同名文件。
-/

noncomputable section
open scoped RealInnerProductSpace

namespace Sphere.Work.M544
open Sphere Sphere.Tasks

/-! ## 数值界 -/

/-- 曲线点附近成立的数值界。 -/
structure Good (a b h e c s : ℝ) : Prop where
  pa : 0 < a
  pb : 0 < b
  ph : 0 < h
  pe : 0 < e
  ua : a ^ 2 < 1 / 3
  ub : b ^ 2 < 1 / 3
  uh : h ^ 2 < 1 / 3
  ue : e ^ 2 < 1 / 3
  la : 0.19 < a ^ 2
  lb : 0.19 < b ^ 2
  lh : 0.19 < h ^ 2
  le : 0.19 < e ^ 2
  pc : 0 < c
  ps : 0 < s
  cs : c ^ 2 + s ^ 2 = 1
  q1 : -0.3 < Qp a b c
  q2 : -0.3 < Qp a e s
  q3 : -0.3 < Qp h b s
  q4 : -0.3 < Qp h e c
  m1 : Qm a b c < -0.65
  m2 : Qm a e s < -0.65
  m3 : Qm h b s < -0.65
  m4 : Qm h e c < -0.65

section good
variable {a b h e c s : ℝ}

theorem Good.sa (hG : Good a b h e c s) : a ^ 2 ≤ 1 := by linarith [hG.ua]
theorem Good.sb (hG : Good a b h e c s) : b ^ 2 ≤ 1 := by linarith [hG.ub]
theorem Good.sh (hG : Good a b h e c s) : h ^ 2 ≤ 1 := by linarith [hG.uh]
theorem Good.se (hG : Good a b h e c s) : e ^ 2 ≤ 1 := by linarith [hG.ue]

theorem Good.Ra (hG : Good a b h e c s) : 0 < R a := R_pos (by linarith [hG.ua])
theorem Good.Rb (hG : Good a b h e c s) : 0 < R b := R_pos (by linarith [hG.ub])
theorem Good.Rh (hG : Good a b h e c s) : 0 < R h := R_pos (by linarith [hG.uh])
theorem Good.Re (hG : Good a b h e c s) : 0 < R e := R_pos (by linarith [hG.ue])

theorem Good.ip (hG : Good a b h e c s) (i j : Fin 8) :
    ⟪ring8 a b h e c s i, ring8 a b h e c s j⟫ = tab a b h e c s i j :=
  ip_ring8 hG.sa hG.sb hG.sh hG.se hG.cs i j

theorem Good.norm (hG : Good a b h e c s) (i : Fin 8) : ‖ring8 a b h e c s i‖ = 1 :=
  ring8_norm hG.sa hG.sb hG.sh hG.se hG.cs i

theorem R_le_one (t : ℝ) : R t ≤ 1 := by
  unfold R
  rw [Real.sqrt_le_one]
  nlinarith [sq_nonneg t]

theorem Good.c_le (hG : Good a b h e c s) : c ≤ 1 := by nlinarith [hG.cs, sq_nonneg s]
theorem Good.s_le (hG : Good a b h e c s) : s ≤ 1 := by nlinarith [hG.cs, sq_nonneg c]

theorem Qp_lt_one {i j c : ℝ} (hi : 0 < i) (hj : 0 < j) (hc0 : 0 ≤ c) (hc : c ≤ 1) :
    Qp i j c < 1 := by
  unfold Qp
  have h1 := R_le_one i
  have h2 := R_le_one j
  have h3 := R_nonneg i
  have h4 := R_nonneg j
  have : R i * R j * c ≤ 1 := by
    calc R i * R j * c ≤ 1 * 1 * 1 := by gcongr
      _ = 1 := by ring
  nlinarith [mul_pos hi hj]

/-- 非对角内积都严格小于一。 -/
theorem Good.tab_lt (hG : Good a b h e c s) {i j : Fin 8} (hij : i ≠ j) :
    tab a b h e c s i j < 1 := by
  have := hG.pa; have := hG.pb; have := hG.ph; have := hG.pe
  have := hG.ua; have := hG.ub; have := hG.uh; have := hG.ue
  have qa := Qp_lt_one hG.pa hG.pb hG.pc.le hG.c_le
  have qb := Qp_lt_one hG.pa hG.pe hG.ps.le hG.s_le
  have qc := Qp_lt_one hG.ph hG.pb hG.ps.le hG.s_le
  have qd := Qp_lt_one hG.ph hG.pe hG.pc.le hG.c_le
  have mah : a * h < 1 := by nlinarith
  have mbe : b * e < 1 := by nlinarith
  have m1 := hG.m1; have m2 := hG.m2; have m3 := hG.m3; have m4 := hG.m4
  rcases fin8_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases fin8_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | exact absurd rfl hij | (simp only [tab]; simp; linarith)

theorem Good.injective (hG : Good a b h e c s) : Function.Injective (ring8 a b h e c s) := by
  intro i j hij
  by_contra hne
  have h1 := hG.ip i j
  rw [hij, real_inner_self_eq_norm_sq, hG.norm j] at h1
  have := hG.tab_lt hne
  linarith

theorem Good.config (hG : Good a b h e c s) : Configuration (ring8 a b h e c s) :=
  ⟨hG.injective, hG.norm⟩

end good

/-! ## 其他比较 -/

section extra
variable {a b h e c s M : ℝ}

theorem R_mul_R {x y : ℝ} (hx : x ^ 2 ≤ 1) :
    R x * R y = Real.sqrt ((1 - x ^ 2) * (1 - y ^ 2)) := by
  unfold R; rw [Real.sqrt_mul (by linarith)]

theorem Good.M_pos (hG : Good a b h e c s) (hah : a * h = M) : 0 < M := by
  rw [← hah]; exact mul_pos hG.pa hG.ph

theorem Good.M_lt (hG : Good a b h e c s) (hah : a * h = M) : M < 1 / 3 := by
  have := hG.pa; have := hG.ph; have := hG.ua; have := hG.uh
  rw [← hah]; nlinarith

end extra

end Sphere.Work.M544
