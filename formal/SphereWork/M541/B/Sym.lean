import SphereWork.M541.B.TypeR
import SphereAudit

/-!
# M541（B）：三参数的对称与代表的选取

`inHalf M u v ψ` 在 `(u, v, ψ) ↦ (v, u, ψ)`（绕 `θ/2` 方向水平轴的半转）、
`(u, v, ψ) ↦ (-u, -v, ψ)`（绕竖轴转 `-π/2`）与 `(u, v, ψ) ↦ (u, -v, -ψ)`（关于 `xz` 平面的反射）
下全等。由此任一参数都可换成 `u ≥ v ≥ 0` 的代表，且三个绝对值之和不变。
约束极小性与能量都只依赖全等类。
本文件复制自本人已合并的 `SphereWork/M538/` 同名文件（PR #820）。
-/

noncomputable section
open scoped RealInnerProductSpace

namespace Sphere.Work.M541.B
open Sphere Sphere.Tasks

/-! ## 三个对称 -/

def perm2 : Equiv.Perm (Fin 8) where
  toFun := ![2, 3, 4, 5, 6, 7, 0, 1]
  invFun := ![6, 7, 0, 1, 2, 3, 4, 5]
  left_inv := by decide
  right_inv := by decide

theorem swap_pts {a b h e c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (i : Fin 8) :
    ring8 b a e h c s i = hturnFun c s (ring8 a b h e c s (pR 2 i)) := by
  rcases fin8_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [pR, ring8_0, ring8_1, ring8_2, ring8_3, ring8_4, ring8_5, ring8_6, ring8_7,
    hturnFun_xyz] <;>
  refine xyz_ext ?_ ?_ ?_ <;>
  first
  | ring1
  | linear_combination (-R a) * hcs
  | linear_combination (-R b) * hcs
  | linear_combination (-R h) * hcs
  | linear_combination (-R e) * hcs
  | linear_combination R a * hcs
  | linear_combination R b * hcs
  | linear_combination R h * hcs
  | linear_combination R e * hcs

theorem neg_pts {a b h e c s : ℝ} (i : Fin 8) :
    ring8 h e a b c s i = rotFun 0 (-1) (ring8 a b h e c s (perm2 i)) := by
  rcases fin8_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [perm2, ring8_0, ring8_1, ring8_2, ring8_3, ring8_4, ring8_5, ring8_6, ring8_7,
    rotFun_xyz]

theorem refl_pts {a b h e c s : ℝ} (i : Fin 8) :
    ring8 a e h b s c i = diagFun 1 (-1) (ring8 a b h e c s (pL 1 i)) := by
  rcases fin8_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [pL, ring8_0, ring8_1, ring8_2, ring8_3, ring8_4, ring8_5, ring8_6, ring8_7,
    diagFun_xyz]

theorem shape_of_pts {X Y : Points 8} (Q : O) (σ : Equiv.Perm (Fin 8))
    (h : ∀ i, Y i = Q (X (σ i))) : shape Y = shape X :=
  (shape_eq_iff Y X).mpr ⟨Q, σ, h⟩

theorem shape_swap (M u v ψ : ℝ) : shape (inHalf M v u ψ) = shape (inHalf M u v ψ) := by
  rw [inHalf_ring8, inHalf_ring8]
  exact shape_of_pts (hturnO (Real.cos_sq_add_sin_sq _)) (invPerm (pR 2) (pR_inv 2))
    (swap_pts (Real.cos_sq_add_sin_sq _))

theorem shape_neg (M u v ψ : ℝ) : shape (inHalf M (-u) (-v) ψ) = shape (inHalf M u v ψ) := by
  rw [inHalf_ring8, inHalf_ring8, neg_neg, neg_neg]
  exact shape_of_pts (rotO (c := 0) (s := -1) (by norm_num)) perm2 neg_pts

theorem shape_refl (M u v ψ : ℝ) : shape (inHalf M u (-v) (-ψ)) = shape (inHalf M u v ψ) := by
  rw [inHalf_ring8, inHalf_ring8, neg_neg]
  have hc : Real.cos (Real.pi / 4 + -ψ) = Real.sin (Real.pi / 4 + ψ) := by
    rw [← Real.cos_pi_div_two_sub]; ring_nf
  have hs : Real.sin (Real.pi / 4 + -ψ) = Real.cos (Real.pi / 4 + ψ) := by
    rw [← Real.sin_pi_div_two_sub]; ring_nf
  rw [hc, hs]
  exact shape_of_pts (diagO (Or.inl rfl) (Or.inr rfl)) (invPerm (pL 1) (pL_inv 1)) refl_pts

/-! ## 代表 -/

theorem reduce_nonneg (M u v ψ : ℝ) (hv : 0 ≤ v) : ∃ u' v' ψ' : ℝ, 0 ≤ v' ∧ v' ≤ u' ∧
    |u'| + |v'| + |ψ'| = |u| + |v| + |ψ| ∧ shape (inHalf M u v ψ) = shape (inHalf M u' v' ψ') := by
  rcases le_or_gt v u with h1 | h1
  · exact ⟨u, v, ψ, hv, h1, rfl, rfl⟩
  rcases le_or_gt 0 u with h2 | h2
  · exact ⟨v, u, ψ, h2, h1.le, by ring, (shape_swap M u v ψ).symm⟩
  rcases le_or_gt (-u) v with h3 | h3
  · refine ⟨v, -u, -ψ, by linarith, h3, by rw [abs_neg, abs_neg]; ring, ?_⟩
    rw [shape_refl, shape_swap]
  · refine ⟨-u, v, -ψ, hv, h3.le, by rw [abs_neg, abs_neg], ?_⟩
    rw [← shape_neg M u v ψ, ← shape_refl M (-u) (-v) ψ, neg_neg]

theorem reduce (M u v ψ : ℝ) : ∃ u' v' ψ' : ℝ, 0 ≤ v' ∧ v' ≤ u' ∧
    |u'| + |v'| + |ψ'| = |u| + |v| + |ψ| ∧ shape (inHalf M u v ψ) = shape (inHalf M u' v' ψ') := by
  rcases le_or_gt 0 v with hv | hv
  · exact reduce_nonneg M u v ψ hv
  · obtain ⟨u', v', ψ', h1, h2, h3, h4⟩ := reduce_nonneg M u (-v) (-ψ) (by linarith)
    refine ⟨u', v', ψ', h1, h2, by rw [h3, abs_neg, abs_neg], ?_⟩
    rw [← h4, ← shape_refl M u v ψ]

/-! ## 只依赖全等类 -/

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

end Sphere.Work.M541.B
