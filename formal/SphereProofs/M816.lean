import SphereTasks.Part2
import SphereTasks.Part8AB
import SphereWork.M816.Final

/-!
# M816 中心化等高七点的附加反射

镜面 `u` 恰固定一点 `e`、其余点法向高度绝对值都为 `h` 时，把七点排成
`e, pₖ ± h u`（`Setup.lean`）；中心化给 `e = -2(p₁ + p₂ + p₃)`，三个投影长度同为 `r`。
记 `u₁ = ⟪p₂, p₃⟫`、`u₂ = ⟪p₁, p₃⟫`、`u₃ = ⟪p₁, p₂⟫`。

* 若三者互异：固定 `e`，把 `p₃` 在镜面内转动，并重新解出 `p₁, p₂`
  （`Curve.lean`、`CurveDeriv.lean`），得到保持构型、中心化、镜面与各点高度的可微曲线。
  沿曲线 `Σ uₖ` 不变、平面 Gram 行列式恒为零，能量是 `uₖ` 的函数，驻定前提给出
  `Σ Gₖ Tₖ = 0`（`Relation.lean`）。由 M201、M202，势的导数严格递增且凸（`Spec.lean`），
  `G` 亦然，三个内积互异时与上述关系矛盾（`Alg.lean`）。
* 因此两个内积相等，例如 `⟪p₁, p₃⟫ = ⟪p₂, p₃⟫`，以 `(u × p₃)/r` 为法向的反射交换两对点、
  固定其余点，是与 `u` 垂直的第二镜面（`Refl.lean`）。
-/

namespace Sphere.Proofs
open Sphere.Tasks Sphere.Work.M816
open scoped RealInnerProductSpace

theorem verifiedM816 (hM201 : M201) (hM202 : M202) : M816 := by
  intro f hf X u hX hC hM h1 hE hstat
  obtain ⟨g, hfg, hmono, hconv⟩ := spec_deriv hM201 hM202 hf
  obtain ⟨σ, e, p1, p2, p3, h, hh, he, hp1, hp2, hp3, hσ⟩ := setup hX hM h1 hE
  have hu1 : ‖u‖ = 1 := hM.1
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu1]; norm_num
  have hYc : Configuration (canon e p1 p2 p3 u h) := by
    rw [← hσ]; exact ⟨hX.1.comp σ.injective, fun i => hX.2 _⟩
  have hYC : Centered (canon e p1 p2 p3 u h) := by
    rw [← hσ]
    show ∑ i, X (σ i) = 0
    rw [Equiv.sum_comp σ (fun i => X i)]
    exact hC
  obtain ⟨hee, n1, n2, n3, hsum, d12, d13, d23⟩ := canon_props huu hp1 hp2 hp3 hYc hYC
  have hS : Stat f (canon e p1 p2 p3 u h) u := by rw [← hσ]; exact stat_perm hstat σ
  have hrange : Set.range (canon e p1 p2 p3 u h) = Set.range X := by rw [← hσ, range_perm]
  -- 投影长度
  have hr2 : 0 < 1 - h ^ 2 := by
    by_contra hc
    push Not at hc
    have z1 : p1 = 0 := by
      have := real_inner_self_nonneg (x := p1)
      have h0 : ⟪p1, p1⟫ = 0 := by linarith
      exact inner_self_eq_zero.mp h0
    have z2 : p2 = 0 := by
      have := real_inner_self_nonneg (x := p2)
      have h0 : ⟪p2, p2⟫ = 0 := by linarith
      exact inner_self_eq_zero.mp h0
    exact d12 (z1.trans z2.symm)
  obtain ⟨r, hrdef⟩ : ∃ r, Real.sqrt (1 - h ^ 2) = r := ⟨_, rfl⟩
  have hr : 0 < r := by rw [← hrdef]; exact Real.sqrt_pos.mpr hr2
  have hrsq : r ^ 2 = 1 - h ^ 2 := by rw [← hrdef]; exact Real.sq_sqrt hr2.le
  have hrh : r ^ 2 + h ^ 2 = 1 := by linarith
  rw [← hrsq] at n1 n2 n3
  have toX : ∀ v : E, Mirror (canon e p1 p2 p3 u h) v → ⟪u, v⟫ = 0 →
      ∃ v, Perpendicular X u v := fun v hv huv =>
    ⟨v, mirror_of_range hrange hv, huv⟩
  by_cases e12 : ⟪p2, p3⟫ = ⟪p1, p3⟫
  · obtain ⟨v, hv, huv⟩ := refl_case (h := h) huu hp1 hp2 hp3 n1 n2 n3 hsum d12 hr e12.symm
    exact toX v hv huv
  by_cases e13 : ⟪p2, p3⟫ = ⟪p1, p2⟫
  · obtain ⟨v, hv, huv⟩ := refl_case (e := e) (h := h) huu hp1 hp3 hp2 n1 n3 n2
      (by rw [show p1 + p3 + p2 = p1 + p2 + p3 by abel]; exact hsum) d13 hr
      (by rw [real_inner_comm p2 p3]; exact e13.symm)
    exact toX v (mirror_of_range (range_132 e p1 p2 p3 u h) hv) huv
  by_cases e23 : ⟪p1, p3⟫ = ⟪p1, p2⟫
  · obtain ⟨v, hv, huv⟩ := refl_case (e := e) (h := h) huu hp2 hp3 hp1 n2 n3 n1
      (by rw [show p2 + p3 + p1 = p1 + p2 + p3 by abel]; exact hsum) d23 hr
      (by rw [real_inner_comm p1 p2, real_inner_comm p1 p3]; exact e23.symm)
    exact toX v (mirror_of_range (range_231 e p1 p2 p3 u h) hv) huv
  -- 三个内积互异
  exfalso
  by_cases hm : p1 + p2 = 0
  · -- 改以 `p₁` 为转动的投影
    have hm' : p2 + p3 ≠ 0 := by
      intro h0
      apply d13
      have a : p1 = -p2 := eq_neg_of_add_eq_zero_left hm
      have b : p3 = -p2 := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h0)
      rw [a, b]
    have H : Hyp e p2 p3 p1 u r :=
      ⟨huu, he, hp2, hp3, hp1, hee, n2, n3, n1,
        by rw [show p2 + p3 + p1 = p1 + p2 + p3 by abel]; exact hsum, hm', d23⟩
    have hY' : Configuration (canon e p2 p3 p1 u h) := by
      rw [← canon_cyc]; exact ⟨hYc.1.comp cyc.injective, fun i => hYc.2 _⟩
    have hS' : Stat f (canon e p2 p3 p1 u h) u := by rw [← canon_cyc]; exact stat_perm hS cyc
    exact distinct_false H hr hu1 hrh hY' hfg hmono hconv hS'
      (by rw [real_inner_comm p1 p3, real_inner_comm p1 p2]; exact e23)
      (by rw [real_inner_comm p1 p3]; exact fun x => e12 x.symm)
      (by rw [real_inner_comm p1 p2]; exact fun x => e13 x.symm)
  · have H : Hyp e p1 p2 p3 u r := ⟨huu, he, hp1, hp2, hp3, hee, n1, n2, n3, hsum, hm, d12⟩
    exact distinct_false H hr hu1 hrh hYc hfg hmono hconv hS e12 e13 e23

end Sphere.Proofs
