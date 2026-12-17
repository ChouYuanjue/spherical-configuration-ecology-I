import SphereTasks.Part3
import SphereWork.M344.Plane
import SphereWork.M344.Layers
import SphereWork.M344.Scalar

/-!
# M344 近端两层投影的匹配

由 M307 的四点分解，两层的长列水平投影 `f₀, f₁` 与 `g₀, g₁`、短列投影 `f₂, g₂`
都落在与质心正交的平面内。设计的水平二阶矩给出 `∑ fᵢfᵢᵀ + gᵢgᵢᵀ = 2I`；
列长之和、组内边的限制与 M343 的界给出两层二阶型的标量部分接近一，
无迹部分 `(r, s)` 满足 `1.92 d ≤ ∑ sᵢ²`、`∑ (rᵢ² + sᵢ²) ≤ 2.06 d`（`Scalar.lean`）。
在水平平面取标准正交基，`Plane.lean` 给长列定号、旋转坐标并选取四分之一周转动，
`Core.lean` 用极分解和二阶正定矩阵的平方根公式估计匹配列的距离。
-/

namespace Sphere.Proofs
open Sphere.Tasks Sphere.Work.M344
open scoped RealInnerProductSpace

theorem verifiedM344 (hM343 : M343) (hM307 : M307) : M344 := by
  intro X Y Z h H
  obtain ⟨hx, hl, hy, hz, hd, hm⟩ := H
  have hl' := exchange hl
  have hp : 0 < h := by linarith
  have hh : ‖center4 Y‖ ^ 2 = h := hl.2.1
  have hcZ : center4 Z = -center4 Y := hl.2.2
  have hh' : ‖center4 Z‖ ^ 2 = h := hl'.2.1
  -- M343 用于两种次序，以及单层的列长与边界
  obtain ⟨hW, hB, hzz⟩ := hM343 X Y Z h ⟨hx, hl, hy, hz, hd, hm⟩
  obtain ⟨hW', hB', -⟩ := hM343 X Z Y h ⟨hx, hl', hz, hy, hd, hm⟩
  obtain ⟨hs, he, -⟩ := bounds hM307 hx hl
  obtain ⟨hs', he', -⟩ := bounds hM307 hx hl'
  have hcross := (hM307 Y _ (radii hx hl)).2.2.1
  have hcross' := (hM307 Z _ (radii hx hl')).2.2.1
  -- 竖直方向的二阶矩
  have hbeta : beta4 Y 0 ^ 2 + beta4 Y 1 ^ 2 + beta4 Y 2 ^ 2 +
      (beta4 Z 0 ^ 2 + beta4 Z 1 ^ 2 + beta4 Z 2 ^ 2) = 2 * (1 - h) * h := by
    have hv := layers hM307 hx hl (center4 Y) (center4 Y)
    have e1 : ∀ a, ⟪axis4 Y a, center4 Y⟫ = beta4 Y a := fun a => real_inner_comm _ _
    have e2 : ∀ a, ⟪axis4 Z a, center4 Y⟫ = -beta4 Z a := fun a => by
      rw [beta4, hcZ, inner_neg_left, neg_neg, real_inner_comm]
    simp only [Fin.sum_univ_three, e1, e2, real_inner_self_eq_norm_sq, hh] at hv
    linarith
  -- 水平平面的标准正交基
  have hc0 : 0 < ‖center4 Y‖ := by nlinarith [norm_nonneg (center4 Y)]
  obtain ⟨p1, p2, hcp1, hcp2, hp11, hp22, hpars⟩ := plane_basis (center4 Y) hc0
  have hp12 : ⟪p1, p2⟫ = 0 := by
    have := hpars p1 p2 hcp1
    rw [hp11, hp22, real_inner_comm p1 p2] at this
    linarith
  have perpY : ∀ a, ⟪center4 Y, flat4 Y a⟫ = 0 := flat_perp Y hh hp
  have perpZ : ∀ a, ⟪center4 Y, flat4 Z a⟫ = 0 := fun a => by
    have := flat_perp Z hh' hp a
    rwa [hcZ, inner_neg_left, neg_eq_zero] at this
  have hZv : ∀ v, ⟪center4 Y, v⟫ = 0 → ⟪center4 Z, v⟫ = 0 := fun v hv => by
    rw [hcZ, inner_neg_left, hv, neg_zero]
  -- 水平方向的二阶矩
  have hpp : ∀ u v, ⟪center4 Y, u⟫ = 0 → ⟪center4 Y, v⟫ = 0 →
      (∑ a, ⟪flat4 Y a, u⟫ * ⟪flat4 Y a, v⟫) + (∑ a, ⟪flat4 Z a, u⟫ * ⟪flat4 Z a, v⟫) =
        2 * ⟪u, v⟫ := by
    intro u v hu hv
    have := layers hM307 hx hl u v
    rw [hu, zero_mul, mul_zero, zero_add] at this
    simp only [flat_inner Y u hu, flat_inner Y v hv, flat_inner Z u (hZv u hu),
      flat_inner Z v (hZv v hv)]
    exact this
  have P11 := hpp p1 p1 hcp1 hcp1
  have P22 := hpp p2 p2 hcp2 hcp2
  have P12 := hpp p1 p2 hcp1 hcp2
  simp only [Fin.sum_univ_three] at P11 P22 P12
  rw [hp11] at P11
  rw [hp22] at P22
  rw [hp12] at P12
  have P11' : ⟪flat4 Y 0, p1⟫ ^ 2 + ⟪flat4 Y 1, p1⟫ ^ 2 + ⟪flat4 Z 0, p1⟫ ^ 2 +
      ⟪flat4 Z 1, p1⟫ ^ 2 + ⟪flat4 Y 2, p1⟫ ^ 2 + ⟪flat4 Z 2, p1⟫ ^ 2 = 2 := by linarith
  have P22' : ⟪flat4 Y 0, p2⟫ ^ 2 + ⟪flat4 Y 1, p2⟫ ^ 2 + ⟪flat4 Z 0, p2⟫ ^ 2 +
      ⟪flat4 Z 1, p2⟫ ^ 2 + ⟪flat4 Y 2, p2⟫ ^ 2 + ⟪flat4 Z 2, p2⟫ ^ 2 = 2 := by linarith
  have P12' : ⟪flat4 Y 0, p1⟫ * ⟪flat4 Y 0, p2⟫ + ⟪flat4 Y 1, p1⟫ * ⟪flat4 Y 1, p2⟫ +
      ⟪flat4 Z 0, p1⟫ * ⟪flat4 Z 0, p2⟫ + ⟪flat4 Z 1, p1⟫ * ⟪flat4 Z 1, p2⟫ +
      ⟪flat4 Y 2, p1⟫ * ⟪flat4 Y 2, p2⟫ + ⟪flat4 Z 2, p1⟫ * ⟪flat4 Z 2, p2⟫ = 0 := by linarith
  -- 长列投影的坐标内积
  have NY : ∀ a b : Fin 3, ⟪flat4 Y a, p1⟫ * ⟪flat4 Y b, p1⟫ + ⟪flat4 Y a, p2⟫ * ⟪flat4 Y b, p2⟫ =
      ⟪axis4 Y a, axis4 Y b⟫ - beta4 Y a * beta4 Y b / h := fun a b => by
    rw [← hpars _ _ (perpY a), flat_inner_flat Y hh hp a b]
  have NZ : ∀ a b : Fin 3, ⟪flat4 Z a, p1⟫ * ⟪flat4 Z b, p1⟫ + ⟪flat4 Z a, p2⟫ * ⟪flat4 Z b, p2⟫ =
      ⟪axis4 Z a, axis4 Z b⟫ - beta4 Z a * beta4 Z b / h := fun a b => by
    rw [← hpars _ _ (perpZ a), flat_inner_flat Z hh' hp a b]
  have nY : ∀ a : Fin 3, ⟪flat4 Y a, p1⟫ ^ 2 + ⟪flat4 Y a, p2⟫ ^ 2 =
      aLen Y a - beta4 Y a ^ 2 / h := fun a => by
    rw [aLen, ← real_inner_self_eq_norm_sq, sq (beta4 Y a), ← NY a a]
    ring
  have nZ : ∀ a : Fin 3, ⟪flat4 Z a, p1⟫ ^ 2 + ⟪flat4 Z a, p2⟫ ^ 2 =
      aLen Z a - beta4 Z a ^ 2 / h := fun a => by
    rw [aLen, ← real_inner_self_eq_norm_sq, sq (beta4 Z a), ← NZ a a]
    ring
  have sY : ⟪flat4 Y 0, p1⟫ * ⟪flat4 Y 1, p1⟫ + ⟪flat4 Y 0, p2⟫ * ⟪flat4 Y 1, p2⟫ =
      -beta4 Y 2 - beta4 Y 0 * beta4 Y 1 / h := by
    rw [NY 0 1, hcross 2 0 1 (by decide) (by decide) (by decide)]
    rfl
  have sZ : ⟪flat4 Z 0, p1⟫ * ⟪flat4 Z 1, p1⟫ + ⟪flat4 Z 0, p2⟫ * ⟪flat4 Z 1, p2⟫ =
      -beta4 Z 2 - beta4 Z 0 * beta4 Z 1 / h := by
    rw [NZ 0 1, hcross' 2 0 1 (by decide) (by decide) (by decide)]
    rfl
  have zY : ‖flat4 Y 2‖ ^ 2 = aLen Y 2 - beta4 Y 2 ^ 2 / h := by
    rw [← nY 2, ← real_inner_self_eq_norm_sq, hpars _ _ (perpY 2)]
    ring
  have zZ : ‖flat4 Z 2‖ ^ 2 = aLen Z 2 - beta4 Z 2 ^ 2 / h := by
    rw [← nZ 2, ← real_inner_self_eq_norm_sq, hpars _ _ (perpZ 2)]
    ring
  -- 标量部分与无迹部分的估计
  obtain ⟨⟨c1l, c1u⟩, ⟨c2l, c2u⟩, hr, hr1, hr2, hsl, hmu⟩ := scalar_bounds h (1 - h)
    (aLen Y 0) (aLen Y 1) (aLen Y 2) (beta4 Y 0) (beta4 Y 1) (beta4 Y 2)
    (aLen Z 0) (aLen Z 1) (aLen Z 2) (beta4 Z 0) (beta4 Z 1) (beta4 Z 2)
    (‖flat4 Y 2‖ ^ 2) (‖flat4 Z 2‖ ^ 2) rfl hd hm hs hs' (he 0) (he 1) (he' 0) (he' 1)
    hW hB hW' hB' hzz (sq_nonneg _) (sq_nonneg _) hbeta zY zZ
  have Hz : ⟪flat4 Y 2, p1⟫ ^ 2 + ⟪flat4 Y 2, p2⟫ ^ 2 +
      (⟪flat4 Z 2, p1⟫ ^ 2 + ⟪flat4 Z 2, p2⟫ ^ 2) ≤ 7.8 * (1 - h) ^ 2 := by
    rw [nY 2, nZ 2, ← zY, ← zZ]; exact hzz
  have Hc1 : 1 - 0.563 * (1 - h) ≤ (⟪flat4 Y 0, p1⟫ ^ 2 + ⟪flat4 Y 0, p2⟫ ^ 2 +
      (⟪flat4 Y 1, p1⟫ ^ 2 + ⟪flat4 Y 1, p2⟫ ^ 2)) / 2 := by rw [nY 0, nY 1]; exact c1l
  have Hc1' : (⟪flat4 Y 0, p1⟫ ^ 2 + ⟪flat4 Y 0, p2⟫ ^ 2 +
      (⟪flat4 Y 1, p1⟫ ^ 2 + ⟪flat4 Y 1, p2⟫ ^ 2)) / 2 ≤ 1 + 0.5 * (1 - h) := by
    rw [nY 0, nY 1]; exact c1u
  have Hc2 : 1 - 0.563 * (1 - h) ≤ (⟪flat4 Z 0, p1⟫ ^ 2 + ⟪flat4 Z 0, p2⟫ ^ 2 +
      (⟪flat4 Z 1, p1⟫ ^ 2 + ⟪flat4 Z 1, p2⟫ ^ 2)) / 2 := by rw [nZ 0, nZ 1]; exact c2l
  have Hc2' : (⟪flat4 Z 0, p1⟫ ^ 2 + ⟪flat4 Z 0, p2⟫ ^ 2 +
      (⟪flat4 Z 1, p1⟫ ^ 2 + ⟪flat4 Z 1, p2⟫ ^ 2)) / 2 ≤ 1 + 0.5 * (1 - h) := by
    rw [nZ 0, nZ 1]; exact c2u
  have Hr : |(⟪flat4 Y 0, p1⟫ ^ 2 + ⟪flat4 Y 0, p2⟫ ^ 2 -
      (⟪flat4 Y 1, p1⟫ ^ 2 + ⟪flat4 Y 1, p2⟫ ^ 2)) / 2| +
      |(⟪flat4 Z 0, p1⟫ ^ 2 + ⟪flat4 Z 0, p2⟫ ^ 2 -
        (⟪flat4 Z 1, p1⟫ ^ 2 + ⟪flat4 Z 1, p2⟫ ^ 2)) / 2| ≤ 2.064 * (1 - h) := by
    rw [nY 0, nY 1, nZ 0, nZ 1]; exact hr
  have Hr1 : |(⟪flat4 Y 0, p1⟫ ^ 2 + ⟪flat4 Y 0, p2⟫ ^ 2 -
      (⟪flat4 Y 1, p1⟫ ^ 2 + ⟪flat4 Y 1, p2⟫ ^ 2)) / 2| ≤ 1.563 * (1 - h) := by
    rw [nY 0, nY 1]; exact hr1
  have Hr2 : |(⟪flat4 Z 0, p1⟫ ^ 2 + ⟪flat4 Z 0, p2⟫ ^ 2 -
      (⟪flat4 Z 1, p1⟫ ^ 2 + ⟪flat4 Z 1, p2⟫ ^ 2)) / 2| ≤ 1.563 * (1 - h) := by
    rw [nZ 0, nZ 1]; exact hr2
  have Hs : 1.92 * (1 - h) ≤
      (⟪flat4 Y 0, p1⟫ * ⟪flat4 Y 1, p1⟫ + ⟪flat4 Y 0, p2⟫ * ⟪flat4 Y 1, p2⟫) ^ 2 +
        (⟪flat4 Z 0, p1⟫ * ⟪flat4 Z 1, p1⟫ + ⟪flat4 Z 0, p2⟫ * ⟪flat4 Z 1, p2⟫) ^ 2 := by
    rw [sY, sZ]; exact hsl
  have Hm : ((⟪flat4 Y 0, p1⟫ ^ 2 + ⟪flat4 Y 0, p2⟫ ^ 2 -
      (⟪flat4 Y 1, p1⟫ ^ 2 + ⟪flat4 Y 1, p2⟫ ^ 2)) / 2) ^ 2 +
      (⟪flat4 Y 0, p1⟫ * ⟪flat4 Y 1, p1⟫ + ⟪flat4 Y 0, p2⟫ * ⟪flat4 Y 1, p2⟫) ^ 2 +
      (((⟪flat4 Z 0, p1⟫ ^ 2 + ⟪flat4 Z 0, p2⟫ ^ 2 -
        (⟪flat4 Z 1, p1⟫ ^ 2 + ⟪flat4 Z 1, p2⟫ ^ 2)) / 2) ^ 2 +
      (⟪flat4 Z 0, p1⟫ * ⟪flat4 Z 1, p1⟫ + ⟪flat4 Z 0, p2⟫ * ⟪flat4 Z 1, p2⟫) ^ 2) ≤
        2.06 * (1 - h) := by
    rw [nY 0, nY 1, nZ 0, nZ 1, sY, sZ]; exact hmu
  -- 平面中的匹配
  obtain ⟨π, s, hsg, hsum⟩ := plane_match (fun i => ⟪flat4 Y (Fin.castSucc i), p1⟫)
    (fun i => ⟪flat4 Y (Fin.castSucc i), p2⟫) (fun i => ⟪flat4 Z (Fin.castSucc i), p1⟫)
    (fun i => ⟪flat4 Z (Fin.castSucc i), p2⟫) ⟪flat4 Y 2, p1⟫ ⟪flat4 Y 2, p2⟫
    ⟪flat4 Z 2, p1⟫ ⟪flat4 Z 2, p2⟫ (1 - h) hd hm
    P11' P22' P12' Hz Hc1 Hc1' Hc2 Hc2' Hr Hr1 Hr2 Hs Hm
  refine ⟨π, s, hsg, ?_⟩
  have key : ∀ i : Fin 2,
      ‖flat4 Y (Fin.castSucc i) - s i • flat4 Z (Fin.castSucc (π i))‖ ^ 2 =
        (⟪flat4 Y (Fin.castSucc i), p1⟫ - s i * ⟪flat4 Z (Fin.castSucc (π i)), p1⟫) ^ 2 +
          (⟪flat4 Y (Fin.castSucc i), p2⟫ - s i * ⟪flat4 Z (Fin.castSucc (π i)), p2⟫) ^ 2 := by
    intro i
    have hx : ⟪center4 Y, flat4 Y (Fin.castSucc i) - s i • flat4 Z (Fin.castSucc (π i))⟫ = 0 := by
      rw [inner_sub_right, real_inner_smul_right, perpY, perpZ, mul_zero, sub_zero]
    rw [← real_inner_self_eq_norm_sq, hpars _ _ hx, inner_sub_left, inner_sub_left,
      real_inner_smul_left, real_inner_smul_left]
    ring
  simp only [key]
  exact hsum

end Sphere.Proofs
