import SphereWork.M815.V811.Arc

/-!
# M811：二设计的无坐标形式

`IsDesign2` 等价于质心为零且对任意 `p, q` 有 `∑ ⟪X i, p⟫⟪X i, q⟫ = (n/3)⟪p, q⟫`。
后一形式在正交变换与重标号下显然不变，所以二设计是全等不变的性质。
-/

noncomputable section
open scoped RealInnerProductSpace

namespace Sphere.Work.M815.V811
open Sphere Sphere.Tasks

variable {n : ℕ}

/-- 标准基向量。 -/
def B (i : Fin 3) : E := EuclideanSpace.single i (1 : ℝ)

theorem inner_B (x : E) (i : Fin 3) : ⟪x, B i⟫ = x i := by
  simp [B, EuclideanSpace.inner_single_right]

theorem B_apply (i j : Fin 3) : (B i) j = if j = i then 1 else 0 := by
  simp [B, EuclideanSpace.single]

theorem mean_zero {X : Points n} (hd : IsDesign2 X) (p : E) : ∑ i, ⟪X i, p⟫ = 0 := by
  rw [← sum_inner]
  change ⟪∑ i, X i, p⟫ = 0
  rw [hd.1, inner_zero_left]

theorem moment {X : Points n} (hd : IsDesign2 X) (p q : E) :
    ∑ i, ⟪X i, p⟫ * ⟪X i, q⟫ = (n : ℝ) / 3 * ⟪p, q⟫ := by
  have e : (fun i => ⟪X i, p⟫ * ⟪X i, q⟫) = fun i =>
      p 0 * q 0 * (X i 0 * X i 0) + p 0 * q 1 * (X i 0 * X i 1) + p 0 * q 2 * (X i 0 * X i 2) +
      p 1 * q 0 * (X i 1 * X i 0) + p 1 * q 1 * (X i 1 * X i 1) + p 1 * q 2 * (X i 1 * X i 2) +
      p 2 * q 0 * (X i 2 * X i 0) + p 2 * q 1 * (X i 2 * X i 1) + p 2 * q 2 * (X i 2 * X i 2) := by
    funext i; rw [ip, ip]; ring
  rw [e]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have m := hd.2
  rw [m 0 0, m 0 1, m 0 2, m 1 0, m 1 1, m 1 2, m 2 0, m 2 1, m 2 2, ip]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false]
  ring

theorem design_of_moment {X : Points n} (h0 : ∑ i, X i = 0)
    (h : ∀ p q : E, ∑ i, ⟪X i, p⟫ * ⟪X i, q⟫ = (n : ℝ) / 3 * ⟪p, q⟫) : IsDesign2 X := by
  refine ⟨h0, fun a b => ?_⟩
  have e := h (B a) (B b)
  simp only [inner_B, B_apply] at e
  rw [e]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab, Ne.symm hab]

/-- 二设计在全等下不变。 -/
theorem design_of_shape {X Y : Points n} (hY : IsDesign2 Y) (hs : shape X = shape Y) :
    IsDesign2 X := by
  obtain ⟨Q, σ, h⟩ := (shape_eq_iff X Y).mp hs
  apply design_of_moment
  · calc ∑ i, X i = ∑ i, Q (Y (σ i)) := Finset.sum_congr rfl fun i _ => h i
      _ = Q (∑ i, Y (σ i)) := (map_sum Q _ _).symm
      _ = Q (∑ i, Y i) := by rw [Equiv.sum_comp σ Y]
      _ = 0 := by rw [show ∑ i, Y i = 0 from hY.1, map_zero]
  · intro p q
    have e (i : Fin n) : ⟪X i, p⟫ * ⟪X i, q⟫ = ⟪Y (σ i), Q.symm p⟫ * ⟪Y (σ i), Q.symm q⟫ := by
      rw [h i, LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.inner_map_eq_flip]
    rw [Finset.sum_congr rfl fun i _ => e i,
      Equiv.sum_comp σ (fun j => ⟪Y j, Q.symm p⟫ * ⟪Y j, Q.symm q⟫), moment hY,
      LinearIsometryEquiv.inner_map_map]

end Sphere.Work.M815.V811
