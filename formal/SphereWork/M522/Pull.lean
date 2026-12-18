import SphereWork.M522.First

/-!
# M522：拉动场与编码的对称

第 `p` 点朝第 `q` 点的拉动场 `X_q - ⟪X_p, X_q⟫ X_p` 是切向量，其边导数只依赖格拉姆矩阵。
编码绕竖轴转 `2π/3` 或关于 `xz` 平面反射后得到重新标号的自身；据此把附近点组重新标号，
距离不变。转动与反射的坐标计算取自已合并的 `SphereProofs/M517.lean`（项目贡献者）。
-/

noncomputable section
open scoped RealInnerProductSpace
open Filter Topology

namespace Sphere.Work.M522
open Sphere Sphere.Tasks

/-! ## 拉动场 -/

/-- 第 `p` 点朝第 `q` 点的拉动场。 -/
def pull (X : Points 7) (p q : Fin 7) : Points 7 :=
  fun j => if j = p then X q - ⟪X p, X q⟫ • X p else 0

/-- 拉动场的边导数（由格拉姆矩阵给出）。 -/
def prow (G : Fin 7 → Fin 7 → ℝ) (p q i j : Fin 7) : ℝ :=
  (if i = p then G j q - G p q * G j p else 0) + (if j = p then G i q - G p q * G i p else 0)

theorem pull_tangent {X : Points 7} (hX : ∀ j, ‖X j‖ = 1) (p q : Fin 7) :
    Tangent X (pull X p q) := by
  intro j
  unfold pull
  split_ifs with h
  · subst h
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hX j]
    ring
  · simp

theorem edgeD_pull (X : Points 7) (p q i j : Fin 7) :
    edgeD X (pull X p q) i j = prow (fun a b => ⟪X a, X b⟫) p q i j := by
  unfold edgeD pull prow
  by_cases hi : i = p <;> by_cases hj : j = p <;>
    simp only [hi, hj, ite_true, ite_false, inner_zero_left, inner_zero_right,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right] <;>
    simp only [real_inner_comm]

theorem edgeD_add {n : ℕ} (X v w : Points n) (i j : Fin n) :
    edgeD X (v + w) i j = edgeD X v i j + edgeD X w i j := by
  unfold edgeD
  simp only [Pi.add_apply, inner_add_left, inner_add_right]
  ring

theorem edgeD_smul {n : ℕ} (X v : Points n) (c : ℝ) (i j : Fin n) :
    edgeD X (c • v) i j = c * edgeD X v i j := by
  unfold edgeD
  simp only [Pi.smul_apply, real_inner_smul_left, real_inner_smul_right]
  ring

theorem tangent_add {n : ℕ} {X v w : Points n} (hv : Tangent X v) (hw : Tangent X w) :
    Tangent X (v + w) := fun j => by
  simp only [Pi.add_apply, inner_add_right, hv j, hw j, add_zero]

theorem tangent_smul {n : ℕ} {X v : Points n} (hv : Tangent X v) (c : ℝ) :
    Tangent X (c • v) := fun j => by
  simp only [Pi.smul_apply, real_inner_smul_right, hv j, mul_zero]

theorem cont_edgeD_pull (p q i j : Fin 7) :
    Continuous (fun X : Points 7 => edgeD X (pull X p q) i j) := by
  simp only [edgeD_pull, prow]
  split_ifs <;> fun_prop

theorem prow_O (p q i j : Fin 7) :
    edgeD optSeven (pull optSeven p q) i j = prow gtab p q i j := by
  rw [edgeD_pull]
  congr 1
  funext a b
  exact gram_O a b

/-! ## 编码的转动与反射 -/

noncomputable def turnLM (a s : ℝ) : E →ₗ[ℝ] E where
  toFun := turn a s 1
  map_add' p q := by
    ext k
    fin_cases k <;> simp [turn, xyz] <;> ring
  map_smul' r p := by
    ext k
    fin_cases k <;> simp [turn, xyz] <;> ring

theorem turn_norm (a s : ℝ) (hs : Sign s) (p : E) : ‖turn a s 1 p‖ = ‖p‖ := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsq : ‖turn a s 1 p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    have hp : p = xyz (p 0) (p 1) (p 2) := xyz_eta p
    conv_rhs => rw [hp]
    dsimp [turn]
    rw [inner_xyz, inner_xyz]
    have hcs := Real.cos_sq_add_sin_sq a
    calc
      (Real.cos a * p 0 - Real.sin a * (s * p 1)) * (Real.cos a * p 0 - Real.sin a * (s * p 1)) +
          (Real.sin a * p 0 + Real.cos a * (s * p 1)) *
            (Real.sin a * p 0 + Real.cos a * (s * p 1)) + 1 * p 2 * (1 * p 2) =
          (Real.cos a ^ 2 + Real.sin a ^ 2) * p 0 ^ 2 +
            (Real.cos a ^ 2 + Real.sin a ^ 2) * (s ^ 2 * p 1 ^ 2) + p 2 ^ 2 := by ring
      _ = p 0 * p 0 + p 1 * p 1 + p 2 * p 2 := by rw [hcs, hs2]; ring
  nlinarith [norm_nonneg (turn a s 1 p), norm_nonneg p]

/-- 转动或反射作为正交变换。 -/
noncomputable def turnO (a s : ℝ) (hs : Sign s) : O :=
  (LinearIsometry.mk (turnLM a s) (turn_norm a s hs)).toLinearIsometryEquiv rfl

theorem turnO_apply (a s : ℝ) (hs : Sign s) (p : E) : turnO a s hs p = turn a s 1 p := rfl

theorem turn_xyz_north (a s : ℝ) : turn a s 1 (xyz 0 0 1) = xyz 0 0 1 := by
  ext k
  fin_cases k <;> simp [turn, xyz]

theorem turn_polar_pos (a z φ : ℝ) : turn a 1 1 (polar z φ) = polar z (φ + a) := by
  ext k
  fin_cases k <;> simp [turn, polar, xyz, Real.cos_add, Real.sin_add] <;> ring

theorem turn_polar_neg (a z φ : ℝ) : turn a (-1) 1 (polar z φ) = polar z (a - φ) := by
  ext k
  fin_cases k <;> simp [turn, polar, xyz, Real.cos_sub, Real.sin_sub] <;> ring

theorem polar_add_two_pi (z φ : ℝ) : polar z (φ + 2 * Real.pi) = polar z φ := by
  simp [polar, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem polar_sub_two_pi (z φ : ℝ) : polar z (φ - 2 * Real.pi) = polar z φ := by
  simp [polar, Real.cos_sub_two_pi, Real.sin_sub_two_pi]

/-- 转 `2π/3` 的标号置换。 -/
def rotP : Fin 7 → Fin 7 := ![0, 3, 4, 5, 6, 1, 2]

/-- 反射的标号置换。 -/
def refP : Fin 7 → Fin 7 := ![0, 1, 6, 5, 4, 3, 2]

theorem sign_one : Sign (1 : ℝ) := Or.inl rfl
theorem sign_neg_one : Sign (-1 : ℝ) := Or.inr rfl

theorem rot_optSeven (i : Fin 7) :
    turn (2 * Real.pi / 3) 1 1 (optSeven i) = optSeven (rotP i) := by
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [optSeven_0, turn_xyz_north, ← optSeven_0]; refine congrArg optSeven ?_; decide
  · rw [optSeven_1, turn_polar_pos, zero_add, ← optSeven_3]; refine congrArg optSeven ?_; decide
  · rw [optSeven_2, turn_polar_pos, show Real.pi / 3 + 2 * Real.pi / 3 = Real.pi by ring,
      ← optSeven_4]; refine congrArg optSeven ?_; decide
  · rw [optSeven_3, turn_polar_pos,
      show 2 * Real.pi / 3 + 2 * Real.pi / 3 = 4 * Real.pi / 3 by ring,
      ← optSeven_5]; refine congrArg optSeven ?_; decide
  · rw [optSeven_4, turn_polar_pos, show Real.pi + 2 * Real.pi / 3 = 5 * Real.pi / 3 by ring,
      ← optSeven_6]; refine congrArg optSeven ?_; decide
  · rw [optSeven_5, turn_polar_pos,
      show 4 * Real.pi / 3 + 2 * Real.pi / 3 = 0 + 2 * Real.pi by ring,
      polar_add_two_pi, ← optSeven_1]; refine congrArg optSeven ?_; decide
  · rw [optSeven_6, turn_polar_pos,
      show 5 * Real.pi / 3 + 2 * Real.pi / 3 = Real.pi / 3 + 2 * Real.pi by ring,
      polar_add_two_pi, ← optSeven_2]; refine congrArg optSeven ?_; decide

theorem ref_optSeven (i : Fin 7) :
    turn 0 (-1) 1 (optSeven i) = optSeven (refP i) := by
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [optSeven_0, turn_xyz_north, ← optSeven_0]; refine congrArg optSeven ?_; decide
  · rw [optSeven_1, turn_polar_neg, sub_zero, ← optSeven_1]; refine congrArg optSeven ?_; decide
  · rw [optSeven_2, turn_polar_neg,
      show 0 - Real.pi / 3 = 5 * Real.pi / 3 - 2 * Real.pi by ring,
      polar_sub_two_pi, ← optSeven_6]; refine congrArg optSeven ?_; decide
  · rw [optSeven_3, turn_polar_neg,
      show 0 - 2 * Real.pi / 3 = 4 * Real.pi / 3 - 2 * Real.pi by ring,
      polar_sub_two_pi, ← optSeven_5]; refine congrArg optSeven ?_; decide
  · rw [optSeven_4, turn_polar_neg, show 0 - Real.pi = Real.pi - 2 * Real.pi by ring,
      polar_sub_two_pi, ← optSeven_4]; refine congrArg optSeven ?_; decide
  · rw [optSeven_5, turn_polar_neg,
      show 0 - 4 * Real.pi / 3 = 2 * Real.pi / 3 - 2 * Real.pi by ring,
      polar_sub_two_pi, ← optSeven_3]; refine congrArg optSeven ?_; decide
  · rw [optSeven_6, turn_polar_neg,
      show 0 - 5 * Real.pi / 3 = Real.pi / 3 - 2 * Real.pi by ring,
      polar_sub_two_pi, ← optSeven_2]; refine congrArg optSeven ?_; decide

/-! ## 重新标号 -/

/-- 用对称把点组重新标号。 -/
def rel (Q : O) (σ : Fin 7 → Fin 7) (X : Points 7) : Points 7 := fun i => Q.symm (X (σ i))

theorem rel_inner (Q : O) (σ : Fin 7 → Fin 7) (X : Points 7) (i j : Fin 7) :
    ⟪rel Q σ X i, rel Q σ X j⟫ = ⟪X (σ i), X (σ j)⟫ := by
  unfold rel
  rw [LinearIsometryEquiv.inner_map_map]

section relabel
variable {Q : O} {σ : Fin 7 → Fin 7} (hσ : Function.Bijective σ)
  (hO : ∀ i, Q (optSeven i) = optSeven (σ i))
include hσ hO

theorem rel_dist (X : Points 7) : dist (rel Q σ X) optSeven = dist X optSeven := by
  have key : ∀ i, dist (rel Q σ X i) (optSeven i) = dist (X (σ i)) (optSeven (σ i)) := by
    intro i
    unfold rel
    rw [← hO i, ← Q.isometry.dist_eq, LinearIsometryEquiv.apply_symm_apply]
  apply le_antisymm
  · refine (dist_pi_le_iff dist_nonneg).mpr fun i => ?_
    rw [key]
    exact dist_le_pi_dist X optSeven (σ i)
  · refine (dist_pi_le_iff dist_nonneg).mpr fun k => ?_
    obtain ⟨i, rfl⟩ := hσ.2 k
    rw [← key]
    exact dist_le_pi_dist (rel Q σ X) optSeven i

omit hO in
theorem rel_capMin {f : ℝ → ℝ} {M : ℝ} {X : Points 7} (hX : capMin f M X) :
    capMin f M (rel Q σ X) := by
  apply capMin_shape hX
  exact (shape_of_pts Q.symm (Equiv.ofBijective σ hσ) fun i => rfl).symm

end relabel

theorem rotP_bij : Function.Bijective rotP := by
  constructor
  · intro a b h; revert a b; decide
  · intro b; revert b; decide

theorem refP_bij : Function.Bijective refP := by
  constructor
  · intro a b h; revert a b; decide
  · intro b; revert b; decide

theorem rotO_O (i : Fin 7) :
    turnO (2 * Real.pi / 3) 1 sign_one (optSeven i) = optSeven (rotP i) := rot_optSeven i

theorem refO_O (i : Fin 7) : turnO 0 (-1) sign_neg_one (optSeven i) = optSeven (refP i) :=
  ref_optSeven i

end Sphere.Work.M522
