/- Adapted from SphereWork/M537/Psi.lean by @Fenyutanchan,
   Phat-137/spherical-configuration-ecology-I #826, CC BY-NC 4.0.
   Source tree 49a0b18657115d659975d253bac5a0cf8c05683c.
   M549 uses local names and imports. -/
import SphereWork.M549.Tilt

/-!
# M537：只转下环时能量的二阶导数

`rotOdd κ α W` 把奇下标的点绕水平轴 `κ` 转 `α`，偶下标不动。同环两点的内积不变；
一偶一奇两点的内积 `G(α)` 满足 `G' = ⟪W_偶, κ × W_奇⟫`、`G'' = ⟪κ, W_i⟫⟪κ, W_j⟫ - G`。
故能量的一阶导数为 `∑ f'(G) D`，二阶导数为 `Ψ = ∑ (f''(G) D² + f'(G) DD)`，都在转后的点组上取值。
-/

noncomputable section
open scoped RealInnerProductSpace
open Filter Topology

namespace Sphere.Proofs.M549Work
open Sphere Sphere.Tasks

/-! ## 定义 -/

/-- 只转奇下标的点。 -/
def rotOdd (k1 k2 α : ℝ) (W : Points 8) : Points 8 :=
  fun j => if j.val % 2 = 0 then W j else rotH k1 k2 α (W j)

/-- 一阶变化。 -/
def Dk (k1 k2 : ℝ) (W : Points 8) (i j : Fin 8) : ℝ :=
  if i.val % 2 = 0 ∧ j.val % 2 = 1 then ⟪W i, kx k1 k2 (W j)⟫
  else if i.val % 2 = 1 ∧ j.val % 2 = 0 then ⟪W j, kx k1 k2 (W i)⟫ else 0

/-- 二阶变化。 -/
def DDk (k1 k2 : ℝ) (W : Points 8) (i j : Fin 8) : ℝ :=
  if i.val % 2 = j.val % 2 then 0 else ⟪kv k1 k2, W i⟫ * ⟪kv k1 k2, W j⟫ - ⟪W i, W j⟫

/-- 能量沿下环转动的二阶导数。 -/
def Psi (f : ℝ → ℝ) (k1 k2 : ℝ) (W : Points 8) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
    (iteratedDeriv 2 f ⟪W i, W j⟫ * Dk k1 k2 W i j ^ 2 + deriv f ⟪W i, W j⟫ * DDk k1 k2 W i j)

/-- 能量沿下环转动的一阶导数。 -/
def Psi1 (f : ℝ → ℝ) (k1 k2 : ℝ) (W : Points 8) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), deriv f ⟪W i, W j⟫ * Dk k1 k2 W i j

theorem parity (j : Fin 8) : j.val % 2 = 0 ∨ j.val % 2 = 1 := Nat.mod_two_eq_zero_or_one _

/-! ## 每对点的导数 -/

section pair
variable {k1 k2 : ℝ} (hk : k1 ^ 2 + k2 ^ 2 = 1) (W : Points 8)
include hk

omit hk in
theorem rotOdd_even {α : ℝ} {j : Fin 8} (hj : j.val % 2 = 0) : rotOdd k1 k2 α W j = W j := by
  simp [rotOdd, hj]

omit hk in
theorem rotOdd_odd {α : ℝ} {j : Fin 8} (hj : j.val % 2 = 1) :
    rotOdd k1 k2 α W j = rotH k1 k2 α (W j) := by
  simp [rotOdd, hj]

theorem hasDerivAt_G (i j : Fin 8) (α : ℝ) :
    HasDerivAt (fun t => ⟪rotOdd k1 k2 t W i, rotOdd k1 k2 t W j⟫)
      (Dk k1 k2 (rotOdd k1 k2 α W) i j) α := by
  rcases parity i with hi | hi <;> rcases parity j with hj | hj
  · have e : (fun t => ⟪rotOdd k1 k2 t W i, rotOdd k1 k2 t W j⟫) = fun _ => ⟪W i, W j⟫ := by
      funext t; rw [rotOdd_even W hi, rotOdd_even W hj]
    rw [e]
    have : Dk k1 k2 (rotOdd k1 k2 α W) i j = 0 := by simp [Dk, hi, hj]
    rw [this]; exact hasDerivAt_const _ _
  · have e : (fun t => ⟪rotOdd k1 k2 t W i, rotOdd k1 k2 t W j⟫) =
        fun t => ⟪W i, rotH k1 k2 t (W j)⟫ := by
      funext t; rw [rotOdd_even W hi, rotOdd_odd W hj]
    rw [e]
    have : Dk k1 k2 (rotOdd k1 k2 α W) i j = ⟪W i, kx k1 k2 (rotH k1 k2 α (W j))⟫ := by
      simp [Dk, hi, hj, rotOdd_even W hi, rotOdd_odd W hj]
    rw [this]; exact hasDerivAt_inner_rotH hk α (W i) (W j)
  · have e : (fun t => ⟪rotOdd k1 k2 t W i, rotOdd k1 k2 t W j⟫) =
        fun t => ⟪W j, rotH k1 k2 t (W i)⟫ := by
      funext t; rw [rotOdd_odd W hi, rotOdd_even W hj, real_inner_comm]
    rw [e]
    have : Dk k1 k2 (rotOdd k1 k2 α W) i j = ⟪W j, kx k1 k2 (rotH k1 k2 α (W i))⟫ := by
      simp [Dk, hi, hj, rotOdd_even W hj, rotOdd_odd W hi]
    rw [this]; exact hasDerivAt_inner_rotH hk α (W j) (W i)
  · have e : (fun t => ⟪rotOdd k1 k2 t W i, rotOdd k1 k2 t W j⟫) = fun _ => ⟪W i, W j⟫ := by
      funext t; rw [rotOdd_odd W hi, rotOdd_odd W hj, rotH_inner hk]
    rw [e]
    have : Dk k1 k2 (rotOdd k1 k2 α W) i j = 0 := by simp [Dk, hi, hj]
    rw [this]; exact hasDerivAt_const _ _

theorem hasDerivAt_D (i j : Fin 8) (α : ℝ) :
    HasDerivAt (fun t => Dk k1 k2 (rotOdd k1 k2 t W) i j)
      (DDk k1 k2 (rotOdd k1 k2 α W) i j) α := by
  rcases parity i with hi | hi <;> rcases parity j with hj | hj
  · have e : (fun t => Dk k1 k2 (rotOdd k1 k2 t W) i j) = fun _ => 0 := by
      funext t; simp [Dk, hi, hj]
    rw [e]
    have : DDk k1 k2 (rotOdd k1 k2 α W) i j = 0 := by simp [DDk, hi, hj]
    rw [this]; exact hasDerivAt_const _ _
  · have e : (fun t => Dk k1 k2 (rotOdd k1 k2 t W) i j) =
        fun t => ⟪W i, kx k1 k2 (rotH k1 k2 t (W j))⟫ := by
      funext t; simp [Dk, hi, hj, rotOdd_even W hi, rotOdd_odd W hj]
    rw [e]
    have : DDk k1 k2 (rotOdd k1 k2 α W) i j =
        ⟪kv k1 k2, W i⟫ * ⟪kv k1 k2, W j⟫ - ⟪W i, rotH k1 k2 α (W j)⟫ := by
      simp [DDk, hi, hj, rotOdd_even W hi, rotOdd_odd W hj, inner_kv_rotH hk]
    rw [this]; exact hasDerivAt_inner_kx_rotH hk α (W i) (W j)
  · have e : (fun t => Dk k1 k2 (rotOdd k1 k2 t W) i j) =
        fun t => ⟪W j, kx k1 k2 (rotH k1 k2 t (W i))⟫ := by
      funext t; simp [Dk, hi, hj, rotOdd_even W hj, rotOdd_odd W hi]
    rw [e]
    have : DDk k1 k2 (rotOdd k1 k2 α W) i j =
        ⟪kv k1 k2, W j⟫ * ⟪kv k1 k2, W i⟫ - ⟪W j, rotH k1 k2 α (W i)⟫ := by
      simp [DDk, hi, hj, rotOdd_even W hj, rotOdd_odd W hi, inner_kv_rotH hk,
        real_inner_comm]
      ring
    rw [this]; exact hasDerivAt_inner_kx_rotH hk α (W j) (W i)
  · have e : (fun t => Dk k1 k2 (rotOdd k1 k2 t W) i j) = fun _ => 0 := by
      funext t; simp [Dk, hi, hj]
    rw [e]
    have : DDk k1 k2 (rotOdd k1 k2 α W) i j = 0 := by simp [DDk, hi, hj]
    rw [this]; exact hasDerivAt_const _ _

end pair


/-! ## 能量的导数 -/

theorem Psi1_eq (f : ℝ → ℝ) (k1 k2 : ℝ) (W' : Points 8) : Psi1 f k1 k2 W' =
    ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), deriv f ⟪W' i, W' j⟫ * Dk k1 k2 W' i j := rfl

theorem Psi_eq (f : ℝ → ℝ) (k1 k2 : ℝ) (W' : Points 8) : Psi f k1 k2 W' =
    ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
      (iteratedDeriv 2 f ⟪W' i, W' j⟫ * Dk k1 k2 W' i j ^ 2 +
        deriv f ⟪W' i, W' j⟫ * DDk k1 k2 W' i j) := rfl

section energy
variable {k : ℕ} {f : ℝ → ℝ} {w lam : Fin k → ℝ} {c : ℝ}
  (hf : ∀ t : ℝ, t < 1 → f t = c + ∑ j, w j * expPot (lam j) t)
include hf

theorem hasDerivAt_deriv_f {t : ℝ} (ht : t < 1) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f t) t := by
  have hev : deriv f =ᶠ[𝓝 t] fun x => ∑ j, w j * lam j * Real.exp (lam j * x) := by
    filter_upwards [Iio_mem_nhds ht] with x hx
    exact deriv_f hf hx
  rw [deriv2_f hf ht]
  exact (hasDerivAt_dgsum w lam t).congr_of_eventuallyEq hev

variable {k1 k2 : ℝ} (hk : k1 ^ 2 + k2 ^ 2 = 1) (W : Points 8)
include hk

theorem hasDerivAt_pair_f (α : ℝ) (i j : Fin 8)
    (hl : ⟪rotOdd k1 k2 α W i, rotOdd k1 k2 α W j⟫ < 1) :
    HasDerivAt (fun t => f ⟪rotOdd k1 k2 t W i, rotOdd k1 k2 t W j⟫)
      (deriv f ⟪rotOdd k1 k2 α W i, rotOdd k1 k2 α W j⟫ * Dk k1 k2 (rotOdd k1 k2 α W) i j) α := by
  have h1 : HasDerivAt f (deriv f ⟪rotOdd k1 k2 α W i, rotOdd k1 k2 α W j⟫)
      ⟪rotOdd k1 k2 α W i, rotOdd k1 k2 α W j⟫ :=
    (hasDerivAt_f hf hl).differentiableAt.hasDerivAt
  exact HasDerivAt.comp (h₂ := f) (h := fun t => ⟪rotOdd k1 k2 t W i, rotOdd k1 k2 t W j⟫) α
    h1 (hasDerivAt_G hk W i j α)

theorem hasDerivAt_pair_df (α : ℝ) (i j : Fin 8)
    (hl : ⟪rotOdd k1 k2 α W i, rotOdd k1 k2 α W j⟫ < 1) :
    HasDerivAt
      (fun t => deriv f ⟪rotOdd k1 k2 t W i, rotOdd k1 k2 t W j⟫ * Dk k1 k2 (rotOdd k1 k2 t W) i j)
      (iteratedDeriv 2 f ⟪rotOdd k1 k2 α W i, rotOdd k1 k2 α W j⟫ *
          Dk k1 k2 (rotOdd k1 k2 α W) i j ^ 2 +
        deriv f ⟪rotOdd k1 k2 α W i, rotOdd k1 k2 α W j⟫ * DDk k1 k2 (rotOdd k1 k2 α W) i j) α := by
  have h2 : HasDerivAt (fun t => deriv f ⟪rotOdd k1 k2 t W i, rotOdd k1 k2 t W j⟫)
      (iteratedDeriv 2 f ⟪rotOdd k1 k2 α W i, rotOdd k1 k2 α W j⟫ *
        Dk k1 k2 (rotOdd k1 k2 α W) i j) α :=
    HasDerivAt.comp (h₂ := deriv f) (h := fun t => ⟪rotOdd k1 k2 t W i, rotOdd k1 k2 t W j⟫) α
      (hasDerivAt_deriv_f hf hl) (hasDerivAt_G hk W i j α)
  have h3 := HasDerivAt.mul (c := fun t => deriv f ⟪rotOdd k1 k2 t W i, rotOdd k1 k2 t W j⟫)
    (d := fun t => Dk k1 k2 (rotOdd k1 k2 t W) i j) h2 (hasDerivAt_D hk W i j α)
  exact h3.congr_deriv (by ring)

theorem hasDerivAt_energy_rot (α : ℝ)
    (hlt : ∀ i j, i < j → ⟪rotOdd k1 k2 α W i, rotOdd k1 k2 α W j⟫ < 1) :
    HasDerivAt (fun t => Energy (dot f) (rotOdd k1 k2 t W))
      (Psi1 f k1 k2 (rotOdd k1 k2 α W)) α := by
  have e : (fun t => Energy (dot f) (rotOdd k1 k2 t W)) = fun t =>
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), f ⟪rotOdd k1 k2 t W i, rotOdd k1 k2 t W j⟫ :=
    rfl
  rw [e, Psi1_eq]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j hj =>
    hasDerivAt_pair_f hf hk W α i j (hlt i j (Finset.mem_filter.mp hj).2)

theorem hasDerivAt_Psi1_rot (α : ℝ)
    (hlt : ∀ i j, i < j → ⟪rotOdd k1 k2 α W i, rotOdd k1 k2 α W j⟫ < 1) :
    HasDerivAt (fun t => Psi1 f k1 k2 (rotOdd k1 k2 t W)) (Psi f k1 k2 (rotOdd k1 k2 α W)) α := by
  have e : (fun t => Psi1 f k1 k2 (rotOdd k1 k2 t W)) = fun t =>
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        deriv f ⟪rotOdd k1 k2 t W i, rotOdd k1 k2 t W j⟫ * Dk k1 k2 (rotOdd k1 k2 t W) i j := rfl
  rw [e, Psi_eq]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j hj =>
    hasDerivAt_pair_df hf hk W α i j (hlt i j (Finset.mem_filter.mp hj).2)

end energy

end Sphere.Proofs.M549Work
