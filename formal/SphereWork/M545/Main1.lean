import SphereWork.M545.Pair

/-!
# M545：弧上的各项恒等式

对 `HalfArc.lean` 的弧数据：弧在 `s = 1` 的速度是 `Z` 处的切向量，其一阶变化就是 `T'(1)`；
`s = ±1` 处的内积是 `Z` 及其半转像的内积；`s = 0` 处的速度 `w = θ n` 为奇且 `w_0 = 0`，
故 `L₁(0) = 0`，`L₂(0) = Qf(m, w)`。
-/

noncomputable section
open scoped RealInnerProductSpace
open Finset

namespace Sphere.Work.M545
open Sphere Sphere.Tasks

theorem arc_arc1_inner {m n : E} (θ s : ℝ) (hmn : ⟪m, n⟫ = 0) :
    ⟪arc m n θ s, arc1 m n θ s⟫ =
      θ * Real.cos (s * θ) * Real.sin (s * θ) * (‖n‖ ^ 2 - ‖m‖ ^ 2) := by
  unfold arc arc1
  simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hmn, real_inner_comm m n]
  ring

theorem arc_zero (m n : E) (θ : ℝ) : arc m n θ 0 = m := by simp [arc]
theorem arc1_zero (m n : E) (θ : ℝ) : arc1 m n θ 0 = θ • n := by simp [arc1]

section data
variable {Z : Points 8} (hZ : ∀ i, ‖Z i‖ = 1) {r : ℝ} (hdd : ∀ i, ‖dd Z i‖ ≤ r) (hr : r < 1)
include hZ hdd hr

theorem mm_unit (i : Fin 8) : ‖mm Z i‖ = 1 := mm_norm hZ i ((hdd i).trans_lt hr)

/-- 弧在 `s = 1` 处的速度是切向量。 -/
theorem arcv_tangent : Tangent Z (fun i => arc1 (mm Z i) (nn Z i) (th Z i) 1) := by
  intro i
  rw [← arc_one hZ i, arc_arc1_inner _ _ (mm_nn_inner hZ i), mm_unit hZ hdd hr i]
  by_cases h : dd Z i = 0
  · have : th Z i = 0 := by unfold th; rw [h, norm_zero, Real.arcsin_zero]
    rw [this]; ring
  · have : ‖nn Z i‖ = 1 := by
      unfold nn
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
    rw [this]; ring

end data

section ident
variable {k : ℕ} {f : ℝ → ℝ} {w lam : Fin k → ℝ} {cf : ℝ}
  (hf : ∀ t : ℝ, t < 1 → f t = cf + ∑ j, w j * expPot (lam j) t)
  {Z : Points 8} (hZ : ∀ i, ‖Z i‖ = 1)

include hZ in
theorem Tt_one (i j : Fin 8) : Tt (mm Z) (nn Z) (th Z) i j 1 = ⟪Z i, Z j⟫ := by
  unfold Tt PT; rw [arc_one hZ, arc_one hZ]

include hZ in
theorem Tt_neg_one (i j : Fin 8) :
    Tt (mm Z) (nn Z) (th Z) i j (-1) = ⟪Z (i + 4), Z (j + 4)⟫ := by
  unfold Tt PT; rw [arc_neg_one hZ, arc_neg_one hZ]; unfold Zp; rw [inner_tau]

include hZ in
theorem Tt1_one (i j : Fin 8) :
    Tt1 (mm Z) (nn Z) (th Z) i j 1 =
      edgeD Z (fun i => arc1 (mm Z i) (nn Z i) (th Z i) 1) i j := by
  unfold Tt1 PT1 edgeD; rw [arc_one hZ, arc_one hZ]

theorem Tt_zero (i j : Fin 8) : Tt (mm Z) (nn Z) (th Z) i j 0 = ⟪mm Z i, mm Z j⟫ := by
  unfold Tt PT; rw [arc_zero, arc_zero]

theorem Tt1_zero (i j : Fin 8) :
    Tt1 (mm Z) (nn Z) (th Z) i j 0 = edgeD (mm Z) (fun i => th Z i • nn Z i) i j := by
  unfold Tt1 PT1 edgeD; rw [arc_zero, arc_zero, arc1_zero, arc1_zero]

theorem Tt2_zero (i j : Fin 8) :
    Tt2 (mm Z) (nn Z) (th Z) i j 0 = 2 * ⟪th Z i • nn Z i, th Z j • nn Z j⟫ -
      ⟪mm Z i, mm Z j⟫ * (‖th Z i • nn Z i‖ ^ 2 + ‖th Z j • nn Z j‖ ^ 2) := by
  unfold Tt2 PT2
  rw [show PT (mm Z i) (nn Z i) (mm Z j) (nn Z j) (th Z i) (th Z j) 0 = ⟪mm Z i, mm Z j⟫ from
    Tt_zero i j, arc1_zero, arc1_zero, w_norm_sq, w_norm_sq]
  ring

include hf hZ in
theorem L1_one_eq (hZ1 : ∀ i j, i < j → ⟪Z i, Z j⟫ < 1) (β : ℝ) :
    L1 w lam β (mm Z) (nn Z) (th Z) 1 =
      firstVar f Z (fun i => arc1 (mm Z i) (nn Z i) (th Z i) 1) +
        β * ∑ m, edgeD Z (fun i => arc1 (mm Z i) (nn Z i) (th Z i) 1) m (m + 2) := by
  have e1 : ∑ i, ∑ j ∈ univ.filter (fun j => i < j),
      fd w lam (Tt (mm Z) (nn Z) (th Z) i j 1) * Tt1 (mm Z) (nn Z) (th Z) i j 1 =
      firstVar f Z (fun i => arc1 (mm Z i) (nn Z i) (th Z i) 1) := by
    unfold firstVar
    refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
    rw [Tt_one hZ, Tt1_one hZ, deriv_f hf (hZ1 i j (mem_filter.mp hj).2)]
    rfl
  have e2 : ∑ m, Tt1 (mm Z) (nn Z) (th Z) m (m + 2) 1 =
      ∑ m, edgeD Z (fun i => arc1 (mm Z i) (nn Z i) (th Z i) 1) m (m + 2) :=
    sum_congr rfl fun m _ => Tt1_one hZ m (m + 2)
  unfold L1
  rw [e1, e2]

theorem L1_zero_eq (β : ℝ) : L1 w lam β (mm Z) (nn Z) (th Z) 0 = 0 := by
  have hm : ∀ i, mm Z (i + 4) = tau (mm Z i) := mm_four Z
  have hw : ∀ i, (fun i => th Z i • nn Z i) (i + 4) = -tau ((fun i => th Z i • nn Z i) i) :=
    fun i => by
      simp only; rw [th_four, nn_four, smul_neg, tau_smul]
  unfold L1
  simp only [Tt_zero, Tt1_zero]
  rw [odd_sum_zero hm hw, oddA_sum_zero hm hw]
  ring

theorem L2_zero_eq (β : ℝ) :
    L2 w lam β (mm Z) (nn Z) (th Z) 0 = Qf w lam β (mm Z) (fun i => th Z i • nn Z i) := by
  unfold L2 Qf
  simp only [Tt_zero, Tt1_zero, Tt2_zero]

end ident

end Sphere.Work.M545
