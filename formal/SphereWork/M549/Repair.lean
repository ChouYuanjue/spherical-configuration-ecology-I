/- Adapted from SphereWork/M537/Repair.lean by @Fenyutanchan,
   Phat-137/spherical-configuration-ecology-I #826, CC BY-NC 4.0.
   Source tree 49a0b18657115d659975d253bac5a0cf8c05683c.
   M549 uses local names and imports. -/
import SphereWork.M549.Conv
import SphereWork.M549.Flat

/-!
# M537：沿 `inHalf` 族向中心修补

能量 `F` 与四个跨环正号边函数在编码点的一个球内二阶连续可微，二阶导数在半径减半的闭球上
有界。沿 `(M, t u, t v, t ψ)`（`t ∈ [0, 1]`）：
边函数不超过两端插值加 `K‖w‖² s`；由 `DF` 在 `(M, 0, 0, 0)` 处沿参数方向为零，
能量向中心回退 `s` 的增量不超过 `K‖w‖² s`。
`maxLe_ring8`、`hAH`、`hBE` 取自@Fenyutanchan 在 PR #821（M539）中的 `Contacts.lean`。
-/

noncomputable section
open Filter Topology Set

namespace Sphere.Proofs.M549Work
open Sphere Sphere.Tasks

/-! ## 跨环正号边 -/

/-- 四个跨环正号边函数。 -/
def Cab (p : P4) : ℝ := Qp (hA p) (hB p) (hC p)
def Cae (p : P4) : ℝ := Qp (hA p) (hE p) (hS p)
def Chb (p : P4) : ℝ := Qp (hH p) (hB p) (hS p)
def Che (p : P4) : ℝ := Qp (hH p) (hE p) (hC p)

theorem cd_C_ball {ε : ℝ}
    (hgood : ∀ p, dist p base < ε → Good (hA p) (hB p) (hH p) (hE p) (hC p) (hS p)) :
    ContDiffOn ℝ 2 Cab (Metric.ball base ε) ∧ ContDiffOn ℝ 2 Cae (Metric.ball base ε) ∧
      ContDiffOn ℝ 2 Chb (Metric.ball base ε) ∧ ContDiffOn ℝ 2 Che (Metric.ball base ε) := by
  have key : ∀ p ∈ Metric.ball base ε, ContDiffAt ℝ 2 Cab p ∧ ContDiffAt ℝ 2 Cae p ∧
      ContDiffAt ℝ 2 Chb p ∧ ContDiffAt ℝ 2 Che p := by
    intro p hp
    have hG := hgood p hp
    have hp1 := hG.p1_pos
    have ua : hA p ^ 2 < 1 := by linarith [hG.ua]
    have ub : hB p ^ 2 < 1 := by linarith [hG.ub]
    have uh : hH p ^ 2 < 1 := by linarith [hG.uh]
    have ue : hE p ^ 2 < 1 := by linarith [hG.ue]
    exact ⟨cd_Qp (cd_hA hp1) (cd_hB hp1) (cd_hC p) ua ub,
      cd_Qp (cd_hA hp1) (cd_hE hp1) (cd_hS p) ua ue,
      cd_Qp (cd_hH hp1) (cd_hB hp1) (cd_hS p) uh ub,
      cd_Qp (cd_hH hp1) (cd_hE hp1) (cd_hC p) uh ue⟩
  exact ⟨fun p hp => (key p hp).1.contDiffWithinAt, fun p hp => (key p hp).2.1.contDiffWithinAt,
    fun p hp => (key p hp).2.2.1.contDiffWithinAt, fun p hp => (key p hp).2.2.2.contDiffWithinAt⟩

/-! ## 二阶导数的界 -/

theorem D2_bound {G : P4 → ℝ} {ε : ℝ} (hε : 0 < ε) (hG : ContDiffOn ℝ 2 G (Metric.ball base ε)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Metric.closedBall base (ε / 2), ‖fderiv ℝ (fderiv ℝ G) x‖ ≤ K := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ G) (Metric.ball base ε) :=
    hG.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
  have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ G)) (Metric.ball base ε) :=
    h1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl
  have hsub : Metric.closedBall base (ε / 2) ⊆ Metric.ball base ε :=
    Metric.closedBall_subset_ball (by linarith)
  obtain ⟨K, hK⟩ :=
    (isCompact_closedBall base (ε / 2)).exists_bound_of_continuousOn
      (f := fderiv ℝ (fderiv ℝ G)) (h2.mono hsub)
  exact ⟨max K 0, le_max_right _ _, fun x hx => (hK x hx).trans (le_max_left _ _)⟩

theorem D2_apply_le {G : P4 → ℝ} {K : ℝ} {x w : P4} (h : ‖fderiv ℝ (fderiv ℝ G) x‖ ≤ K) :
    |fderiv ℝ (fderiv ℝ G) x w w| ≤ K * ‖w‖ ^ 2 := by
  have h1 := (fderiv ℝ (fderiv ℝ G) x).le_opNorm w
  have h2 := (fderiv ℝ (fderiv ℝ G) x w).le_opNorm w
  rw [← Real.norm_eq_abs]
  calc ‖fderiv ℝ (fderiv ℝ G) x w w‖ ≤ ‖fderiv ℝ (fderiv ℝ G) x w‖ * ‖w‖ := h2
    _ ≤ ‖fderiv ℝ (fderiv ℝ G) x‖ * ‖w‖ * ‖w‖ := by gcongr
    _ ≤ K * ‖w‖ * ‖w‖ := by gcongr
    _ = K * ‖w‖ ^ 2 := by ring

/-! ## 指向中心的线段 -/

/-- 同一 `M` 的中心点。 -/
def cen (x : P4) : P4 := (x.1, 0, 0, 0)

/-- 参数方向。 -/
def dirW (x : P4) : P4 := (0, x.2.1, x.2.2.1, x.2.2.2)

theorem cen_add (x : P4) (t : ℝ) :
    cen x + t • dirW x = (x.1, t * x.2.1, t * x.2.2.1, t * x.2.2.2) := by
  obtain ⟨M, u, v, ψ⟩ := x
  simp [cen, dirW]

theorem cen_zero (x : P4) : cen x + (0 : ℝ) • dirW x = cen x := by simp

theorem cen_one (x : P4) : cen x + (1 : ℝ) • dirW x = x := by
  rw [cen_add]
  simp

theorem dist_cen_le (x : P4) : dist (cen x) base ≤ dist x base := by
  obtain ⟨M, u, v, ψ⟩ := x
  simp only [cen, base, Prod.dist_eq]
  exact max_le_max le_rfl (by simp)

theorem seg_mem {ρ : ℝ} {x : P4} (hx : x ∈ Metric.closedBall base ρ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : cen x + t • dirW x ∈ Metric.closedBall base ρ := by
  have hc : cen x ∈ Metric.closedBall base ρ := by
    rw [Metric.mem_closedBall] at hx ⊢
    exact (dist_cen_le x).trans hx
  have h := (convex_closedBall base ρ).add_smul_sub_mem hc hx ht
  have e : x - cen x = dirW x := by
    obtain ⟨M, u, v, ψ⟩ := x
    simp [cen, dirW]
  rwa [e] at h

section rep
variable {G : P4 → ℝ} {ε K : ℝ} (hε : 0 < ε) (hG : ContDiffOn ℝ 2 G (Metric.ball base ε))
  (hK0 : 0 ≤ K) (hK : ∀ y ∈ Metric.closedBall base (ε / 2), ‖fderiv ℝ (fderiv ℝ G) y‖ ≤ K)
include hε hG hK

theorem line_facts {x : P4} (hx : x ∈ Metric.closedBall base (ε / 2)) :
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => G (cen x + t • dirW x))
      (fderiv ℝ G (cen x + t • dirW x) (dirW x)) t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => fderiv ℝ G (cen x + t • dirW x) (dirW x))
      (fderiv ℝ (fderiv ℝ G) (cen x + t • dirW x) (dirW x) (dirW x)) t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1,
      -(K * ‖dirW x‖ ^ 2) ≤ fderiv ℝ (fderiv ℝ G) (cen x + t • dirW x) (dirW x) (dirW x)) := by
  have hsub : Metric.closedBall base (ε / 2) ⊆ Metric.ball base ε :=
    Metric.closedBall_subset_ball (by linarith)
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · exact line_hasDerivAt hG Metric.isOpen_ball (hsub (seg_mem hx ht))
  · exact line_hasDerivAt2 hG Metric.isOpen_ball (hsub (seg_mem hx ht))
  · have := D2_apply_le (w := dirW x) (hK _ (seg_mem hx ht))
    exact neg_le_of_abs_le this

include hK0

/-- 边函数的修补估计。 -/
theorem repair_edge {x : P4} (hx : x ∈ Metric.closedBall base (ε / 2)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    G (x.1, (1 - s) * x.2.1, (1 - s) * x.2.2.1, (1 - s) * x.2.2.2) ≤
      s * G (cen x) + (1 - s) * G x + K * ‖dirW x‖ ^ 2 * s := by
  obtain ⟨h1, h2, h3⟩ := line_facts hε hG hK hx
  have ht : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have key := interp_bound ht h1 h2 h3
  simp only [cen_zero, cen_one] at key
  rw [cen_add] at key
  have hw : 0 ≤ K * ‖dirW x‖ ^ 2 := by positivity
  have hs0 := hs.1
  have hs1 := hs.2
  nlinarith [mul_nonneg hw hs0, mul_nonneg (mul_nonneg hw hs0) hs0]

/-- 能量的回退估计。 -/
theorem repair_energy {x : P4} (hx : x ∈ Metric.closedBall base (ε / 2))
    (hflat : fderiv ℝ G (cen x) (dirW x) = 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    G (x.1, (1 - s) * x.2.1, (1 - s) * x.2.2.1, (1 - s) * x.2.2.2) ≤
      G x + K * ‖dirW x‖ ^ 2 * s := by
  obtain ⟨h1, h2, h3⟩ := line_facts hε hG hK hx
  have key := back_bound (by positivity) hs h1 h2 h3 (by rw [cen_zero]; exact hflat)
  simp only [cen_one] at key
  rw [cen_add] at key
  exact key

end rep

/-! ## 可行性 -/

section compare
variable {a b h e c s M : ℝ}

/-- 由四条跨环正号边的上界得内积上界。 -/
theorem maxLe_ring8 (hG : Good a b h e c s) (hah : a * h = M) (hbe : b * e = M)
    (h1 : Qp a b c ≤ M) (h2 : Qp a e s ≤ M) (h3 : Qp h b s ≤ M) (h4 : Qp h e c ≤ M) :
    MaxLe (ring8 a b h e c s) M := by
  intro i j hij
  rw [hG.ip]
  have hM := hG.M_pos hah
  have ua := hG.ua; have ub := hG.ub; have uh := hG.uh; have ue := hG.ue
  have m1 := hG.m1; have m2 := hG.m2; have m3 := hG.m3; have m4 := hG.m4
  rcases fin8_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases fin8_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first
  | exact absurd hij (by decide)
  | (simp only [tab]; simp; linarith)

end compare

theorem hAH (p : P4) (hM : 0 ≤ p.1) : hA p * hH p = p.1 := by
  unfold hA hH
  calc Real.sqrt p.1 * Real.exp p.2.1 * (Real.sqrt p.1 * Real.exp (-p.2.1))
      = Real.sqrt p.1 ^ 2 * (Real.exp p.2.1 * Real.exp (-p.2.1)) := by ring
    _ = p.1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, Real.sq_sqrt hM]

theorem hBE (p : P4) (hM : 0 ≤ p.1) : hB p * hE p = p.1 := by
  unfold hB hE
  calc Real.sqrt p.1 * Real.exp p.2.2.1 * (Real.sqrt p.1 * Real.exp (-p.2.2.1))
      = Real.sqrt p.1 ^ 2 * (Real.exp p.2.2.1 * Real.exp (-p.2.2.1)) := by ring
    _ = p.1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, Real.sq_sqrt hM]

/-- 中心处四条跨环正号边都等于 `M - (2 + √2/2)(M - q)`。 -/
theorem C_cen {M : ℝ} (hM0 : 0 ≤ M) (hM1 : M ≤ 1) :
    Cab (M, 0, 0, 0) = M - (2 + Real.sqrt 2 / 2) * (M - codeQ) ∧
    Cae (M, 0, 0, 0) = M - (2 + Real.sqrt 2 / 2) * (M - codeQ) ∧
    Chb (M, 0, 0, 0) = M - (2 + Real.sqrt 2 / 2) * (M - codeQ) ∧
    Che (M, 0, 0, 0) = M - (2 + Real.sqrt 2 / 2) * (M - codeQ) := by
  have h1 : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hM0
  have h2 : R (Real.sqrt M) * R (Real.sqrt M) = 1 - M := by
    rw [← sq, R_sq (by rw [Real.sq_sqrt hM0]; linarith), Real.sq_sqrt hM0]
  have hq := q_half
  have key : Qp (Real.sqrt M) (Real.sqrt M) (Real.sqrt 2 / 2) =
      M - (2 + Real.sqrt 2 / 2) * (M - codeQ) := by
    unfold Qp
    rw [h1, h2]
    linear_combination hq
  have eA : hA (M, 0, 0, 0) = Real.sqrt M := by simp [hA]
  have eB : hB (M, 0, 0, 0) = Real.sqrt M := by simp [hB]
  have eH : hH (M, 0, 0, 0) = Real.sqrt M := by simp [hH]
  have eE : hE (M, 0, 0, 0) = Real.sqrt M := by simp [hE]
  have eC : hC (M, 0, 0, 0) = Real.sqrt 2 / 2 := by simp [hC]
  have eS : hS (M, 0, 0, 0) = Real.sqrt 2 / 2 := by simp [hS]
  unfold Cab Cae Chb Che
  rw [eA, eB, eH, eE, eC, eS]
  exact ⟨key, key, key, key⟩

end Sphere.Proofs.M549Work
