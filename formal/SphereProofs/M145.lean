import SphereTasks.Part1B
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue

namespace Sphere.Proofs
open Sphere.Tasks
open scoped BigOperators Topology

namespace M145Work

private lemma single_quad_bound {d : ℕ} (g : Vec d → ℝ) (hg : ContDiffAt ℝ 2 g 0) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ x, ‖x‖ < r →
      |g x - g 0 - fderiv ℝ g 0 x| ≤ C * ‖x‖ ^ 2 := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨1, 1, zero_lt_one, zero_lt_one, fun x _ => ?_⟩
    have hx0 : x = 0 := Subsingleton.elim x 0
    rw [hx0]
    simp only [sub_self, map_zero, norm_zero]
    norm_num
  have hdp : 0 < d := Nat.pos_of_ne_zero hd
  have hg_ev : ∃ u ∈ 𝓝 (0 : Vec d), ContDiffOn ℝ 2 g u := by
    obtain ⟨u, hu, hcd⟩ := hg.contDiffOn (m := 2) le_rfl (by decide)
    exact ⟨u, hu, hcd⟩
  obtain ⟨u, hu, hcd⟩ := hg_ev
  have hu_ball : ∃ r₁ : ℝ, 0 < r₁ ∧ Metric.ball (0 : Vec d) r₁ ⊆ u :=
    Metric.mem_nhds_iff.mp hu
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := hu_ball
  have hcd_ball : ContDiffOn ℝ 2 g (Metric.ball (0 : Vec d) r₁) := hcd.mono hr₁_sub
  have hdf : ∀ y ∈ Metric.ball (0 : Vec d) r₁, HasFDerivAt g (fderiv ℝ g y) y := by
    intro y hy
    have hy1 : DifferentiableAt ℝ g y :=
      (hcd_ball.differentiableOn (by decide) y hy).differentiableAt (Metric.isOpen_ball.mem_nhds hy)
    exact hy1.hasFDerivAt
  have hf_cd : ContDiffOn ℝ 1 (fderiv ℝ g) (Metric.ball (0 : Vec d) r₁) := by
    have hf_w : ContDiffOn ℝ 1 (fderivWithin ℝ g (Metric.ball (0 : Vec d) r₁)) (Metric.ball (0 : Vec d) r₁) :=
      hcd_ball.fderivWithin Metric.isOpen_ball.uniqueDiffOn (by norm_num)
    exact hf_w.congr fun y hy => (fderivWithin_of_isOpen Metric.isOpen_ball hy).symm
  let T : Vec d → (Vec d →L[ℝ] Vec d →L[ℝ] ℝ) := fderiv ℝ (fderiv ℝ g)
  have hf_cont0 : ContinuousAt T 0 := by
    have hcd0 : ContDiffAt ℝ 0 T 0 := by
      have hf2_w : ContDiffOn ℝ 0 (fderivWithin ℝ (fderiv ℝ g) (Metric.ball (0 : Vec d) r₁))
          (Metric.ball (0 : Vec d) r₁) :=
        hf_cd.fderivWithin Metric.isOpen_ball.uniqueDiffOn (by norm_num)
      have hf2 : ContDiffOn ℝ 0 T (Metric.ball (0 : Vec d) r₁) :=
        hf2_w.congr fun y hy => (fderivWithin_of_isOpen Metric.isOpen_ball hy).symm
      exact hf2.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁_pos))
    exact hcd0.continuousAt
  let e : Fin d → Vec d := fun a i => if i = a then 1 else 0
  have hu_basis (w : Vec d) : w = ∑ a : Fin d, w a • e a := by
    ext i
    simp [e]
  have hab_rad : ∀ a b : Fin d, ∃ r_ab > 0, ∀ y ∈ Metric.ball (0 : Vec d) r_ab,
      |T y (e a) (e b)| ≤ |T 0 (e a) (e b)| + 1 := by
    intro a b
    have hcont : ContinuousAt (fun y => T y (e a) (e b)) 0 :=
      (hf_cont0.clm_apply continuousAt_const).clm_apply continuousAt_const
    have hev : ∀ᶠ y in 𝓝 (0 : Vec d),
        T y (e a) (e b) ∈ Set.Ioo (T 0 (e a) (e b) - 1) (T 0 (e a) (e b) + 1) :=
      hcont.eventually (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
    obtain ⟨r_ab, hr_ab_pos, hr_ab⟩ := Metric.mem_nhds_iff.mp hev
    refine ⟨r_ab, hr_ab_pos, fun y hy => ?_⟩
    have hmem := hr_ab hy
    have hlo : -(|T 0 (e a) (e b)| + 1) ≤ T y (e a) (e b) := by
      linarith [hmem.1, neg_abs_le (T 0 (e a) (e b))]
    have hhi : T y (e a) (e b) ≤ |T 0 (e a) (e b)| + 1 := by
      linarith [hmem.2, le_abs_self (T 0 (e a) (e b))]
    exact abs_le.mpr ⟨hlo, hhi⟩
  choose r_mat hr_mat_pos hr_mat_le using hab_rad
  have hne2 : (Finset.univ : Finset (Fin d × Fin d)).Nonempty :=
    ⟨(⟨0, hdp⟩, ⟨0, hdp⟩), Finset.mem_univ _⟩
  let r₂ : ℝ := (Finset.univ : Finset (Fin d × Fin d)).inf' hne2 fun p => r_mat p.1 p.2
  have hr₂_pos : 0 < r₂ := by
    obtain ⟨q, _, hq⟩ := Finset.exists_mem_eq_inf' hne2 (fun p : Fin d × Fin d => r_mat p.1 p.2)
    dsimp only [r₂]
    rw [hq]
    exact hr_mat_pos q.1 q.2
  let B : ℝ := 1 + ∑ a : Fin d, ∑ b : Fin d, (|T 0 (e a) (e b)| + 1)
  have hB_pos : 0 < B := by
    dsimp only [B]
    have hsum : 0 ≤ ∑ a : Fin d, ∑ b : Fin d, (|T 0 (e a) (e b)| + 1) :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by positivity
    linarith
  have hr₂_bound : ∀ y ∈ Metric.ball (0 : Vec d) r₂, ‖T y‖ ≤ B := by
    intro y hy
    have hy_ab (a b : Fin d) : |T y (e a) (e b)| ≤ |T 0 (e a) (e b)| + 1 :=
      hr_mat_le a b y
        ((Metric.ball_subset_ball
          (Finset.inf'_le (fun p : Fin d × Fin d => r_mat p.1 p.2) (Finset.mem_univ (a, b)))) hy)
    refine ContinuousLinearMap.opNorm_le_bound (T y) hB_pos.le fun v => ?_
    refine ContinuousLinearMap.opNorm_le_bound (T y v) (mul_nonneg hB_pos.le (norm_nonneg v)) fun w => ?_
    have hexp : T y v w = ∑ a : Fin d, ∑ b : Fin d, v a * w b * T y (e a) (e b) := by
      conv_lhs => rw [hu_basis v]
      rw [map_sum, sum_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, smul_apply, smul_eq_mul]
      conv_lhs => rw [hu_basis w]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul, smul_eq_mul]
      ring
    rw [hexp, Real.norm_eq_abs]
    calc
      |∑ a : Fin d, ∑ b : Fin d, v a * w b * T y (e a) (e b)|
          ≤ ∑ a : Fin d, |∑ b : Fin d, v a * w b * T y (e a) (e b)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin d, ∑ b : Fin d, |v a * w b * T y (e a) (e b)| :=
            Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin d, ∑ b : Fin d, ‖v‖ * ‖w‖ * (|T 0 (e a) (e b)| + 1) := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
            rw [abs_mul, abs_mul]
            have hva : |v a| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v a
            have hwb : |w b| ≤ ‖w‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm w b
            have h12 : |v a| * |w b| ≤ ‖v‖ * ‖w‖ :=
              mul_le_mul hva hwb (abs_nonneg _) (norm_nonneg _)
            exact mul_le_mul h12 (hy_ab a b) (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (‖v‖ * ‖w‖) * ∑ a : Fin d, ∑ b : Fin d, (|T 0 (e a) (e b)| + 1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
      _ ≤ (‖v‖ * ‖w‖) * B := by
            have hle : ∑ a : Fin d, ∑ b : Fin d, (|T 0 (e a) (e b)| + 1) ≤ B := by
              dsimp only [B]; linarith
            exact mul_le_mul_of_nonneg_left hle (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = B * ‖v‖ * ‖w‖ := by ring
  let r : ℝ := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
  have hf_deriv_bound : ∀ y ∈ Metric.ball (0 : Vec d) r, ‖fderiv ℝ g y - fderiv ℝ g 0‖ ≤ B * ‖y‖ := by
    intro y hy
    have hball_sub : Metric.ball (0 : Vec d) r ⊆ Metric.ball (0 : Vec d) r₁ :=
      Metric.ball_subset_ball (min_le_left _ _)
    have h0_mem : (0 : Vec d) ∈ Metric.ball (0 : Vec d) r := Metric.mem_ball_self hr_pos
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le'
      (f := fderiv ℝ g) (φ := (0 : Vec d →L[ℝ] (Vec d →L[ℝ] ℝ))) (C := B)
      (fun z hz =>
        (hf_cd.differentiableOn (by norm_num) z (hball_sub hz)).differentiableAt
          (Metric.isOpen_ball.mem_nhds (hball_sub hz)))
      (fun z hz => by
        have hz2 : z ∈ Metric.ball (0 : Vec d) r₂ := (Metric.ball_subset_ball (min_le_right _ _)) hz
        rw [sub_zero]
        exact hr₂_bound z hz2)
      (convex_ball (0 : Vec d) r) h0_mem hy
    simpa [sub_zero] using hmvt
  refine ⟨B, r, hB_pos, hr_pos, fun x hx => ?_⟩
  have hx_lt : ‖x‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hcb_sub : Metric.closedBall (0 : Vec d) ‖x‖ ⊆ Metric.ball (0 : Vec d) r :=
    Metric.closedBall_subset_ball hx_lt
  have h0_cb : (0 : Vec d) ∈ Metric.closedBall (0 : Vec d) ‖x‖ :=
    Metric.mem_closedBall_self (norm_nonneg x)
  have hx_cb : x ∈ Metric.closedBall (0 : Vec d) ‖x‖ := by simp [dist_zero_right]
  have hmvt2 := Convex.norm_image_sub_le_of_norm_fderiv_le'
    (f := g) (φ := fderiv ℝ g 0) (C := B * ‖x‖)
    (fun z hz =>
      (hdf z ((Metric.ball_subset_ball (min_le_left _ _)) (hcb_sub hz))).differentiableAt)
    (fun z hz => by
      have hz_r : z ∈ Metric.ball (0 : Vec d) r := hcb_sub hz
      have hz_norm : ‖z‖ ≤ ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      exact (hf_deriv_bound z hz_r).trans (mul_le_mul_of_nonneg_left hz_norm hB_pos.le))
    (convex_closedBall (0 : Vec d) ‖x‖) h0_cb hx_cb
  rw [sub_zero, Real.norm_eq_abs] at hmvt2
  have hsq : B * ‖x‖ * ‖x‖ = B * ‖x‖ ^ 2 := by ring
  simpa [hsq] using hmvt2

end M145Work
open M145Work

theorem verifiedM145 : M145 := by
  intro d k G hG
  by_cases hk : k = 0
  · subst hk
    exact ⟨1, 1, zero_lt_one, zero_lt_one, fun _ _ i => Fin.elim0 i⟩
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
    choose Cs rs hCs hrs hbound using fun i => single_quad_bound (G i) (hG i)
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
    let C : ℝ := (Finset.univ : Finset (Fin k)).sup' hne Cs
    let r : ℝ := (Finset.univ : Finset (Fin k)).inf' hne rs
    have hC_pos : 0 < C := (hCs ⟨0, hk_pos⟩).trans_le (Finset.le_sup' Cs (Finset.mem_univ _))
    have hr_pos : 0 < r := by
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hne rs
      dsimp only [r]
      rw [hi]
      exact hrs i
    refine ⟨C, r, hC_pos, hr_pos, fun x hx i => ?_⟩
    have hxr : ‖x‖ < rs i := hx.trans_le (Finset.inf'_le rs (Finset.mem_univ i))
    have hbi := hbound i x hxr
    have hCi : Cs i ≤ C := Finset.le_sup' Cs (Finset.mem_univ i)
    exact hbi.trans (mul_le_mul_of_nonneg_right hCi (sq_nonneg _))

end Sphere.Proofs
