import SphereTasks.Part5
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Sphere.Proofs
open Sphere.Tasks Filter
open scoped BigOperators Topology

namespace M512Work

private lemma norm_vec_sq_le_sum_sq {N : ℕ} (u : Vec N) :
    ‖u‖ ^ 2 ≤ ∑ r : Fin N, (u r) ^ 2 := by
  let S := Real.sqrt (∑ r : Fin N, (u r) ^ 2)
  have hS_nonneg : 0 ≤ S := Real.sqrt_nonneg _
  have hS_sq : S ^ 2 = ∑ r : Fin N, (u r) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h_le : ‖u‖ ≤ S := by
    rw [pi_norm_le_iff_of_nonneg hS_nonneg]
    intro r
    have hsq : (u r) ^ 2 ≤ S ^ 2 := by
      rw [hS_sq]
      exact Finset.single_le_sum (f := fun j => (u j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ r)
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg (u r), sq_abs (u r)]
  nlinarith [norm_nonneg u]

private lemma contDiffOn_balls_fin {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {k : ℕ} (a : Fin k → E' → ℝ) (ha : ∀ i, ContDiffAt ℝ 2 (a i) 0) :
    ∃ r > (0 : ℝ), ∀ i : Fin k, ContDiffOn ℝ 2 (a i) (Metric.ball 0 r) := by
  have hgen : ∀ s : Finset (Fin k),
      ∃ r > (0 : ℝ), ∀ i ∈ s, ContDiffOn ℝ 2 (a i) (Metric.ball 0 r) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, fun _ hi => by simp at hi⟩
    | @insert i s _ ih =>
      obtain ⟨r₁, hr₁, hs₁⟩ := ih
      obtain ⟨u, hu, hcd⟩ := (ha i).contDiffOn (m := 2) le_rfl (by decide)
      obtain ⟨r₂, hr₂, hsub⟩ := Metric.mem_nhds_iff.mp hu
      refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact hcd.mono (hsub.trans' (Metric.ball_subset_ball (min_le_right _ _)))
      · exact (hs₁ j hj').mono (Metric.ball_subset_ball (min_le_left _ _))
  obtain ⟨r, hr, hball⟩ := hgen Finset.univ
  exact ⟨r, hr, fun i => hball i (Finset.mem_univ i)⟩

private lemma vec_bilinear_opNorm_le {d : ℕ} (B : Vec d →L[ℝ] (Vec d →L[ℝ] ℝ)) :
    ‖B‖ ≤ ∑ a : Fin d, ∑ b : Fin d, |B (Pi.single a 1) (Pi.single b 1)| := by
  have hdecomp : ∀ u : Vec d, u = ∑ a : Fin d, u a • Pi.single a (1 : ℝ) := by
    intro u
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hS_nonneg : 0 ≤ ∑ a : Fin d, ∑ b : Fin d, |B (Pi.single a 1) (Pi.single b 1)| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound B hS_nonneg fun u => ?_
  refine ContinuousLinearMap.opNorm_le_bound (B u)
    (mul_nonneg hS_nonneg (norm_nonneg u)) fun v => ?_
  have hsm : ∀ (r : ℝ) (L : Vec d →L[ℝ] ℝ) (w : Vec d), (r • L) w = r * L w := fun _ _ _ => rfl
  have hsum_clm : ∀ (s : Finset (Fin d)) (L : Fin d → Vec d →L[ℝ] ℝ) (w : Vec d),
      (∑ a ∈ s, L a) w = ∑ a ∈ s, L a w := by
    intro s L w
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hval : B u v = ∑ a : Fin d, ∑ b : Fin d, u a * v b * B (Pi.single a 1) (Pi.single b 1) := by
    calc B u v
        = B (∑ a : Fin d, u a • Pi.single a (1 : ℝ))
            (∑ b : Fin d, v b • Pi.single b (1 : ℝ)) := by
          nth_rw 1 [hdecomp u, hdecomp v]
      _ = ∑ a : Fin d, B (u a • Pi.single a (1 : ℝ))
            (∑ b : Fin d, v b • Pi.single b (1 : ℝ)) := by
          have hL : B (∑ a : Fin d, u a • Pi.single a (1 : ℝ)) =
              ∑ a : Fin d, B (u a • Pi.single a (1 : ℝ)) := map_sum B _ _
          rw [hL, hsum_clm Finset.univ]
      _ = ∑ a : Fin d, u a * ∑ b : Fin d, v b * B (Pi.single a 1) (Pi.single b 1) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [map_smul, hsm, map_sum]
          congr 1
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [map_smul, smul_eq_mul]
      _ = ∑ a : Fin d, ∑ b : Fin d, u a * v b * B (Pi.single a 1) (Pi.single b 1) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
  rw [hval, Real.norm_eq_abs]
  calc |∑ a : Fin d, ∑ b : Fin d, u a * v b * B (Pi.single a 1) (Pi.single b 1)|
      ≤ ∑ a : Fin d, |∑ b : Fin d, u a * v b * B (Pi.single a 1) (Pi.single b 1)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin d, ∑ b : Fin d, |u a * v b * B (Pi.single a 1) (Pi.single b 1)| :=
          Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin d, ∑ b : Fin d, (‖u‖ * ‖v‖ * |B (Pi.single a 1) (Pi.single b 1)|) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          rw [abs_mul, abs_mul]
          have hua : |u a| ≤ ‖u‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm u a
          have hvb : |v b| ≤ ‖v‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm v b
          exact mul_le_mul (mul_le_mul hua hvb (abs_nonneg _) (norm_nonneg u))
            le_rfl (abs_nonneg _) (mul_nonneg (norm_nonneg u) (norm_nonneg v))
    _ = (∑ a : Fin d, ∑ b : Fin d, |B (Pi.single a 1) (Pi.single b 1)|) * ‖u‖ * ‖v‖ := by
          have h1 : ∀ a : Fin d, ∑ b : Fin d, (‖u‖ * ‖v‖ * |B (Pi.single a 1) (Pi.single b 1)|) =
              (‖u‖ * ‖v‖) * ∑ b : Fin d, |B (Pi.single a 1) (Pi.single b 1)| :=
            fun a => (Finset.mul_sum _ _ _).symm
          simp_rw [h1]
          rw [← Finset.mul_sum]
          ring

private lemma clm2_ball_bound {d : ℕ} (F : Vec d → (Vec d →L[ℝ] (Vec d →L[ℝ] ℝ)))
    (hc : ContinuousAt F 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 (0 : Vec d), ‖F z - F 0‖ < ε := by
  let δ_e := ε / ((d : ℝ) * d + 1)
  have hδ_e_pos : 0 < δ_e := div_pos hε (by positivity)
  have hclm1 : Continuous (fun p : (Vec d →L[ℝ] (Vec d →L[ℝ] ℝ)) × Vec d => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hclm2 : Continuous (fun p : (Vec d →L[ℝ] ℝ) × Vec d => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hev_entry : ∀ p q : Fin d, ∀ᶠ z in 𝓝 (0 : Vec d),
      |F z (Pi.single p 1) (Pi.single q 1) - F 0 (Pi.single p 1) (Pi.single q 1)| < δ_e := by
    intro p q
    let ep : Vec d := Pi.single p 1
    let eq : Vec d := Pi.single q 1
    have hc1 : Tendsto (fun z => F z ep) (𝓝 (0 : Vec d)) (𝓝 (F 0 ep)) := by
      have hpair1 : Tendsto (fun z : Vec d => (F z, ep)) (𝓝 (0 : Vec d)) (𝓝 (F 0, ep)) := by
        rw [nhds_prod_eq]
        exact hc.tendsto.prodMk tendsto_const_nhds
      exact (hclm1.tendsto (F 0, ep)).comp hpair1
    have hc2 : ContinuousAt (fun z => F z ep eq) 0 := by
      have hpair2 : Tendsto (fun z : Vec d => (F z ep, eq)) (𝓝 (0 : Vec d)) (𝓝 (F 0 ep, eq)) := by
        rw [nhds_prod_eq]
        exact hc1.prodMk tendsto_const_nhds
      exact (hclm2.tendsto (F 0 ep, eq)).comp hpair2
    have hsub : ContinuousAt (fun z => F z ep eq - F 0 ep eq) 0 :=
      hc2.sub continuousAt_const
    have habs : Tendsto (fun z => |F z ep eq - F 0 ep eq|) (𝓝 (0 : Vec d)) (𝓝 0) := by
      simpa [ContinuousAt] using hsub.abs
    exact habs.eventually (gt_mem_nhds hδ_e_pos)
  have hev_all : ∀ᶠ z in 𝓝 (0 : Vec d), ∀ p q : Fin d,
      |F z (Pi.single p 1) (Pi.single q 1) - F 0 (Pi.single p 1) (Pi.single q 1)| < δ_e :=
    Filter.eventually_all.mpr fun p => Filter.eventually_all.mpr fun q => hev_entry p q
  refine hev_all.mono fun z hz => ?_
  have hnorm_le := vec_bilinear_opNorm_le (F z - F 0)
  have hsum_le : ∑ p : Fin d, ∑ q : Fin d,
      |(F z - F 0) (Pi.single p 1) (Pi.single q 1)| ≤
      ∑ _p : Fin d, ∑ _q : Fin d, δ_e := by
    refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
    have heq : (F z - F 0) (Pi.single p 1) (Pi.single q 1) =
        F z (Pi.single p 1) (Pi.single q 1) - F 0 (Pi.single p 1) (Pi.single q 1) := rfl
    rw [heq]
    exact (hz p q).le
  have hsum_val : (∑ _p : Fin d, ∑ _q : Fin d, δ_e) = ((d : ℝ) * d) * δ_e := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hlt_ε : ((d : ℝ) * d) * δ_e < ε := by
    dsimp only [δ_e]
    have hden : (0 : ℝ) < (d : ℝ) * d + 1 := by positivity
    calc ((d : ℝ) * d) * (ε / ((d : ℝ) * d + 1))
        < ((d : ℝ) * d + 1) * (ε / ((d : ℝ) * d + 1)) := by
          gcongr; linarith
      _ = ε := mul_div_cancel₀ ε hden.ne'
  exact hnorm_le.trans_lt (hsum_le.trans_lt (hsum_val ▸ hlt_ε))

private lemma clm2_norm_le_sub_add {d : ℕ} (A B : Vec d →L[ℝ] (Vec d →L[ℝ] ℝ)) :
    ‖A‖ ≤ ‖A - B‖ + ‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound A
    (add_nonneg (norm_nonneg (A - B)) (norm_nonneg B)) fun x => ?_
  refine ContinuousLinearMap.opNorm_le_bound (A x)
    (mul_nonneg (add_nonneg (norm_nonneg (A - B)) (norm_nonneg B)) (norm_nonneg x)) fun y => ?_
  have heq : A x y = (A - B) x y + B x y := by simp
  have h1 : |(A - B) x y| ≤ ‖A - B‖ * ‖x‖ * ‖y‖ :=
    (ContinuousLinearMap.le_opNorm ((A - B) x) y).trans
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm (A - B) x) (norm_nonneg y))
  have h2 : |B x y| ≤ ‖B‖ * ‖x‖ * ‖y‖ :=
    (ContinuousLinearMap.le_opNorm (B x) y).trans
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm B x) (norm_nonneg y))
  rw [Real.norm_eq_abs, heq]
  calc |(A - B) x y + B x y|
      ≤ |(A - B) x y| + |B x y| := abs_add_le _ _
    _ ≤ ‖A - B‖ * ‖x‖ * ‖y‖ + ‖B‖ * ‖x‖ * ‖y‖ := add_le_add h1 h2
    _ = (‖A - B‖ + ‖B‖) * ‖x‖ * ‖y‖ := by ring

private lemma deriv_bounds_fin {d k : ℕ}
    (a : Fin k → Vec d → ℝ) {R : ℝ} (hR : 0 < R)
    (ha : ∀ i, ContDiffOn ℝ 2 (a i) (Metric.ball 0 R)) :
    ∃ r > (0 : ℝ), ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      ∀ i : Fin k, ∀ z ∈ Metric.ball (0 : Vec d) r,
        ‖fderiv ℝ (a i) z‖ ≤ M₁ ∧ ‖fderiv ℝ (fderiv ℝ (a i)) z‖ ≤ M₂ := by
  have hgen : ∀ s : Finset (Fin k),
      ∃ r > (0 : ℝ), ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
        ∀ i ∈ s, ∀ z ∈ Metric.ball (0 : Vec d) r,
          ‖fderiv ℝ (a i) z‖ ≤ M₁ ∧ ‖fderiv ℝ (fderiv ℝ (a i)) z‖ ≤ M₂ := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨1, zero_lt_one, 0, 0, le_rfl, le_rfl, fun _ hi => by simp at hi⟩
    | @insert i s _ ih =>
      obtain ⟨r₁, hr₁, M₁, M₂, hM₁, hM₂, hs₁⟩ := ih
      have hf1 : ContDiffOn ℝ 1 (fderiv ℝ (a i)) (Metric.ball 0 R) :=
        ((ha i).fderivWithin Metric.isOpen_ball.uniqueDiffOn (by norm_num)).congr
          fun q hq => (fderivWithin_of_isOpen Metric.isOpen_ball hq).symm
      have hf2 : ContDiffOn ℝ 0 (fderiv ℝ (fderiv ℝ (a i))) (Metric.ball 0 R) :=
        (hf1.fderivWithin Metric.isOpen_ball.uniqueDiffOn (by norm_num)).congr
          fun q hq => (fderivWithin_of_isOpen Metric.isOpen_ball hq).symm
      have hc1 : ContinuousAt (fderiv ℝ (a i)) 0 :=
        hf1.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))
      have hc2 : ContinuousAt (fderiv ℝ (fderiv ℝ (a i))) 0 :=
        hf2.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))
      have hb1 : ∀ᶠ z in 𝓝 (0 : Vec d), ‖fderiv ℝ (a i) z‖ < ‖fderiv ℝ (a i) 0‖ + 1 :=
        (hc1.norm).eventually (gt_mem_nhds (lt_add_one _))
      have hb2 : ∀ᶠ z in 𝓝 (0 : Vec d),
          ‖fderiv ℝ (fderiv ℝ (a i)) z - fderiv ℝ (fderiv ℝ (a i)) 0‖ < 1 :=
        clm2_ball_bound (fderiv ℝ (fderiv ℝ (a i))) hc2 1 zero_lt_one
      obtain ⟨ri₁, hri₁, hsub₁⟩ := Metric.mem_nhds_iff.mp hb1
      obtain ⟨ri₂, hri₂, hsub₂⟩ := Metric.mem_nhds_iff.mp hb2
      refine ⟨min r₁ (min ri₁ ri₂), lt_min hr₁ (lt_min hri₁ hri₂),
        max M₁ (‖fderiv ℝ (a i) 0‖ + 1),
        max M₂ (‖fderiv ℝ (fderiv ℝ (a i)) 0‖ + 1),
        le_max_of_le_left hM₁, le_max_of_le_left hM₂, fun j hj z hz => ?_⟩
      rcases Finset.mem_insert.mp hj with hji | hj'
      · rw [hji]
        have hz1 : z ∈ Metric.ball (0 : Vec d) ri₁ :=
          Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz
        have hz2 : z ∈ Metric.ball (0 : Vec d) ri₂ :=
          Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz
        have hbd2 : ‖fderiv ℝ (fderiv ℝ (a i)) z‖ ≤ ‖fderiv ℝ (fderiv ℝ (a i)) 0‖ + 1 :=
          (clm2_norm_le_sub_add _ _).trans (add_le_add (hsub₂ hz2).le le_rfl) |>.trans_eq
            (add_comm _ _)
        exact ⟨(hsub₁ hz1).le.trans (le_max_right _ _), hbd2.trans (le_max_right _ _)⟩
      · have hz1 : z ∈ Metric.ball (0 : Vec d) r₁ := Metric.ball_subset_ball (min_le_left _ _) hz
        have hprev := hs₁ j hj' z hz1
        exact ⟨hprev.1.trans (le_max_left _ _), hprev.2.trans (le_max_left _ _)⟩
  obtain ⟨r, hr, M₁, M₂, hM₁, hM₂, hres⟩ := hgen Finset.univ
  exact ⟨r, hr, M₁, M₂, hM₁, hM₂, fun i => hres i (Finset.mem_univ i)⟩

private lemma inactive_bounds_fin {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {k : ℕ} (a : Fin k → E' → ℝ) {R : ℝ} (hR : 0 < R)
    (ha : ∀ i, ContDiffOn ℝ 2 (a i) (Metric.ball 0 R))
    (ha_le : ∀ i, a i 0 ≤ 0) :
    ∃ r > (0 : ℝ), ∃ α > (0 : ℝ), ∀ i, a i 0 ≠ 0 →
      ∀ z ∈ Metric.ball (0 : E') r, a i z ≤ -α := by
  have hgen : ∀ s : Finset (Fin k),
      ∃ r > (0 : ℝ), ∃ α > (0 : ℝ), ∀ i ∈ s, a i 0 ≠ 0 →
        ∀ z ∈ Metric.ball (0 : E') r, a i z ≤ -α := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨1, zero_lt_one, 1, zero_lt_one, fun _ hi => by simp at hi⟩
    | @insert i s _ ih =>
      obtain ⟨r₁, hr₁, α₁, hα₁, hs₁⟩ := ih
      by_cases hi0 : a i 0 = 0
      · refine ⟨r₁, hr₁, α₁, hα₁, fun j hj hne z hz => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact absurd hi0 hne
        · exact hs₁ j hj' hne z hz
      · have hi_lt : a i 0 < 0 := lt_of_le_of_ne (ha_le i) hi0
        let αᵢ := -(a i 0) / 2
        have hαᵢ : 0 < αᵢ := by dsimp only [αᵢ]; linarith
        have hc : ContinuousAt (a i) 0 :=
          (ha i).continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))
        have hev : ∀ᶠ z in 𝓝 (0 : E'), a i z < -αᵢ :=
          hc.eventually (gt_mem_nhds (by dsimp only [αᵢ]; linarith))
        obtain ⟨r₂, hr₂, hsub⟩ := Metric.mem_nhds_iff.mp hev
        refine ⟨min r₁ r₂, lt_min hr₁ hr₂, min α₁ αᵢ, lt_min hα₁ hαᵢ, fun j hj hne z hz => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · have hz2 : z ∈ Metric.ball (0 : E') r₂ := Metric.ball_subset_ball (min_le_right _ _) hz
          exact (hsub hz2).le.trans (neg_le_neg (min_le_right _ _))
        · have hz1 : z ∈ Metric.ball (0 : E') r₁ := Metric.ball_subset_ball (min_le_left _ _) hz
          exact (hs₁ j hj' hne z hz1).trans (neg_le_neg (min_le_left _ _))
  obtain ⟨r, hr, α, hα, hres⟩ := hgen Finset.univ
  exact ⟨r, hr, α, hα, fun i hne z hz => hres i (Finset.mem_univ i) hne z hz⟩

private lemma contDiffOn_highPenalty {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {k : ℕ} (g : E' → ℝ) (a : Fin k → E' → ℝ) (c H : ℝ) {r : ℝ}
    (hg : ContDiffOn ℝ 2 g (Metric.ball 0 r))
    (ha : ∀ i, ContDiffOn ℝ 2 (a i) (Metric.ball 0 r)) :
    ContDiffOn ℝ 2 (highPenalty g a c H) (Metric.ball 0 r) := by
  have hgen : ∀ fs : Finset (Fin k),
      ContDiffOn ℝ 2 (fun x => ∑ i ∈ fs, Real.exp (H * a i x)) (Metric.ball 0 r) := by
    intro fs
    classical
    induction fs using Finset.induction_on with
    | empty => simpa using contDiffOn_const (c := (0 : ℝ))
    | @insert i fs hi ih =>
      have hsum : (fun x => ∑ j ∈ insert i fs, Real.exp (H * a j x)) =
          fun x => Real.exp (H * a i x) + ∑ j ∈ fs, Real.exp (H * a j x) := by
        funext x; exact Finset.sum_insert hi
      rw [hsum]
      exact (Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul (ha i))).add ih
  exact hg.add (contDiffOn_const.mul (hgen Finset.univ))

private lemma fderiv_highPenalty_eval {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {k : ℕ} (g : E' → ℝ) (a : Fin k → E' → ℝ) (c H : ℝ) (hH : H ≠ 0)
    (q : E') (hg : DifferentiableAt ℝ g q) (ha : ∀ i, DifferentiableAt ℝ (a i) q) (v : E') :
    fderiv ℝ (highPenalty g a c H) q v =
      fderiv ℝ g q v + ∑ i : Fin k, (c * Real.exp (H * a i q)) * fderiv ℝ (a i) q v := by
  have hF_diff : DifferentiableAt ℝ (highPenalty g a c H) q := by
    refine hg.add (DifferentiableAt.const_mul ?_ (c / H))
    exact DifferentiableAt.fun_sum fun i _ => ((ha i).const_mul H).exp
  let γ : ℝ → E' := fun t => q + t • v
  have hγ : HasDerivAt γ v 0 := by
    have hs : HasDerivAt (fun t : ℝ => t • v) ((1 : ℝ) • v) 0 :=
      (hasDerivAt_id' (0 : ℝ)).smul_const v
    rw [one_smul] at hs
    exact hs.const_add q
  have hγ0 : γ 0 = q := by simp [γ]
  have hF_deriv : HasDerivAt (fun t => highPenalty g a c H (γ t))
      (fderiv ℝ (highPenalty g a c H) q v) 0 := by
    have hFd : DifferentiableAt ℝ (highPenalty g a c H) (γ 0) := by rwa [hγ0]
    have hc := hFd.hasFDerivAt.comp_hasDerivAt 0 hγ
    rwa [hγ0] at hc
  have hg_deriv : HasDerivAt (fun t => g (γ t)) (fderiv ℝ g q v) 0 := by
    have hgd : DifferentiableAt ℝ g (γ 0) := by rwa [hγ0]
    have hc := hgd.hasFDerivAt.comp_hasDerivAt 0 hγ
    rwa [hγ0] at hc
  have hsum_deriv : HasDerivAt (fun t => c / H * ∑ i : Fin k, Real.exp (H * a i (γ t)))
      (∑ i : Fin k, (c * Real.exp (H * a i q)) * fderiv ℝ (a i) q v) 0 := by
    have hsum : HasDerivAt (fun t => ∑ i : Fin k, Real.exp (H * a i (γ t)))
        (∑ i : Fin k, Real.exp (H * a i q) * (H * fderiv ℝ (a i) q v)) 0 := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      have hai0 : DifferentiableAt ℝ (a i) (γ 0) := by
        rw [hγ0]
        exact ha i
      have hai_d : HasDerivAt (fun t => a i (γ t)) (fderiv ℝ (a i) q v) 0 := by
        have hc := hai0.hasFDerivAt.comp_hasDerivAt 0 hγ
        rwa [hγ0] at hc
      have hexp := (hai_d.const_mul H).exp
      simpa [hγ0] using hexp
    have hmul := hsum.const_mul (c / H)
    convert hmul using 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp [hH]
  exact hF_deriv.unique (hg_deriv.add hsum_deriv)

private lemma hessAt_highPenalty_eval {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {k : ℕ} (g : E' → ℝ) (a : Fin k → E' → ℝ) (c H : ℝ) (hH : H ≠ 0) {r : ℝ}
    (hg : ContDiffOn ℝ 2 g (Metric.ball 0 r))
    (ha : ∀ i, ContDiffOn ℝ 2 (a i) (Metric.ball 0 r))
    {q : E'} (hq : q ∈ Metric.ball (0 : E') r) (v : E') :
    hessAt (highPenalty g a c H) q v =
      (hessAt g q v + ∑ i : Fin k, (c * Real.exp (H * a i q)) * hessAt (a i) q v) +
        H * ∑ i : Fin k, (c * Real.exp (H * a i q)) * (fderiv ℝ (a i) q v) ^ 2 := by
  have hg_diff : ∀ z ∈ Metric.ball (0 : E') r, DifferentiableAt ℝ g z := fun z hz =>
    (hg.differentiableOn (by decide) z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  have ha_diff : ∀ i, ∀ z ∈ Metric.ball (0 : E') r, DifferentiableAt ℝ (a i) z := fun i z hz =>
    ((ha i).differentiableOn (by decide) z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  have hF_cd := contDiffOn_highPenalty g a c H hg ha
  have hf_diff (f : E' → ℝ) (hf : ContDiffOn ℝ 2 f (Metric.ball 0 r)) :
      DifferentiableAt ℝ (fderiv ℝ f) q := by
    have hf1 : ContDiffOn ℝ 1 (fderiv ℝ f) (Metric.ball 0 r) :=
      (hf.fderivWithin Metric.isOpen_ball.uniqueDiffOn (by norm_num)).congr
        fun z hz => (fderivWithin_of_isOpen Metric.isOpen_ball hz).symm
    exact (hf1.differentiableOn (by decide) q hq).differentiableAt (Metric.isOpen_ball.mem_nhds hq)
  let γ : ℝ → E' := fun t => q + t • v
  have hγ : HasDerivAt γ v 0 := by
    have hs : HasDerivAt (fun t : ℝ => t • v) ((1 : ℝ) • v) 0 :=
      (hasDerivAt_id' (0 : ℝ)).smul_const v
    rw [one_smul] at hs
    exact hs.const_add q
  have hγ0 : γ 0 = q := by simp [γ]
  have hγ_ball : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ Metric.ball (0 : E') r := by
    have hc : ContinuousAt γ 0 := hγ.continuousAt
    rw [ContinuousAt, hγ0] at hc
    exact hc.eventually (Metric.isOpen_ball.mem_nhds hq)
  have hderiv_eval (f : E' → ℝ) (hfd : DifferentiableAt ℝ (fderiv ℝ f) q) :
      HasDerivAt (fun t => fderiv ℝ f (γ t) v) (hessAt f q v) 0 := by
    have hfd0 : DifferentiableAt ℝ (fderiv ℝ f) (γ 0) := by rwa [hγ0]
    have hc : HasDerivAt (fun t => fderiv ℝ f (γ t)) (fderiv ℝ (fderiv ℝ f) q v) 0 := by
      have hcomp := hfd0.hasFDerivAt.comp_hasDerivAt 0 hγ
      rwa [hγ0] at hcomp
    simpa [hessAt, hγ0] using hc.clm_apply (hasDerivAt_const 0 v)
  have hlhs := hderiv_eval _ (hf_diff _ hF_cd)
  have hrhs_ev : (fun t => fderiv ℝ (highPenalty g a c H) (γ t) v) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => fderiv ℝ g (γ t) v +
        ∑ i : Fin k, (c * Real.exp (H * a i (γ t))) * fderiv ℝ (a i) (γ t) v) := by
    filter_upwards [hγ_ball] with t ht
    exact fderiv_highPenalty_eval g a c H hH (γ t) (hg_diff _ ht) (fun i => ha_diff i _ ht) v
  have hrhs_deriv : HasDerivAt
      (fun t => fderiv ℝ g (γ t) v +
        ∑ i : Fin k, (c * Real.exp (H * a i (γ t))) * fderiv ℝ (a i) (γ t) v)
      (hessAt g q v + ∑ i : Fin k,
        ((c * (Real.exp (H * a i q) * (H * fderiv ℝ (a i) q v))) * fderiv ℝ (a i) q v +
          (c * Real.exp (H * a i q)) * hessAt (a i) q v)) 0 := by
    refine (hderiv_eval g (hf_diff g hg)).add (HasDerivAt.fun_sum fun i _ => ?_)
    have hai0 : DifferentiableAt ℝ (a i) (γ 0) := by
      rw [hγ0]
      exact ha_diff i q hq
    have hai_d : HasDerivAt (fun t => a i (γ t)) (fderiv ℝ (a i) q v) 0 := by
      have hc := hai0.hasFDerivAt.comp_hasDerivAt 0 hγ
      rwa [hγ0] at hc
    have hexp := ((hai_d.const_mul H).exp).const_mul c
    have hexp' : HasDerivAt (fun t => c * Real.exp (H * a i (γ t)))
        (c * (Real.exp (H * a i q) * (H * fderiv ℝ (a i) q v))) 0 := by
      simpa [hγ0] using hexp
    have hterm : HasDerivAt (fun t => c * Real.exp (H * a i (γ t)) * fderiv ℝ (a i) (γ t) v)
        (c * (Real.exp (H * a i q) * (H * fderiv ℝ (a i) q v)) * fderiv ℝ (a i) q v +
          c * Real.exp (H * a i q) * hessAt (a i) q v) 0 := by
      have hm := hexp'.mul (hderiv_eval (a i) (hf_diff (a i) (ha i)))
      rw [hγ0] at hm
      exact hm
    exact hterm
  have heq := hlhs.unique (hrhs_deriv.congr_of_eventuallyEq hrhs_ev)
  rw [heq, Finset.sum_add_distrib, Finset.mul_sum]
  have hswap : ∀ A B C : ℝ, A + (B + C) = (A + C) + B := fun A B C => by ring
  rw [hswap]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma fderiv_eq_zero_of_ball_min {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {F : E' → ℝ} {r : ℝ} {x : E'} (hx_lt : ‖x‖ < r) (hmin : minimizesBall F r x)
    (hF_diff : DifferentiableAt ℝ F x) :
    fderiv ℝ F x = 0 := by
  ext v
  simp only [zero_apply]
  have hslope_ge : ∀ w : E', 0 ≤ fderiv ℝ F x w := by
    intro w
    let γ : ℝ → E' := fun t => x + t • w
    have hγ : HasDerivAt γ w 0 := by
      have hs : HasDerivAt (fun t : ℝ => t • w) ((1 : ℝ) • w) 0 :=
        (hasDerivAt_id' (0 : ℝ)).smul_const w
      rw [one_smul] at hs
      exact hs.const_add x
    have hd : HasDerivAt (fun t => F (γ t)) (fderiv ℝ F x w) 0 := by
      have hx0 : γ 0 = x := by simp [γ]
      have hFd : DifferentiableAt ℝ F (γ 0) := by rwa [hx0]
      have hc := hFd.hasFDerivAt.comp_hasDerivAt 0 hγ
      rwa [hx0] at hc
    by_contra hlt
    push Not at hlt
    have hslope := (tendsto_order.mp (hasDerivAt_iff_tendsto_slope.mp hd)).2 0 hlt
    have hs_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope (fun t => F (γ t)) 0 t < 0 :=
      hslope.filter_mono (nhdsWithin_mono 0 (fun _ ht => ne_of_gt ht))
    have hball_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖γ t‖ ≤ r := by
      have hc : ContinuousAt γ 0 := hγ.continuousAt
      have hlt_ball : γ 0 ∈ Metric.ball (0 : E') r := by
        simpa [γ, Metric.mem_ball, dist_zero_right] using hx_lt
      have hev := hc.eventually (Metric.isOpen_ball.mem_nhds hlt_ball)
      exact (hev.filter_mono nhdsWithin_le_nhds).mono fun t ht =>
        (by simpa [Metric.mem_ball, dist_zero_right] using ht : ‖γ t‖ < r).le
    obtain ⟨t, ht_neg, ht_ball, ht_pos⟩ :=
      (hs_pos.and (hball_ev.and self_mem_nhdsWithin)).exists
    have hF_ge : F x ≤ F (γ t) := hmin.2 (γ t) ht_ball
    have hdiv : (F (γ t) - F x) / t < 0 := by
      simpa [γ, slope_def_field, sub_zero] using ht_neg
    have ht0 : 0 < t := ht_pos
    have hneg : F (γ t) - F x < 0 := by
      have hm := mul_neg_of_neg_of_pos hdiv ht0
      rwa [div_mul_cancel₀ _ ht0.ne'] at hm
    linarith
  have h1 := hslope_ge v
  have h2 := hslope_ge (-v)
  rw [map_neg] at h2
  linarith

private lemma tendsto_clm_apply_seq {E' F' : Type}
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {L_seq : ℕ → (E' →L[ℝ] F')} {L₀ : E' →L[ℝ] F'}
    {u_seq : ℕ → E'} {u₀ : E'}
    (hL : Tendsto L_seq atTop (𝓝 L₀)) (hu : Tendsto u_seq atTop (𝓝 u₀)) :
    Tendsto (fun q => L_seq q (u_seq q)) atTop (𝓝 (L₀ u₀)) := by
  have hclm : Continuous (fun p : (E' →L[ℝ] F') × E' => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hpair : Tendsto (fun q => (L_seq q, u_seq q)) atTop (𝓝 (L₀, u₀)) := by
    rw [nhds_prod_eq]
    exact hL.prodMk hu
  exact (hclm.tendsto (L₀, u₀)).comp hpair

private lemma tendsto_hessAt_fn {E' : Type}
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {F_seq : ℕ → E' → ℝ} {f₀ : E' → ℝ}
    {z_seq : ℕ → E'} {z₀ : E'}
    {u_seq : ℕ → E'} {u₀ : E'}
    (hf : Tendsto (fun q => fderiv ℝ (fderiv ℝ (F_seq q)) (z_seq q)) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ f₀) z₀)))
    (hu : Tendsto u_seq atTop (𝓝 u₀)) :
    Tendsto (fun q => hessAt (F_seq q) (z_seq q) (u_seq q)) atTop (𝓝 (hessAt f₀ z₀ u₀)) :=
  tendsto_clm_apply_seq (tendsto_clm_apply_seq hf hu) hu

end M512Work
open M512Work

theorem verifiedM512 (hM508 : M508) (hM511 : M511) : M512 := by
  intro d k g a c y hp
  by_cases hd : d = 0
  · subst hd
    refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with H _
    refine ⟨0, by rw [norm_zero]; exact zero_lt_one, ?_, ?_, ?_⟩
    · refine ⟨by rw [norm_zero]; exact zero_le_one, fun z _ => by rw [Subsingleton.elim z 0]⟩
    · intro z _; exact Subsingleton.elim z 0
    · intro v hv; exact absurd (Subsingleton.elim v 0) hv
  have : NeZero d := ⟨hd⟩
  classical
  let w : Fin k → ℝ := fun i => if a i 0 = 0 then c * Real.exp (fderiv ℝ (a i) 0 y) else 0
  let L : Vec d → ℝ := fun x => g x + ∑ i : Fin k, w i * a i x
  change 0 < c ∧ ContDiffAt ℝ 2 g 0 ∧ (∀ i, ContDiffAt ℝ 2 (a i) 0 ∧ a i 0 ≤ 0) ∧
    fderiv ℝ L 0 = 0 ∧ ∀ v, v ≠ 0 → (∀ i, a i 0 = 0 → fderiv ℝ (a i) 0 v = 0) → 0 < hessAt L 0 v
    at hp
  obtain ⟨hc_pos, hg_cd, ha_props, hL_grad, hL_hess⟩ := hp
  have ha_cd : ∀ i, ContDiffAt ℝ 2 (a i) 0 := fun i => (ha_props i).1
  have ha_le : ∀ i, a i 0 ≤ 0 := fun i => (ha_props i).2
  -- Choose ball 0 (2 * r₂) on which g and a i are C² and inactive constraints are negative
  obtain ⟨u_g, hu_g, hcd_g_raw⟩ := hg_cd.contDiffOn (m := 2) le_rfl (by decide)
  obtain ⟨r_g, hr_g, hsub_g⟩ := Metric.mem_nhds_iff.mp hu_g
  obtain ⟨r_a, hr_a, ha_cd_raw⟩ := contDiffOn_balls_fin a ha_cd
  let R_base := min r_g r_a
  have hR_base : 0 < R_base := lt_min hr_g hr_a
  have hg_cd_base : ContDiffOn ℝ 2 g (Metric.ball 0 R_base) :=
    hcd_g_raw.mono (hsub_g.trans' (Metric.ball_subset_ball (min_le_left _ _)))
  have ha_cd_base : ∀ i, ContDiffOn ℝ 2 (a i) (Metric.ball 0 R_base) := fun i =>
    (ha_cd_raw i).mono (Metric.ball_subset_ball (min_le_right _ _))
  obtain ⟨r_b, hr_b, M₁, M₂, hM₁, hM₂, hderiv_bd⟩ := deriv_bounds_fin a hR_base ha_cd_base
  obtain ⟨r_in, hr_in, α, hα_pos, hinactive⟩ := inactive_bounds_fin a hR_base ha_cd_base ha_le
  let r₂ := (min (min R_base r_b) r_in) / 2
  have hr₂_pos : 0 < r₂ := by
    have hm : 0 < min (min R_base r_b) r_in := lt_min (lt_min hR_base hr_b) hr_in
    dsimp only [r₂]
    linarith
  have h2r₂_base : 2 * r₂ ≤ R_base := by
    have : 2 * r₂ = min (min R_base r_b) r_in := by dsimp only [r₂]; ring
    linarith [min_le_left R_base r_b, min_le_left (min R_base r_b) r_in]
  have h2r₂_b : 2 * r₂ ≤ r_b := by
    have : 2 * r₂ = min (min R_base r_b) r_in := by dsimp only [r₂]; ring
    linarith [min_le_right R_base r_b, min_le_left (min R_base r_b) r_in]
  have h2r₂_in : 2 * r₂ ≤ r_in := by
    have : 2 * r₂ = min (min R_base r_b) r_in := by dsimp only [r₂]; ring
    linarith [min_le_right (min R_base r_b) r_in]
  have hg_cd_2r : ContDiffOn ℝ 2 g (Metric.ball 0 (2 * r₂)) :=
    hg_cd_base.mono (Metric.ball_subset_ball h2r₂_base)
  have ha_cd_2r : ∀ i, ContDiffOn ℝ 2 (a i) (Metric.ball 0 (2 * r₂)) := fun i =>
    (ha_cd_base i).mono (Metric.ball_subset_ball h2r₂_base)
  have hf_g_cont0 : ContinuousAt (fderiv ℝ (fderiv ℝ g)) 0 := by
    have hf1 : ContDiffOn ℝ 1 (fderiv ℝ g) (Metric.ball 0 (2 * r₂)) :=
      (hg_cd_2r.fderivWithin Metric.isOpen_ball.uniqueDiffOn (by norm_num)).congr
        fun q hq => (fderivWithin_of_isOpen Metric.isOpen_ball hq).symm
    have hf2 : ContDiffOn ℝ 0 (fderiv ℝ (fderiv ℝ g)) (Metric.ball 0 (2 * r₂)) :=
      (hf1.fderivWithin Metric.isOpen_ball.uniqueDiffOn (by norm_num)).congr
        fun q hq => (fderivWithin_of_isOpen Metric.isOpen_ball hq).symm
    exact hf2.continuousOn.continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by linarith)))
  have hf_a_cont0 : ∀ i, ContinuousAt (fderiv ℝ (a i)) 0 := fun i => by
    have hf1 : ContDiffOn ℝ 1 (fderiv ℝ (a i)) (Metric.ball 0 (2 * r₂)) :=
      ((ha_cd_2r i).fderivWithin Metric.isOpen_ball.uniqueDiffOn (by norm_num)).congr
        fun q hq => (fderivWithin_of_isOpen Metric.isOpen_ball hq).symm
    exact hf1.continuousOn.continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by linarith)))
  have hf2_a_cont0 : ∀ i, ContinuousAt (fderiv ℝ (fderiv ℝ (a i))) 0 := fun i => by
    have hf1 : ContDiffOn ℝ 1 (fderiv ℝ (a i)) (Metric.ball 0 (2 * r₂)) :=
      ((ha_cd_2r i).fderivWithin Metric.isOpen_ball.uniqueDiffOn (by norm_num)).congr
        fun q hq => (fderivWithin_of_isOpen Metric.isOpen_ball hq).symm
    have hf2 : ContDiffOn ℝ 0 (fderiv ℝ (fderiv ℝ (a i))) (Metric.ball 0 (2 * r₂)) :=
      (hf1.fderivWithin Metric.isOpen_ball.uniqueDiffOn (by norm_num)).congr
        fun q hq => (fderivWithin_of_isOpen Metric.isOpen_ball hq).symm
    exact hf2.continuousOn.continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by linarith)))
  -- Continuous retraction onto closedBall 0 r₂ to apply hM511 cleanly on compact closedBall 0 r₁
  let retract : Vec d → Vec d := fun x => (r₂ / max r₂ ‖x‖) • x
  have hret_cont : Continuous retract := by
    have hsc : Continuous (fun x : Vec d => r₂ / max r₂ ‖x‖) :=
      continuous_const.div (continuous_const.max continuous_norm) fun x =>
        ne_of_gt (lt_of_lt_of_le hr₂_pos (le_max_left r₂ ‖x‖))
    exact hsc.smul continuous_id
  have hret_ball : ∀ x : Vec d, retract x ∈ Metric.closedBall (0 : Vec d) r₂ := fun x => by
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp only [retract]
    have hmax_pos : 0 < max r₂ ‖x‖ := lt_of_lt_of_le hr₂_pos (le_max_left r₂ ‖x‖)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr₂_pos hmax_pos)]
    calc r₂ / max r₂ ‖x‖ * ‖x‖
        ≤ r₂ / max r₂ ‖x‖ * max r₂ ‖x‖ :=
          mul_le_mul_of_nonneg_left (le_max_right r₂ ‖x‖) (div_pos hr₂_pos hmax_pos).le
      _ = r₂ := div_mul_cancel₀ r₂ hmax_pos.ne'
  have hret_id : ∀ x ∈ Metric.closedBall (0 : Vec d) r₂, retract x = x := fun x hx => by
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    dsimp only [retract]
    rw [max_eq_left hx, div_self hr₂_pos.ne', one_smul]
  let g' : Vec d → ℝ := fun x => g (retract x)
  let a' : Fin k → Vec d → ℝ := fun i x => a i (retract x)
  have hg'_eq : g' =ᶠ[𝓝 (0 : Vec d)] g :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr₂_pos) fun x hx => by
      simp [g', hret_id x (Metric.ball_subset_closedBall hx)]
  have ha'_eq : ∀ i, a' i =ᶠ[𝓝 (0 : Vec d)] a i := fun i =>
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr₂_pos) fun x hx => by
      simp [a', hret_id x (Metric.ball_subset_closedBall hx)]
  have hg'_cont : Continuous g' :=
    hg_cd_2r.continuousOn.comp_continuous hret_cont fun x =>
      Metric.closedBall_subset_ball (by linarith) (hret_ball x)
  have ha'_cont : ∀ i, Continuous (a' i) := fun i =>
    (ha_cd_2r i).continuousOn.comp_continuous hret_cont fun x =>
      Metric.closedBall_subset_ball (by linarith) (hret_ball x)
  -- Verify penaltyOK g' a' c y
  have h0_ball : (0 : Vec d) ∈ Metric.closedBall (0 : Vec d) r₂ := Metric.mem_closedBall_self hr₂_pos.le
  have ha'_0 : ∀ i, a' i 0 = a i 0 := fun i => by simp [a', hret_id 0 h0_ball]
  have hf_a'_0 : ∀ i, fderiv ℝ (a' i) 0 = fderiv ℝ (a i) 0 := fun i => (ha'_eq i).fderiv_eq
  let w' : Fin k → ℝ := fun i => if a' i 0 = 0 then c * Real.exp (fderiv ℝ (a' i) 0 y) else 0
  have hw'_eq : w' = w := by
    funext i
    simp only [w', w, ha'_0 i, hf_a'_0 i]
  let L' : Vec d → ℝ := fun x => g' x + ∑ i : Fin k, w' i * a' i x
  have hL'_eq : L' =ᶠ[𝓝 (0 : Vec d)] L :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr₂_pos) fun x hx => by
      dsimp only [L', L]
      rw [hw'_eq]
      simp [g', a', hret_id x (Metric.ball_subset_closedBall hx)]
  have hp' : penaltyOK g' a' c y := by
    change 0 < c ∧ ContDiffAt ℝ 2 g' 0 ∧ (∀ i, ContDiffAt ℝ 2 (a' i) 0 ∧ a' i 0 ≤ 0) ∧
      fderiv ℝ L' 0 = 0 ∧
      ∀ v, v ≠ 0 → (∀ i, a' i 0 = 0 → fderiv ℝ (a' i) 0 v = 0) → 0 < hessAt L' 0 v
    refine ⟨hc_pos, hg_cd.congr_of_eventuallyEq hg'_eq,
      fun i => ⟨(ha_cd i).congr_of_eventuallyEq (ha'_eq i), by rw [ha'_0]; exact ha_le i⟩,
      ?_, ?_⟩
    · rw [hL'_eq.fderiv_eq]
      exact hL_grad
    · intro v hv ha0
      have hL1 : fderiv ℝ L' =ᶠ[𝓝 (0 : Vec d)] fderiv ℝ L :=
        Filter.Eventually.mono hL'_eq.eventuallyEq_nhds fun x hx => hx.fderiv_eq
      have hL2 : fderiv ℝ (fderiv ℝ L') 0 = fderiv ℝ (fderiv ℝ L) 0 := hL1.fderiv_eq
      change fderiv ℝ (fderiv ℝ L') 0 v v > 0
      rw [hL2]
      exact hL_hess v hv fun i hi => by
        rw [← hf_a'_0 i]
        exact ha0 i (by rw [ha'_0]; exact hi)
  obtain ⟨r₁, C₁, hr₁_pos, hC₁_pos, hM511_res⟩ := hM511 d k g' a' c y hp'
  let r := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
  have hr_r₁ : r ≤ r₁ := min_le_left _ _
  have hr_r₂ : r ≤ r₂ := min_le_right _ _
  -- Step 1: Existence of a minimizer x_H of F' on closedBall 0 r₁
  have hex_min : ∀ H : ℝ, 0 < H → ∃ x : Vec d, minimizesBall (highPenalty g' a' c H) r₁ x := by
    intro H _
    have hsum_cont : Continuous (fun x : Vec d => ∑ i : Fin k, Real.exp (H * a' i x)) := by
      have hgen : ∀ fs : Finset (Fin k),
          Continuous (fun x : Vec d => ∑ i ∈ fs, Real.exp (H * a' i x)) := by
        intro fs
        induction fs using Finset.induction_on with
        | empty => simp [continuous_const]
        | @insert i fs hi ih =>
          have hs : (fun x : Vec d => ∑ j ∈ insert i fs, Real.exp (H * a' j x)) =
              fun x => Real.exp (H * a' i x) + ∑ j ∈ fs, Real.exp (H * a' j x) := by
            funext x; exact Finset.sum_insert hi
          rw [hs]
          exact (Real.continuous_exp.comp ((ha'_cont i).const_mul H)).add ih
      exact hgen Finset.univ
    have hF'_cont : Continuous (highPenalty g' a' c H) :=
      hg'_cont.add (continuous_const.mul hsum_cont)
    have hne : (Metric.closedBall (0 : Vec d) r₁).Nonempty :=
      ⟨0, Metric.mem_closedBall_self hr₁_pos.le⟩
    obtain ⟨x, hx_mem, hx_min⟩ :=
      (isCompact_closedBall (0 : Vec d) r₁).exists_isMinOn hne hF'_cont.continuousOn
    refine ⟨x, (by simpa [Metric.mem_closedBall, dist_zero_right] using hx_mem), fun z hz => ?_⟩
    exact hx_min (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
  -- Step 2: Uniform strict Hessian positivity on segments between F'-minimizers via hM508
  have ha_diff_2r : ∀ i, ∀ q ∈ Metric.ball (0 : Vec d) (2 * r₂), DifferentiableAt ℝ (a i) q :=
    fun i q hq =>
      ((ha_cd_2r i).differentiableOn (by decide) q hq).differentiableAt
        (Metric.isOpen_ball.mem_nhds hq)
  have hf_a_diff_2r : ∀ i, ∀ q ∈ Metric.ball (0 : Vec d) (2 * r₂),
      DifferentiableAt ℝ (fderiv ℝ (a i)) q := fun i q hq => by
    have hf1 : ContDiffOn ℝ 1 (fderiv ℝ (a i)) (Metric.ball 0 (2 * r₂)) :=
      ((ha_cd_2r i).fderivWithin Metric.isOpen_ball.uniqueDiffOn (by norm_num)).congr
        fun z hz => (fderivWithin_of_isOpen Metric.isOpen_ball hz).symm
    exact (hf1.differentiableOn (by decide) q hq).differentiableAt
      (Metric.isOpen_ball.mem_nhds hq)
  have ha_quad_approx : ∀ i : Fin k, ∀ q ∈ Metric.ball (0 : Vec d) r₂,
      |a i q - a i 0 - fderiv ℝ (a i) 0 q| ≤ M₂ * ‖q‖ ^ 2 := by
    intro i q hq
    have hq_norm : ‖q‖ < r₂ := by simpa [Metric.mem_ball, dist_zero_right] using hq
    have hball_sub : Metric.closedBall (0 : Vec d) ‖q‖ ⊆ Metric.ball (0 : Vec d) (2 * r₂) :=
      Metric.closedBall_subset_ball (lt_of_le_of_lt hq_norm.le (by linarith))
    have hlip : ∀ z ∈ Metric.closedBall (0 : Vec d) ‖q‖,
        ‖fderiv ℝ (a i) z - fderiv ℝ (a i) 0‖ ≤ M₂ * ‖q‖ := by
      intro z hz
      have h0 : (0 : Vec d) ∈ Metric.closedBall (0 : Vec d) ‖q‖ :=
        Metric.mem_closedBall_self (norm_nonneg _)
      have hz_mvt := Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun w hw => hf_a_diff_2r i w (hball_sub hw))
        (fun w hw => (hderiv_bd i w (Metric.ball_subset_ball h2r₂_b (hball_sub hw))).2)
        (convex_closedBall (0 : Vec d) ‖q‖) h0 hz
      simpa only [sub_zero] using hz_mvt.trans
        (mul_le_mul_of_nonneg_left (by simpa [Metric.mem_closedBall, dist_zero_right] using hz) hM₂)
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le'
      (f := a i) (φ := fderiv ℝ (a i) 0) (C := M₂ * ‖q‖)
      (fun z hz => ha_diff_2r i z (hball_sub hz)) hlip
      (convex_closedBall (0 : Vec d) ‖q‖)
      (Metric.mem_closedBall_self (norm_nonneg _))
      (by rw [Metric.mem_closedBall, dist_zero_right])
    simpa [Real.norm_eq_abs, sq, mul_assoc] using hmvt
  have hunif_hess : ∀ᶠ H in atTop, ∀ x z : Vec d,
      minimizesBall (highPenalty g' a' c H) r₁ x →
      minimizesBall (highPenalty g' a' c H) r₁ z →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : Vec d, v ≠ 0 →
        0 < hessAt (highPenalty g a c H) ((1 - t) • x + t • z) v := by
    by_contra hnot
    have hfreq : ∀ m : ℕ, ∃ H ≥ (m : ℝ), ∃ x z : Vec d,
        minimizesBall (highPenalty g' a' c H) r₁ x ∧
        minimizesBall (highPenalty g' a' c H) r₁ z ∧
        ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ v : Vec d, v ≠ 0 ∧
          hessAt (highPenalty g a c H) ((1 - t) • x + t • z) v ≤ 0 := by
      rw [Filter.not_eventually, Filter.frequently_atTop] at hnot
      intro m
      obtain ⟨H, hHm, hbad⟩ := hnot (m : ℝ)
      push Not at hbad
      exact ⟨H, hHm, hbad⟩
    let H : ℕ → ℝ := fun m => Classical.choose (hfreq m)
    have hHm : ∀ m : ℕ, (m : ℝ) ≤ H m := fun m => (Classical.choose_spec (hfreq m)).1
    have hH_top : Tendsto H atTop atTop :=
      tendsto_atTop_mono hHm tendsto_natCast_atTop_atTop
    let xm : ℕ → Vec d := fun m => Classical.choose (Classical.choose_spec (hfreq m)).2
    let zm : ℕ → Vec d := fun m =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hfreq m)).2)
    have hspec2 : ∀ m,
        minimizesBall (highPenalty g' a' c (H m)) r₁ (xm m) ∧
        minimizesBall (highPenalty g' a' c (H m)) r₁ (zm m) ∧
        ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ v : Vec d, v ≠ 0 ∧
          hessAt (highPenalty g a c (H m)) ((1 - t) • xm m + t • zm m) v ≤ 0 := fun m =>
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hfreq m)).2)
    let tm : ℕ → ℝ := fun m => Classical.choose (hspec2 m).2.2
    have htm_mem : ∀ m, tm m ∈ Set.Icc (0 : ℝ) 1 := fun m =>
      (Classical.choose_spec (hspec2 m).2.2).1
    let vm_raw : ℕ → Vec d := fun m =>
      Classical.choose (Classical.choose_spec (hspec2 m).2.2).2
    have hvm_ne : ∀ m, vm_raw m ≠ 0 := fun m =>
      (Classical.choose_spec (Classical.choose_spec (hspec2 m).2.2).2).1
    have hvm_hess : ∀ m,
        hessAt (highPenalty g a c (H m)) ((1 - tm m) • xm m + tm m • zm m) (vm_raw m) ≤ 0 :=
      fun m => (Classical.choose_spec (Classical.choose_spec (hspec2 m).2.2).2).2
    let vm : ℕ → Vec d := fun m => (‖vm_raw m‖)⁻¹ • vm_raw m
    have hvm_norm : ∀ m, ‖vm m‖ = 1 := fun m => by
      have hpos : 0 < ‖vm_raw m‖ := norm_pos_iff.mpr (hvm_ne m)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    let qm : ℕ → Vec d := fun m => (1 - tm m) • xm m + tm m • zm m
    have hvm_hess_norm : ∀ m, hessAt (highPenalty g a c (H m)) (qm m) (vm m) ≤ 0 := fun m => by
      have hscale : hessAt (highPenalty g a c (H m)) (qm m) (vm m) =
          (‖vm_raw m‖)⁻¹ * ((‖vm_raw m‖)⁻¹ *
            hessAt (highPenalty g a c (H m)) (qm m) (vm_raw m)) := by
        unfold hessAt
        dsimp only [vm]
        rw [map_smul, map_smul]
        rfl
      rw [hscale]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _))
        (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) (hvm_hess m))
    have hM511_1 := hH_top.eventually (hM511_res 1 zero_lt_one)
    have hqm_bd : ∀ᶠ m in atTop, ‖qm m‖ ≤ C₁ / H m := by
      have hHpos : ∀ᶠ m in atTop, 0 < H m :=
        (tendsto_atTop.mp hH_top) 1 |>.mono fun _ h => by linarith
      filter_upwards [hM511_1, hHpos] with m hm _
      have hxm := (hm (xm m) (hspec2 m).1).1
      have hzm := (hm (zm m) (hspec2 m).2.1).1
      have ht0 : 0 ≤ tm m := (htm_mem m).1
      have ht1 : 0 ≤ 1 - tm m := sub_nonneg.mpr (htm_mem m).2
      calc ‖(1 - tm m) • xm m + tm m • zm m‖
          ≤ ‖(1 - tm m) • xm m‖ + ‖tm m • zm m‖ := norm_add_le _ _
        _ = (1 - tm m) * ‖xm m‖ + tm m * ‖zm m‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg ht1, abs_of_nonneg ht0]
        _ ≤ (1 - tm m) * (C₁ / H m) + tm m * (C₁ / H m) := by gcongr
        _ = C₁ / H m := by ring
    have hqm_lim : Tendsto qm atTop (𝓝 0) := by
      have hdiv0 : Tendsto (fun m => C₁ / H m) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hH_top
      exact tendsto_iff_norm_sub_tendsto_zero.mpr (by
        simpa only [sub_zero] using
          tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv0
            (Eventually.of_forall fun m => norm_nonneg (qm m)) hqm_bd)
    have hqm_ball : ∀ᶠ m in atTop, qm m ∈ Metric.ball (0 : Vec d) r₂ :=
      hqm_lim.eventually (Metric.ball_mem_nhds 0 hr₂_pos)
    -- Weight convergence for active and inactive constraints
    have hw_lim : ∀ i : Fin k, Tendsto (fun m => c * Real.exp (H m * a i (qm m))) atTop (𝓝 (w i)) := by
      intro i
      by_cases hi : a i 0 = 0
      · have hwi : w i = c * Real.exp (fderiv ℝ (a i) 0 y) := by
          dsimp only [w]
          split_ifs
          rfl
        rw [hwi]
        refine Tendsto.const_mul c (Real.continuous_exp.continuousAt.tendsto.comp ?_)
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hM511_ε := hH_top.eventually (hM511_res (ε / 2) (half_pos hε))
        have hH_big : ∀ᶠ m in atTop, C₁ / r₂ + (2 * M₂ * C₁ ^ 2 + 1) / (ε / 2) + 1 ≤ H m :=
          (tendsto_atTop.mp hH_top) _
        filter_upwards [hM511_1, hM511_ε, hqm_ball, hH_big] with m hm1 hmε hqb hHb
        have hHpos : 0 < H m := by
          have : 0 ≤ C₁ / r₂ := div_nonneg hC₁_pos.le hr₂_pos.le
          have : 0 ≤ (2 * M₂ * C₁ ^ 2 + 1) / (ε / 2) :=
            div_nonneg (by positivity) (half_pos hε).le
          linarith
        have hC1r : C₁ / H m < r₂ := by
          have : C₁ / r₂ < H m := by
            have : 0 ≤ (2 * M₂ * C₁ ^ 2 + 1) / (ε / 2) :=
              div_nonneg (by positivity) (half_pos hε).le
            linarith
          have hmul : C₁ < r₂ * H m := by
            have := (div_lt_iff₀ hr₂_pos).mp this
            linarith
          exact (div_lt_iff₀ hHpos).mpr hmul
        have hxm_lt : ‖xm m‖ < r₂ := (hm1 (xm m) (hspec2 m).1).1.trans_lt hC1r
        have hzm_lt : ‖zm m‖ < r₂ := (hm1 (zm m) (hspec2 m).2.1).1.trans_lt hC1r
        have hxm_ball : xm m ∈ Metric.ball (0 : Vec d) r₂ := by
          simpa [Metric.mem_ball, dist_zero_right] using hxm_lt
        have hzm_ball : zm m ∈ Metric.ball (0 : Vec d) r₂ := by
          simpa [Metric.mem_ball, dist_zero_right] using hzm_lt
        have hax_eq : a' i (xm m) = a i (xm m) := by
          simp [a', hret_id (xm m) (Metric.ball_subset_closedBall hxm_ball)]
        have haz_eq : a' i (zm m) = a i (zm m) := by
          simp [a', hret_id (zm m) (Metric.ball_subset_closedBall hzm_ball)]
        have hax_ε := (hmε (xm m) (hspec2 m).1).2 i (by rw [ha'_0]; exact hi)
        have haz_ε := (hmε (zm m) (hspec2 m).2.1).2 i (by rw [ha'_0]; exact hi)
        rw [hax_eq, hf_a'_0 i] at hax_ε
        rw [haz_eq, hf_a'_0 i] at haz_ε
        have hqx := ha_quad_approx i (xm m) hxm_ball
        have hqz := ha_quad_approx i (zm m) hzm_ball
        have hqq := ha_quad_approx i (qm m) hqb
        rw [hi, sub_zero] at hqx hqz hqq
        have hxm_le : ‖xm m‖ ≤ C₁ / H m := (hm1 (xm m) (hspec2 m).1).1
        have hzm_le : ‖zm m‖ ≤ C₁ / H m := (hm1 (zm m) (hspec2 m).2.1).1
        have hqm_le : ‖qm m‖ ≤ C₁ / H m := by
          have ht0 : 0 ≤ tm m := (htm_mem m).1
          have ht1 : 0 ≤ 1 - tm m := sub_nonneg.mpr (htm_mem m).2
          calc ‖(1 - tm m) • xm m + tm m • zm m‖
              ≤ (1 - tm m) * ‖xm m‖ + tm m * ‖zm m‖ := by
                  calc ‖(1 - tm m) • xm m + tm m • zm m‖
                      ≤ ‖(1 - tm m) • xm m‖ + ‖tm m • zm m‖ := norm_add_le _ _
                    _ = (1 - tm m) * ‖xm m‖ + tm m * ‖zm m‖ := by
                        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                          abs_of_nonneg ht1, abs_of_nonneg ht0]
            _ ≤ (1 - tm m) * (C₁ / H m) + tm m * (C₁ / H m) := by gcongr
            _ = C₁ / H m := by ring
        have hlin_comb : a i (qm m) - ((1 - tm m) * a i (xm m) + tm m * a i (zm m)) =
            (a i (qm m) - fderiv ℝ (a i) 0 (qm m)) -
              (1 - tm m) * (a i (xm m) - fderiv ℝ (a i) 0 (xm m)) -
              tm m * (a i (zm m) - fderiv ℝ (a i) 0 (zm m)) := by
          have hfl : fderiv ℝ (a i) 0 (qm m) =
              (1 - tm m) * fderiv ℝ (a i) 0 (xm m) + tm m * fderiv ℝ (a i) 0 (zm m) := by
            dsimp only [qm]
            rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          linarith
        have hrem_bd : |a i (qm m) - ((1 - tm m) * a i (xm m) + tm m * a i (zm m))| ≤
            2 * M₂ * (C₁ / H m) ^ 2 := by
          have ht0 : 0 ≤ tm m := (htm_mem m).1
          have ht1 : 0 ≤ 1 - tm m := sub_nonneg.mpr (htm_mem m).2
          have h1 : |a i (qm m) - fderiv ℝ (a i) 0 (qm m)| ≤ M₂ * (C₁ / H m) ^ 2 :=
            hqq.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hqm_le 2) hM₂)
          have h2 : |a i (xm m) - fderiv ℝ (a i) 0 (xm m)| ≤ M₂ * (C₁ / H m) ^ 2 :=
            hqx.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hxm_le 2) hM₂)
          have h3 : |a i (zm m) - fderiv ℝ (a i) 0 (zm m)| ≤ M₂ * (C₁ / H m) ^ 2 :=
            hqz.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hzm_le 2) hM₂)
          rw [hlin_comb]
          calc |(a i (qm m) - fderiv ℝ (a i) 0 (qm m)) -
                  (1 - tm m) * (a i (xm m) - fderiv ℝ (a i) 0 (xm m)) -
                  tm m * (a i (zm m) - fderiv ℝ (a i) 0 (zm m))|
              ≤ |a i (qm m) - fderiv ℝ (a i) 0 (qm m) -
                  (1 - tm m) * (a i (xm m) - fderiv ℝ (a i) 0 (xm m))| +
                  |tm m * (a i (zm m) - fderiv ℝ (a i) 0 (zm m))| := abs_sub _ _
            _ ≤ (|a i (qm m) - fderiv ℝ (a i) 0 (qm m)| +
                  |(1 - tm m) * (a i (xm m) - fderiv ℝ (a i) 0 (xm m))|) +
                  |tm m * (a i (zm m) - fderiv ℝ (a i) 0 (zm m))| := by
                  gcongr
                  exact abs_sub _ _
            _ = |a i (qm m) - fderiv ℝ (a i) 0 (qm m)| +
                  (1 - tm m) * |a i (xm m) - fderiv ℝ (a i) 0 (xm m)| +
                  tm m * |a i (zm m) - fderiv ℝ (a i) 0 (zm m)| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg ht1, abs_of_nonneg ht0]
            _ ≤ M₂ * (C₁ / H m) ^ 2 + (1 - tm m) * (M₂ * (C₁ / H m) ^ 2) +
                  tm m * (M₂ * (C₁ / H m) ^ 2) := by gcongr
            _ = 2 * M₂ * (C₁ / H m) ^ 2 := by ring
        have hH_rem : H m * |a i (qm m) - ((1 - tm m) * a i (xm m) + tm m * a i (zm m))| < ε / 2 := by
          have hbound : H m * (2 * M₂ * (C₁ / H m) ^ 2) = 2 * M₂ * C₁ ^ 2 / H m := by
            field_simp [hHpos.ne']
          have hlt : 2 * M₂ * C₁ ^ 2 / H m < ε / 2 := by
            have h1 : (2 * M₂ * C₁ ^ 2 + 1) / (ε / 2) < H m := by
              have : 0 ≤ C₁ / r₂ := div_nonneg hC₁_pos.le hr₂_pos.le
              linarith
            have h2 := (div_lt_iff₀ (half_pos hε)).mp h1
            have h3 : (2 * M₂ * C₁ ^ 2 + 1) / H m < ε / 2 := (div_lt_iff₀ hHpos).mpr (by linarith)
            have h4 : 2 * M₂ * C₁ ^ 2 / H m < (2 * M₂ * C₁ ^ 2 + 1) / H m := by
              apply div_lt_div_of_pos_right _ hHpos
              linarith
            linarith
          exact (mul_le_mul_of_nonneg_left hrem_bd hHpos.le).trans_lt (hbound ▸ hlt)
        have hcomb_ε : |(1 - tm m) * (H m * a i (xm m)) + tm m * (H m * a i (zm m)) -
            fderiv ℝ (a i) 0 y| < ε / 2 := by
          have ht0 : 0 ≤ tm m := (htm_mem m).1
          have ht1 : 0 ≤ 1 - tm m := sub_nonneg.mpr (htm_mem m).2
          have heq : (1 - tm m) * (H m * a i (xm m)) + tm m * (H m * a i (zm m)) -
              fderiv ℝ (a i) 0 y =
              (1 - tm m) * (H m * a i (xm m) - fderiv ℝ (a i) 0 y) +
                tm m * (H m * a i (zm m) - fderiv ℝ (a i) 0 y) := by ring
          rw [heq]
          calc |(1 - tm m) * (H m * a i (xm m) - fderiv ℝ (a i) 0 y) +
                  tm m * (H m * a i (zm m) - fderiv ℝ (a i) 0 y)|
              ≤ (1 - tm m) * |H m * a i (xm m) - fderiv ℝ (a i) 0 y| +
                  tm m * |H m * a i (zm m) - fderiv ℝ (a i) 0 y| := by
                  calc _ ≤ |(1 - tm m) * (H m * a i (xm m) - fderiv ℝ (a i) 0 y)| +
                        |tm m * (H m * a i (zm m) - fderiv ℝ (a i) 0 y)| := abs_add_le _ _
                    _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg ht1, abs_of_nonneg ht0]
            _ < (1 - tm m) * (ε / 2) + tm m * (ε / 2) := by
                  rcases eq_or_lt_of_le ht0 with ht0eq | ht0pos
                  · rw [← ht0eq]
                    simp [hax_ε]
                  · rcases eq_or_lt_of_le ht1 with ht1eq | ht1pos
                    · rw [← ht1eq]
                      have htm1 : tm m = 1 := by linarith
                      rw [htm1]
                      simp [haz_ε]
                    · exact add_lt_add (mul_lt_mul_of_pos_left hax_ε ht1pos)
                        (mul_lt_mul_of_pos_left haz_ε ht0pos)
            _ = ε / 2 := by ring
        rw [Real.dist_eq]
        have hsplit : H m * a i (qm m) - fderiv ℝ (a i) 0 y =
            H m * (a i (qm m) - ((1 - tm m) * a i (xm m) + tm m * a i (zm m))) +
              ((1 - tm m) * (H m * a i (xm m)) + tm m * (H m * a i (zm m)) -
                fderiv ℝ (a i) 0 y) := by ring
        rw [hsplit]
        calc |H m * (a i (qm m) - ((1 - tm m) * a i (xm m) + tm m * a i (zm m))) +
                ((1 - tm m) * (H m * a i (xm m)) + tm m * (H m * a i (zm m)) -
                  fderiv ℝ (a i) 0 y)|
            ≤ |H m * (a i (qm m) - ((1 - tm m) * a i (xm m) + tm m * a i (zm m)))| +
                |(1 - tm m) * (H m * a i (xm m)) + tm m * (H m * a i (zm m)) -
                  fderiv ℝ (a i) 0 y| := abs_add_le _ _
          _ < ε / 2 + ε / 2 := by
              rw [abs_mul, abs_of_pos hHpos]
              exact add_lt_add hH_rem hcomb_ε
          _ = ε := add_halves ε
      · have hwi : w i = 0 := by
          dsimp only [w]
          split_ifs
          rfl
        rw [hwi]
        have hq_in : ∀ᶠ m in atTop, qm m ∈ Metric.ball (0 : Vec d) r_in :=
          hqm_lim.eventually (Metric.ball_mem_nhds 0 hr_in)
        have hH_pos : ∀ᶠ m in atTop, 0 < H m :=
          (tendsto_atTop.mp hH_top) 1 |>.mono fun _ h => by linarith
        have hbd_in : ∀ᶠ m in atTop, c * Real.exp (H m * a i (qm m)) ≤ c / α / H m := by
          filter_upwards [hq_in, hH_pos] with m hqm hHm
          have hai_le : a i (qm m) ≤ -α := hinactive i hi (qm m) hqm
          have h1 : H m * a i (qm m) ≤ -(α * H m) := by nlinarith
          have h2 : Real.exp (H m * a i (qm m)) ≤ (Real.exp (α * H m))⁻¹ := by
            rw [← Real.exp_neg]
            exact Real.exp_le_exp.mpr h1
          have h3 : α * H m ≤ Real.exp (α * H m) := by linarith [Real.add_one_le_exp (α * H m)]
          have h4 : (Real.exp (α * H m))⁻¹ ≤ (α * H m)⁻¹ :=
            (inv_le_inv₀ (Real.exp_pos _) (mul_pos hα_pos hHm)).mpr h3
          calc c * Real.exp (H m * a i (qm m))
              ≤ c * (α * H m)⁻¹ := mul_le_mul_of_nonneg_left (h2.trans h4) hc_pos.le
            _ = c / α / H m := by ring
        have hdiv0 : Tendsto (fun m => c / α / H m) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hH_top
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv0
          (Eventually.of_forall fun m => mul_nonneg hc_pos.le (Real.exp_pos _).le) hbd_in
    have hsum_L : ∀ v : Vec d, hessAt L 0 v =
        hessAt g 0 v + ∑ i : Fin k, w i * hessAt (a i) 0 v := by
      intro v
      have h0 : (0 : Vec d) ∈ Metric.ball (0 : Vec d) (2 * r₂) :=
        Metric.mem_ball_self (by linarith)
      let γ : ℝ → Vec d := fun t => t • v
      have hγ : HasDerivAt γ v 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
      have hγ0 : γ 0 = 0 := by simp [γ]
      have hγ_ball : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ Metric.ball (0 : Vec d) (2 * r₂) := by
        have hc : ContinuousAt γ 0 := hγ.continuousAt
        rw [ContinuousAt, hγ0] at hc
        exact hc.eventually (Metric.isOpen_ball.mem_nhds h0)
      have hL_cd_2r : ContDiffOn ℝ 2 L (Metric.ball 0 (2 * r₂)) := by
        have hgen : ∀ fs : Finset (Fin k),
            ContDiffOn ℝ 2 (fun x => ∑ i ∈ fs, w i * a i x) (Metric.ball 0 (2 * r₂)) := by
          intro fs
          induction fs using Finset.induction_on with
          | empty => simpa using contDiffOn_const (c := (0 : ℝ))
          | @insert i fs hi ih =>
            have hsum : (fun x => ∑ j ∈ insert i fs, w j * a j x) =
                fun x => w i * a i x + ∑ j ∈ fs, w j * a j x := by
              funext x; exact Finset.sum_insert hi
            rw [hsum]
            exact (contDiffOn_const.mul (ha_cd_2r i)).add ih
        exact hg_cd_2r.add (hgen Finset.univ)
      have hf_diff (f : Vec d → ℝ) (hf : ContDiffOn ℝ 2 f (Metric.ball 0 (2 * r₂))) :
          DifferentiableAt ℝ (fderiv ℝ f) 0 := by
        have hf1 : ContDiffOn ℝ 1 (fderiv ℝ f) (Metric.ball 0 (2 * r₂)) :=
          (hf.fderivWithin Metric.isOpen_ball.uniqueDiffOn (by norm_num)).congr
            fun z hz => (fderivWithin_of_isOpen Metric.isOpen_ball hz).symm
        exact (hf1.differentiableOn (by decide) 0 h0).differentiableAt
          (Metric.isOpen_ball.mem_nhds h0)
      have hd_eval (f : Vec d → ℝ) (hfd : DifferentiableAt ℝ (fderiv ℝ f) 0) :
          HasDerivAt (fun t => fderiv ℝ f (γ t) v) (hessAt f 0 v) 0 := by
        have hfd0 : DifferentiableAt ℝ (fderiv ℝ f) (γ 0) := by rwa [hγ0]
        have hc : HasDerivAt (fun t => fderiv ℝ f (γ t)) (fderiv ℝ (fderiv ℝ f) 0 v) 0 := by
          have hcomp := hfd0.hasFDerivAt.comp_hasDerivAt 0 hγ
          rwa [hγ0] at hcomp
        simpa [hessAt, hγ0] using hc.clm_apply (hasDerivAt_const 0 v)
      have hlhs := hd_eval L (hf_diff L hL_cd_2r)
      have hrhs_ev : (fun t => fderiv ℝ L (γ t) v) =ᶠ[𝓝 (0 : ℝ)]
          (fun t => fderiv ℝ g (γ t) v + ∑ i : Fin k, w i * fderiv ℝ (a i) (γ t) v) := by
        filter_upwards [hγ_ball] with t ht
        have hgd := (hg_cd_2r.differentiableOn (by decide) (γ t) ht).differentiableAt
          (Metric.isOpen_ball.mem_nhds ht)
        have had : ∀ i, DifferentiableAt ℝ (fun x => w i * a i x) (γ t) := fun i =>
          (ha_diff_2r i (γ t) ht).const_mul (w i)
        have hsum_d : DifferentiableAt ℝ (fun x => ∑ i : Fin k, w i * a i x) (γ t) :=
          DifferentiableAt.fun_sum fun i _ => had i
        have hsum_f : ∀ (fs : Finset (Fin k)),
            fderiv ℝ (fun x => ∑ i ∈ fs, w i * a i x) (γ t) v =
              ∑ i ∈ fs, w i * fderiv ℝ (a i) (γ t) v := by
          intro fs
          induction fs using Finset.induction_on with
          | empty => simp
          | @insert i fs hi ih =>
            have hs : (fun x => ∑ j ∈ insert i fs, w j * a j x) =
                fun x => w i * a i x + ∑ j ∈ fs, w j * a j x := by
              funext x; exact Finset.sum_insert hi
            have hrest : DifferentiableAt ℝ (fun x => ∑ j ∈ fs, w j * a j x) (γ t) :=
              DifferentiableAt.fun_sum fun j _ => had j
            have hfa : fderiv ℝ (fun x => w i * a i x + ∑ j ∈ fs, w j * a j x) (γ t) =
                fderiv ℝ (fun x => w i * a i x) (γ t) +
                  fderiv ℝ (fun x => ∑ j ∈ fs, w j * a j x) (γ t) :=
              fderiv_add (had i) hrest
            rw [hs, hfa, add_apply,
              Finset.sum_insert hi, ih, fderiv_const_mul (ha_diff_2r i (γ t) ht)]
            rfl
        have hfa : fderiv ℝ (fun x => g x + ∑ i : Fin k, w i * a i x) (γ t) =
            fderiv ℝ g (γ t) + fderiv ℝ (fun x => ∑ i : Fin k, w i * a i x) (γ t) :=
          fderiv_add hgd hsum_d
        change fderiv ℝ (fun x => g x + ∑ i : Fin k, w i * a i x) (γ t) v = _
        rw [hfa, add_apply, hsum_f Finset.univ]
      have hsum_hd : HasDerivAt (fun t => ∑ i : Fin k, w i * fderiv ℝ (a i) (γ t) v)
          (∑ i : Fin k, w i * hessAt (a i) 0 v) 0 :=
        HasDerivAt.fun_sum fun i _ =>
          (hd_eval (a i) (hf_diff (a i) (ha_cd_2r i))).const_mul (w i)
      have hrhs := (hd_eval g (hf_diff g hg_cd_2r)).add hsum_hd
      exact hlhs.unique (hrhs.congr_of_eventuallyEq hrhs_ev)
    -- Apply hM508 along (H m, qm m)
    let A : ℕ → Vec d → ℝ := fun m u =>
      hessAt g (qm m) u + ∑ i : Fin k, (c * Real.exp (H m * a i (qm m))) * hessAt (a i) (qm m) u
    let J : ℕ → Vec d → Vec k := fun m u i =>
      Real.sqrt (c * Real.exp (H m * a i (qm m))) * fderiv ℝ (a i) (qm m) u
    let j_lim : Vec d → Vec k := fun u i => Real.sqrt (w i) * fderiv ℝ (a i) 0 u
    have hM508_res := hM508 d k A J (hessAt L 0) j_lim H hH_top
      (by
        intro u v huv
        have h2g : Tendsto (fun m => hessAt g (qm m) (u m)) atTop (𝓝 (hessAt g 0 v)) :=
          tendsto_hessAt_fn (hf_g_cont0.tendsto.comp hqm_lim) huv
        have h2a : ∀ i : Fin k,
            Tendsto (fun m => hessAt (a i) (qm m) (u m)) atTop (𝓝 (hessAt (a i) 0 v)) :=
          fun i => tendsto_hessAt_fn ((hf2_a_cont0 i).tendsto.comp hqm_lim) huv
        have h1a : ∀ i : Fin k,
            Tendsto (fun m => fderiv ℝ (a i) (qm m) (u m)) atTop (𝓝 (fderiv ℝ (a i) 0 v)) :=
          fun i => tendsto_clm_apply_seq ((hf_a_cont0 i).tendsto.comp hqm_lim) huv
        constructor
        · dsimp only [A]
          rw [hsum_L v]
          have hsum_A : Tendsto
              (fun m => ∑ i : Fin k, (c * Real.exp (H m * a i (qm m))) * hessAt (a i) (qm m) (u m))
              atTop (𝓝 (∑ i : Fin k, w i * hessAt (a i) 0 v)) := by
            have hgen : ∀ fs : Finset (Fin k), Tendsto
                (fun m => ∑ i ∈ fs, (c * Real.exp (H m * a i (qm m))) * hessAt (a i) (qm m) (u m))
                atTop (𝓝 (∑ i ∈ fs, w i * hessAt (a i) 0 v)) := by
              intro fs
              induction fs using Finset.induction_on with
              | empty => simp
              | @insert i fs hi ih =>
                simp only [Finset.sum_insert hi]
                exact ((hw_lim i).mul (h2a i)).add ih
            exact hgen Finset.univ
          exact h2g.add hsum_A
        · rw [tendsto_pi_nhds]
          intro i
          dsimp only [J, j_lim]
          have hsqrt : Tendsto (fun m => Real.sqrt (c * Real.exp (H m * a i (qm m))))
              atTop (𝓝 (Real.sqrt (w i))) :=
            (Real.continuous_sqrt.tendsto (w i)).comp (hw_lim i)
          exact hsqrt.mul (h1a i))
      (by
        intro u hu hju
        refine hL_hess u (fun hz => by rw [hz, norm_zero] at hu; norm_num at hu) fun i hi => ?_
        have hiu := congrFun hju i
        dsimp only [j_lim] at hiu
        have hwi_pos : 0 < w i := by
          dsimp only [w]
          split_ifs
          exact mul_pos hc_pos (Real.exp_pos _)
        have hsq_ne : Real.sqrt (w i) ≠ 0 := (Real.sqrt_pos.mpr hwi_pos).ne'
        exact (mul_eq_zero.mp hiu).resolve_left hsq_ne)
    have hH_pos : ∀ᶠ m in atTop, 0 < H m :=
      (tendsto_atTop.mp hH_top) 1 |>.mono fun _ h => by linarith
    obtain ⟨m, hpos_m, hqm_m, hHm_pos⟩ := (hM508_res.and (hqm_ball.and hH_pos)).exists
    have hpos_vm := hpos_m (vm m) (hvm_norm m)
    have hhess_eq := hessAt_highPenalty_eval g a c (H m) hHm_pos.ne' hg_cd_2r ha_cd_2r
      (Metric.ball_subset_ball (by linarith) hqm_m) (vm m)
    have hJ_le : ‖J m (vm m)‖ ^ 2 ≤
        ∑ i : Fin k, (c * Real.exp (H m * a i (qm m))) * (fderiv ℝ (a i) (qm m) (vm m)) ^ 2 := by
      have h1 := norm_vec_sq_le_sum_sq (J m (vm m))
      have h2 : ∑ i : Fin k, (J m (vm m) i) ^ 2 =
          ∑ i : Fin k, (c * Real.exp (H m * a i (qm m))) * (fderiv ℝ (a i) (qm m) (vm m)) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [J]
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hc_pos.le (Real.exp_pos _).le)]
      exact h1.trans_eq h2
    have hle_hess : A m (vm m) + H m * ‖J m (vm m)‖ ^ 2 ≤
        hessAt (highPenalty g a c (H m)) (qm m) (vm m) := by
      rw [hhess_eq]
      have := mul_le_mul_of_nonneg_left hJ_le hHm_pos.le
      dsimp only [A]
      linarith
    exact (not_lt_of_ge (hvm_hess_norm m)) (hpos_vm.trans_le hle_hess)
  -- Step 3: Conclude existence, uniqueness, and strict Hessian positivity for large H
  refine ⟨r, hr_pos, ?_⟩
  have hM511_1 := hM511_res 1 zero_lt_one
  have hH_big : ∀ᶠ H in atTop, C₁ / r + 1 ≤ H := eventually_ge_atTop (C₁ / r + 1)
  filter_upwards [hunif_hess, hM511_1, hH_big] with H hunif hm1 hHb
  have hH_pos : 0 < H := by
    have : 0 ≤ C₁ / r := div_nonneg hC₁_pos.le hr_pos.le
    linarith
  have hC1_lt : C₁ / H < r := by
    have : C₁ / r < H := by linarith
    exact (div_lt_iff₀ hH_pos).mpr (((div_lt_iff₀ hr_pos).mp this).trans_eq (mul_comm H r))
  obtain ⟨x, hx_min'⟩ := hex_min H hH_pos
  have hx_lt : ‖x‖ < r := (hm1 x hx_min').1.trans_lt hC1_lt
  have hF_eq : ∀ q ∈ Metric.closedBall (0 : Vec d) r,
      highPenalty g' a' c H q = highPenalty g a c H q := fun q hq => by
    have hqr₂ : q ∈ Metric.closedBall (0 : Vec d) r₂ :=
      Metric.closedBall_subset_closedBall hr_r₂ hq
    simp [highPenalty, g', a', hret_id q hqr₂]
  have hx_min : minimizesBall (highPenalty g a c H) r x := by
    refine ⟨hx_lt.le, fun z hz => ?_⟩
    have hx_cb : x ∈ Metric.closedBall (0 : Vec d) r := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx_lt.le
    have hz_cb : z ∈ Metric.closedBall (0 : Vec d) r := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hz
    rw [← hF_eq x hx_cb, ← hF_eq z hz_cb]
    exact hx_min'.2 z (hz.trans hr_r₁)
  refine ⟨x, hx_lt, hx_min, ?_, ?_⟩
  · intro z hz_min
    have hz_cb : z ∈ Metric.closedBall (0 : Vec d) r := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hz_min.1
    have hx_cb : x ∈ Metric.closedBall (0 : Vec d) r := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx_lt.le
    have hz_min' : minimizesBall (highPenalty g' a' c H) r₁ z := by
      refine ⟨hz_min.1.trans hr_r₁, fun w hw => ?_⟩
      have hle : highPenalty g' a' c H z ≤ highPenalty g' a' c H x := by
        rw [hF_eq z hz_cb, hF_eq x hx_cb]
        exact hz_min.2 x hx_lt.le
      exact hle.trans (hx_min'.2 w hw)
    have hz_lt : ‖z‖ < r := (hm1 z hz_min').1.trans_lt hC1_lt
    by_contra hne
    let v := z - x
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne
    have hF_cd : ContDiffOn ℝ 2 (highPenalty g a c H) (Metric.ball 0 (2 * r₂)) :=
      contDiffOn_highPenalty g a c H hg_cd_2r ha_cd_2r
    have hfF_cd : ContDiffOn ℝ 1 (fderiv ℝ (highPenalty g a c H)) (Metric.ball 0 (2 * r₂)) :=
      (hF_cd.fderivWithin Metric.isOpen_ball.uniqueDiffOn (by norm_num)).congr
        fun q hq => (fderivWithin_of_isOpen Metric.isOpen_ball hq).symm
    have hx_ball : x ∈ Metric.ball (0 : Vec d) (2 * r₂) := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith [hx_lt, hr_r₂]
    have hz_ball : z ∈ Metric.ball (0 : Vec d) (2 * r₂) := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith [hz_lt, hr_r₂]
    have hfx0 : fderiv ℝ (highPenalty g a c H) x = 0 :=
      fderiv_eq_zero_of_ball_min hx_lt hx_min
        ((hF_cd.differentiableOn (by decide) x hx_ball).differentiableAt
          (Metric.isOpen_ball.mem_nhds hx_ball))
    have hfz0 : fderiv ℝ (highPenalty g a c H) z = 0 :=
      fderiv_eq_zero_of_ball_min hz_lt hz_min
        ((hF_cd.differentiableOn (by decide) z hz_ball).differentiableAt
          (Metric.isOpen_ball.mem_nhds hz_ball))
    let φ : ℝ → ℝ := fun t => fderiv ℝ (highPenalty g a c H) ((1 - t) • x + t • z) v
    have hseg_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (1 - t) • x + t • z ∈ Metric.ball (0 : Vec d) (2 * r₂) := fun t ht =>
      (convex_ball (0 : Vec d) (2 * r₂)) hx_ball hz_ball (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have hderiv_t : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt φ (hessAt (highPenalty g a c H) ((1 - t) • x + t • z) v) t := fun t ht => by
      let γ : ℝ → Vec d := fun s => (1 - s) • x + s • z
      have hγ : HasDerivAt γ v t := by
        have h1 : HasDerivAt (fun s : ℝ => x + s • v) v t := by
          have hs : HasDerivAt (fun s : ℝ => s • v) ((1 : ℝ) • v) t :=
            (hasDerivAt_id' t).smul_const v
          rw [one_smul] at hs
          exact hs.const_add x
        convert h1 using 1
        · funext s
          dsimp only [γ, v]
          module
      have hdiff_t : DifferentiableAt ℝ (fderiv ℝ (highPenalty g a c H)) (γ t) :=
        (hfF_cd.differentiableOn (by decide) (γ t) (hseg_mem t ht)).differentiableAt
          (Metric.isOpen_ball.mem_nhds (hseg_mem t ht))
      have hc := hdiff_t.hasFDerivAt.comp_hasDerivAt t hγ
      simpa [φ, γ, hessAt] using hc.clm_apply (hasDerivAt_const t v)
    have hcont : ContinuousOn φ (Set.Icc 0 1) := fun t ht =>
      (hderiv_t t ht).continuousAt.continuousWithinAt
    have hφ0 : φ 0 = 0 := by simp [φ, hfx0]
    have hφ1 : φ 1 = 0 := by simp [φ, hfz0]
    obtain ⟨c₀, hc₀_mem, hc₀_zero⟩ := exists_hasDerivAt_eq_zero zero_lt_one hcont
      (hφ0.trans hφ1.symm) fun t ht => hderiv_t t ⟨ht.1.le, ht.2.le⟩
    have hc₀_pos := hunif x z hx_min' hz_min' c₀ ⟨hc₀_mem.1.le, hc₀_mem.2.le⟩ v hv_ne
    exact (ne_of_gt hc₀_pos) hc₀_zero
  · intro v hv
    have h0 := hunif x x hx_min' hx_min' 0 ⟨le_rfl, zero_le_one⟩ v hv
    simpa using h0

end Sphere.Proofs

