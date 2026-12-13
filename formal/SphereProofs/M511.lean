import SphereTasks.Part5
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Sphere.Proofs
open Sphere.Tasks Filter
open scoped BigOperators Topology

namespace M511Work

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

private lemma contDiffOn_sum_fin {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {k : ℕ} {s : Set E'} (f : Fin k → E' → ℝ)
    (hf : ∀ i, ContDiffOn ℝ 2 (f i) s) :
    ContDiffOn ℝ 2 (fun x => ∑ i : Fin k, f i x) s := by
  have hgen : ∀ fs : Finset (Fin k),
      ContDiffOn ℝ 2 (fun x => ∑ i ∈ fs, f i x) s := by
    intro fs
    classical
    induction fs using Finset.induction_on with
    | empty => simpa using contDiffOn_const (c := (0 : ℝ))
    | @insert a fs ha ih =>
      have hsum : (fun x => ∑ i ∈ insert a fs, f i x) =
          fun x => f a x + ∑ i ∈ fs, f i x := by
        funext x
        exact Finset.sum_insert ha
      rw [hsum]
      exact (hf a).add ih
  exact hgen Finset.univ

private lemma fderiv_sum_fin {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {k : ℕ} (f : Fin k → E' → ℝ) (z : E')
    (hf : ∀ i, DifferentiableAt ℝ (f i) z) :
    fderiv ℝ (fun x => ∑ i : Fin k, f i x) z = ∑ i : Fin k, fderiv ℝ (f i) z := by
  have hgen : ∀ fs : Finset (Fin k),
      fderiv ℝ (fun x => ∑ i ∈ fs, f i x) z = ∑ i ∈ fs, fderiv ℝ (f i) z := by
    intro fs
    classical
    induction fs using Finset.induction_on with
    | empty => simp
    | @insert a fs ha ih =>
      have hsum : (fun x => ∑ i ∈ insert a fs, f i x) =
          fun x => f a x + ∑ i ∈ fs, f i x := by
        funext x
        exact Finset.sum_insert ha
      have hd_rest : DifferentiableAt ℝ (fun x => ∑ i ∈ fs, f i x) z :=
        DifferentiableAt.fun_sum fun i _ => hf i
      have hfa : fderiv ℝ (fun x => f a x + ∑ i ∈ fs, f i x) z =
          fderiv ℝ (f a) z + fderiv ℝ (fun x => ∑ i ∈ fs, f i x) z :=
        fderiv_add (hf a) hd_rest
      rw [hsum, hfa, Finset.sum_insert ha, ih]
  exact hgen Finset.univ

private lemma hessAt_add_const_smul_fin {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {k : ℕ} (g : E' → ℝ) (c : Fin k → ℝ) (a : Fin k → E' → ℝ)
    {r : ℝ} (hg : ContDiffOn ℝ 2 g (Metric.ball 0 r))
    (ha : ∀ i, ContDiffOn ℝ 2 (a i) (Metric.ball 0 r))
    {z : E'} (hz : z ∈ Metric.ball (0 : E') r) (v : E') :
    hessAt (fun x => g x + ∑ i : Fin k, c i * a i x) z v =
      hessAt g z v + ∑ i : Fin k, c i * hessAt (a i) z v := by
  have hg_diff : ∀ q ∈ Metric.ball (0 : E') r, DifferentiableAt ℝ g q := fun q hq =>
    (hg.differentiableOn (by decide) q hq).differentiableAt (Metric.isOpen_ball.mem_nhds hq)
  have ha_diff : ∀ i, ∀ q ∈ Metric.ball (0 : E') r, DifferentiableAt ℝ (a i) q := fun i q hq =>
    ((ha i).differentiableOn (by decide) q hq).differentiableAt (Metric.isOpen_ball.mem_nhds hq)
  have hsum_cd : ContDiffOn ℝ 2 (fun x => g x + ∑ i : Fin k, c i * a i x) (Metric.ball 0 r) :=
    hg.add (contDiffOn_sum_fin _ fun i => contDiffOn_const.mul (ha i))
  have hf_cd (f : E' → ℝ) (hf : ContDiffOn ℝ 2 f (Metric.ball 0 r)) :
      DifferentiableAt ℝ (fderiv ℝ f) z := by
    have hf1 : ContDiffOn ℝ 1 (fderiv ℝ f) (Metric.ball 0 r) :=
      (hf.fderivWithin Metric.isOpen_ball.uniqueDiffOn (by norm_num)).congr
        fun q hq => (fderivWithin_of_isOpen Metric.isOpen_ball hq).symm
    exact (hf1.differentiableOn (by decide) z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  have hf_sum_diff := hf_cd _ hsum_cd
  have hf_g_diff := hf_cd _ hg
  have hf_a_diff : ∀ i, DifferentiableAt ℝ (fderiv ℝ (a i)) z := fun i => hf_cd _ (ha i)
  let γ : ℝ → E' := fun t => z + t • v
  have hγ : HasDerivAt γ v 0 := by
    have hs : HasDerivAt (fun t : ℝ => t • v) ((1 : ℝ) • v) 0 :=
      (hasDerivAt_id' (0 : ℝ)).smul_const v
    rw [one_smul] at hs
    exact hs.const_add z
  have hγ0 : γ 0 = z := by simp [γ]
  have hγ_ball : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ Metric.ball (0 : E') r := by
    have hc : ContinuousAt γ 0 := hγ.continuousAt
    rw [ContinuousAt, hγ0] at hc
    exact hc.eventually (Metric.isOpen_ball.mem_nhds hz)
  have hderiv_eval (f : E' → ℝ) (hfd : DifferentiableAt ℝ (fderiv ℝ f) z) :
      HasDerivAt (fun t => fderiv ℝ f (γ t) v) (hessAt f z v) 0 := by
    have hfd0 : DifferentiableAt ℝ (fderiv ℝ f) (γ 0) := by rwa [hγ0]
    have hc : HasDerivAt (fun t => fderiv ℝ f (γ t)) (fderiv ℝ (fderiv ℝ f) z v) 0 := by
      have hcomp := hfd0.hasFDerivAt.comp_hasDerivAt 0 hγ
      rwa [hγ0] at hcomp
    simpa [hessAt, hγ0] using hc.clm_apply (hasDerivAt_const 0 v)
  have hlhs := hderiv_eval _ hf_sum_diff
  have hrhs_ev : (fun t => fderiv ℝ (fun x => g x + ∑ i : Fin k, c i * a i x) (γ t) v) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => fderiv ℝ g (γ t) v + ∑ i : Fin k, c i * fderiv ℝ (a i) (γ t) v) := by
    filter_upwards [hγ_ball] with t ht
    have hgd := hg_diff (γ t) ht
    have had : ∀ i, DifferentiableAt ℝ (fun x => c i * a i x) (γ t) := fun i =>
      (ha_diff i (γ t) ht).const_mul (c i)
    have hsd : DifferentiableAt ℝ (fun x => ∑ i : Fin k, c i * a i x) (γ t) :=
      DifferentiableAt.fun_sum fun i _ => had i
    have hfa : fderiv ℝ (fun x => g x + ∑ i : Fin k, c i * a i x) (γ t) =
        fderiv ℝ g (γ t) + fderiv ℝ (fun x => ∑ i : Fin k, c i * a i x) (γ t) :=
      fderiv_add hgd hsd
    rw [hfa, fderiv_sum_fin _ (γ t) had]
    have hsum_eval : ∀ (fs : Finset (Fin k)) (L : Fin k → E' →L[ℝ] ℝ),
        (∑ i ∈ fs, L i) v = ∑ i ∈ fs, L i v := by
      intro fs L
      classical
      induction fs using Finset.induction_on with
      | empty => simp
      | @insert i fs hi ih => simp [Finset.sum_insert hi, ih]
    rw [add_apply, hsum_eval Finset.univ]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_const_mul (ha_diff i (γ t) ht)]
    rfl
  have hrhs_deriv : HasDerivAt
      (fun t => fderiv ℝ g (γ t) v + ∑ i : Fin k, c i * fderiv ℝ (a i) (γ t) v)
      (hessAt g z v + ∑ i : Fin k, c i * hessAt (a i) z v) 0 := by
    refine (hderiv_eval g hf_g_diff).add ?_
    exact HasDerivAt.fun_sum fun i _ => (hderiv_eval (a i) (hf_a_diff i)).const_mul (c i)
  exact hlhs.unique (hrhs_deriv.congr_of_eventuallyEq hrhs_ev)

private lemma exp_sub_linear_remainder_nonneg (hM510 : M510) (t : ℝ) :
    0 ≤ Real.exp t - 1 - t :=
  le_trans (div_nonneg (sq_nonneg t) (by positivity)) (hM510 t)

private lemma exp_decay_inv_bound {α t : ℝ} (hα : 0 < α) (ht : t ≤ -α) {H : ℝ} (hH : 0 < H) :
    Real.exp (H * t) ≤ (α * H)⁻¹ := by
  have h1 : H * t ≤ -(α * H) := by nlinarith
  have h2 : Real.exp (H * t) ≤ Real.exp (-(α * H)) := Real.exp_le_exp.mpr h1
  have h3 : α * H + 1 ≤ Real.exp (α * H) := by
    linarith [Real.add_one_le_exp (α * H)]
  have h4 : α * H ≤ Real.exp (α * H) := by linarith
  have hpos : 0 < α * H := mul_pos hα hH
  have h5 : (Real.exp (α * H))⁻¹ ≤ (α * H)⁻¹ :=
    (inv_le_inv₀ (Real.exp_pos _) hpos).mpr h4
  rw [Real.exp_neg] at h2
  exact h2.trans h5

private lemma quad_remainder_mono {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) :
    a ^ 2 / (2 * (1 + a)) ≤ t ^ 2 / (2 * (1 + t)) := by
  have ht : 0 ≤ t := ha.trans hat
  have h1a : 0 < 2 * (1 + a) := by linarith
  have h1t : 0 < 2 * (1 + t) := by linarith
  rw [div_le_div_iff₀ h1a h1t]
  have hdiff : t ^ 2 * (2 * (1 + a)) - a ^ 2 * (2 * (1 + t)) =
      2 * (t - a) * (a + t + a * t) := by ring
  nlinarith [mul_nonneg (sub_nonneg.mpr hat) (by nlinarith : 0 ≤ a + t + a * t)]

private lemma contDiffOn_balls_fin {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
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

private lemma inactive_bounds_fin {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {k : ℕ} (a : Fin k → E' → ℝ) {R : ℝ} (hR : 0 < R)
    (ha : ∀ i, ContDiffOn ℝ 2 (a i) (Metric.ball 0 R))
    (ha_le : ∀ i, a i 0 ≤ 0) (I : Finset (Fin k))
    (hI : ∀ i, i ∈ I ↔ a i 0 = 0) :
    ∃ r > (0 : ℝ), ∃ α > (0 : ℝ), ∀ i ∉ I, ∀ z ∈ Metric.ball (0 : E') r, a i z ≤ -α := by
  have hgen : ∀ s : Finset (Fin k), (∀ i ∈ s, i ∉ I) →
      ∃ r > (0 : ℝ), ∃ α > (0 : ℝ), ∀ i ∈ s, ∀ z ∈ Metric.ball (0 : E') r, a i z ≤ -α := by
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, 1, zero_lt_one, fun _ hi => by simp at hi⟩
    | @insert i s _ ih =>
      have hi_not : i ∉ I := hs i (Finset.mem_insert_self i s)
      have hs_not : ∀ j ∈ s, j ∉ I := fun j hj => hs j (Finset.mem_insert_of_mem hj)
      obtain ⟨r₁, hr₁, α₁, hα₁, hs₁⟩ := ih hs_not
      have hi_lt : a i 0 < 0 := lt_of_le_of_ne (ha_le i) (fun heq => hi_not ((hI i).mpr heq))
      let αᵢ := -(a i 0) / 2
      have hαᵢ : 0 < αᵢ := by dsimp only [αᵢ]; linarith
      have hc : ContinuousAt (a i) 0 :=
        (ha i).continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))
      have hev : ∀ᶠ z in 𝓝 (0 : E'), a i z < -αᵢ :=
        hc.eventually (gt_mem_nhds (by dsimp only [αᵢ]; linarith))
      obtain ⟨r₂, hr₂, hsub⟩ := Metric.mem_nhds_iff.mp hev
      refine ⟨min r₁ r₂, lt_min hr₁ hr₂, min α₁ αᵢ, lt_min hα₁ hαᵢ, fun j hj z hz => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · have hz2 : z ∈ Metric.ball (0 : E') r₂ := Metric.ball_subset_ball (min_le_right _ _) hz
        exact (hsub hz2).le.trans (neg_le_neg (min_le_right _ _))
      · have hz1 : z ∈ Metric.ball (0 : E') r₁ := Metric.ball_subset_ball (min_le_left _ _) hz
        exact (hs₁ j hj' z hz1).trans (neg_le_neg (min_le_left _ _))
  obtain ⟨r, hr, α, hα, hres⟩ := hgen Iᶜ (fun i hi => Finset.mem_compl.mp hi)
  exact ⟨r, hr, α, hα, fun i hi => hres i (Finset.mem_compl.mpr hi)⟩

private lemma sq_le_two_sq_add {x d e : ℝ} (h : |d - x| ≤ e) :
    x ^ 2 ≤ 2 * d ^ 2 + 2 * e ^ 2 := by
  have hx : |x| ≤ |d| + e := by
    have h1 : |x| - |d| ≤ |x - d| := abs_sub_abs_le_abs_sub x d
    rw [abs_sub_comm] at h1
    linarith
  have hx2 : x ^ 2 ≤ (|d| + e) ^ 2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hpos : 0 ≤ (|d| - e) ^ 2 := sq_nonneg _
  nlinarith [sq_abs d]

end M511Work
open M511Work

theorem verifiedM511 (hM508 : M508) (hM510 : M510) : M511 := by
  intro d k g a c y hp
  by_cases hd : d = 0
  · subst hd
    refine ⟨1, 1, zero_lt_one, zero_lt_one, fun ε hε => ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH x _
    have hx0 : x = 0 := Subsingleton.elim x 0
    have hy0 : y = 0 := Subsingleton.elim y 0
    refine ⟨?_, ?_⟩
    · rw [hx0, norm_zero]
      exact div_nonneg zero_le_one hH.le
    · intro i hi
      rw [hx0, hy0, hi, mul_zero, map_zero, sub_zero, abs_zero]
      exact hε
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
  let I : Finset (Fin k) := Finset.univ.filter (fun i => a i 0 = 0)
  have hI_iff : ∀ i, i ∈ I ↔ a i 0 = 0 := fun i => by simp [I]
  -- Step 1: Quadratic coercivity at 0 using hM508 and compactness of sphere
  have hK_coerc : ∃ K δ₀ : ℝ, 0 < K ∧ 0 < δ₀ ∧ ∀ v : Vec d,
      4 * δ₀ * ‖v‖ ^ 2 ≤ hessAt L 0 v + K * ∑ i ∈ I, (fderiv ℝ (a i) 0 v) ^ 2 := by
    let J₀ : Vec d → Vec k := fun v i => if a i 0 = 0 then fderiv ℝ (a i) 0 v else 0
    have hL_cd : ContDiffAt ℝ 2 L 0 := by
      have hgen : ∀ fs : Finset (Fin k), ContDiffAt ℝ 2 (fun x => ∑ i ∈ fs, w i * a i x) 0 := by
        intro fs
        induction fs using Finset.induction_on with
        | empty => simpa using contDiffAt_const (c := (0 : ℝ))
        | @insert i fs hi ih =>
          have hsum : (fun x => ∑ j ∈ insert i fs, w j * a j x) =
              fun x => w i * a i x + ∑ j ∈ fs, w j * a j x := by
            funext x; exact Finset.sum_insert hi
          rw [hsum]
          exact (contDiffAt_const.mul (ha_cd i)).add ih
      exact hg_cd.add (hgen Finset.univ)
    have hhess_cont : Continuous (fun v : Vec d => hessAt L 0 v) :=
      ((fderiv ℝ (fderiv ℝ L) 0).continuous.clm_apply continuous_id)
    have hJ₀_cont : Continuous J₀ := by
      refine continuous_pi fun i => ?_
      dsimp only [J₀]
      split_ifs
      · exact (fderiv ℝ (a i) 0).continuous
      · exact continuous_const
    have hM508_res := hM508 d k (fun _ v => hessAt L 0 v) (fun _ v => J₀ v)
      (hessAt L 0) J₀ (fun m => (m : ℝ)) tendsto_natCast_atTop_atTop
      (fun v w hv => ⟨(hhess_cont.tendsto w).comp hv, (hJ₀_cont.tendsto w).comp hv⟩)
      (fun v hv hj => hL_hess v (fun hz => by rw [hz, norm_zero] at hv; norm_num at hv)
        fun i hi => by
          have := congrFun hj i
          simpa [J₀, hi] using this)
    obtain ⟨M, hM⟩ := eventually_atTop.mp hM508_res
    let K : ℝ := (M : ℝ) + 1
    have hK_pos : 0 < K := add_pos_of_nonneg_of_pos (Nat.cast_nonneg M) zero_lt_one
    let Φ : Vec d → ℝ := fun v => hessAt L 0 v + K * ∑ i ∈ I, (fderiv ℝ (a i) 0 v) ^ 2
    have hΦ_cont : Continuous Φ := by
      have hsum_cont : Continuous (fun v : Vec d => ∑ i ∈ I, (fderiv ℝ (a i) 0 v) ^ 2) := by
        have hgen : ∀ fs : Finset (Fin k),
            Continuous (fun v : Vec d => ∑ i ∈ fs, (fderiv ℝ (a i) 0 v) ^ 2) := by
          intro fs
          induction fs using Finset.induction_on with
          | empty => simp [continuous_const]
          | @insert i fs hi ih =>
            have hs : (fun v : Vec d => ∑ j ∈ insert i fs, (fderiv ℝ (a j) 0 v) ^ 2) =
                fun v => (fderiv ℝ (a i) 0 v) ^ 2 + ∑ j ∈ fs, (fderiv ℝ (a j) 0 v) ^ 2 := by
              funext v; exact Finset.sum_insert hi
            rw [hs]
            exact ((fderiv ℝ (a i) 0).continuous.pow 2).add ih
        exact hgen I
      exact hhess_cont.add (continuous_const.mul hsum_cont)
    have hΦ_pos : ∀ v ∈ Metric.sphere (0 : Vec d) 1, 0 < Φ v := by
      intro v hv
      rw [Metric.mem_sphere, dist_zero_right] at hv
      have hpos := hM M le_rfl v hv
      have hJ_le : ‖J₀ v‖ ^ 2 ≤ ∑ i ∈ I, (fderiv ℝ (a i) 0 v) ^ 2 := by
        have h1 := norm_vec_sq_le_sum_sq (J₀ v)
        have h2 : ∑ i : Fin k, (J₀ v i) ^ 2 = ∑ i ∈ I, (fderiv ℝ (a i) 0 v) ^ 2 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [J₀]
          split_ifs <;> simp
        exact h1.trans_eq h2
      have hM_le : (M : ℝ) * ‖J₀ v‖ ^ 2 ≤ K * ∑ i ∈ I, (fderiv ℝ (a i) 0 v) ^ 2 :=
        mul_le_mul (by linarith) hJ_le (sq_nonneg _) (by positivity)
      exact hpos.trans_le (add_le_add le_rfl hM_le)
    have hS_ne : (Metric.sphere (0 : Vec d) 1).Nonempty := by
      let e₀ : Vec d := Pi.single 0 1
      refine ⟨e₀, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right]
      refine le_antisymm ?_ ?_
      · rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        by_cases hi : i = 0 <;> simp [e₀, hi]
      · calc (1 : ℝ) = ‖e₀ 0‖ := by simp [e₀]
          _ ≤ ‖e₀‖ := norm_le_pi_norm e₀ 0
    obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
      (isCompact_sphere (0 : Vec d) 1).exists_isMinOn hS_ne hΦ_cont.continuousOn
    let m₀ := Φ v₀
    have hm₀ : 0 < m₀ := hΦ_pos v₀ hv₀_mem
    let δ₀ := m₀ / 4
    have hδ₀_pos : 0 < δ₀ := div_pos hm₀ (by norm_num)
    refine ⟨K, δ₀, hK_pos, hδ₀_pos, fun v => ?_⟩
    by_cases hv : v = 0
    · subst hv
      simp [hessAt]
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let s := ‖v‖⁻¹
      have hs_pos : 0 < s := inv_pos.mpr hvn
      have hw'_mem : s • v ∈ Metric.sphere (0 : Vec d) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos,
          inv_mul_cancel₀ hvn.ne']
      have hmin : m₀ ≤ Φ (s • v) := hv₀_min hw'_mem
      have hscale_Φ : Φ (s • v) = s ^ 2 * Φ v := by
        have h1 : hessAt L 0 (s • v) = s ^ 2 * hessAt L 0 v := by
          unfold hessAt
          rw [map_smul, map_smul]
          change s * (s * fderiv ℝ (fderiv ℝ L) 0 v v) = _
          ring
        have h2 : ∑ i ∈ I, (fderiv ℝ (a i) 0 (s • v)) ^ 2 =
            s ^ 2 * ∑ i ∈ I, (fderiv ℝ (a i) 0 v) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, smul_eq_mul]
          ring
        dsimp only [Φ]
        rw [h1, h2]
        ring
      have hm₀_eq : m₀ = 4 * δ₀ := by dsimp only [δ₀]; ring
      rw [hscale_Φ, hm₀_eq] at hmin
      have hmul := mul_le_mul_of_nonneg_left hmin (sq_nonneg ‖v‖)
      have hcancel1 : ‖v‖ ^ 2 * (4 * δ₀) = 4 * δ₀ * ‖v‖ ^ 2 := by ring
      have hcancel2 : ‖v‖ ^ 2 * (s ^ 2 * Φ v) = Φ v := by
        dsimp only [s]
        field_simp [hvn.ne']
      rw [hcancel1, hcancel2] at hmul
      exact hmul
  obtain ⟨K, δ₀, hK_pos, hδ₀_pos, hcoerc⟩ := hK_coerc
  -- Step 2: Uniform ball and smoothness / derivative / inactive bounds
  obtain ⟨u_g, hu_g, hcd_g_raw⟩ := hg_cd.contDiffOn (m := 2) le_rfl (by decide)
  obtain ⟨r_g, hr_g, hsub_g⟩ := Metric.mem_nhds_iff.mp hu_g
  obtain ⟨r_a, hr_a, ha_cd_raw⟩ := contDiffOn_balls_fin a ha_cd
  let R_base := min r_g r_a
  have hR_base : 0 < R_base := lt_min hr_g hr_a
  have hg_cd_base : ContDiffOn ℝ 2 g (Metric.ball 0 R_base) :=
    hcd_g_raw.mono (hsub_g.trans' (Metric.ball_subset_ball (min_le_left _ _)))
  have ha_cd_base : ∀ i, ContDiffOn ℝ 2 (a i) (Metric.ball 0 R_base) := fun i =>
    (ha_cd_raw i).mono (Metric.ball_subset_ball (min_le_right _ _))
  have hL_cd_base : ContDiffOn ℝ 2 L (Metric.ball 0 R_base) :=
    hg_cd_base.add (contDiffOn_sum_fin _ fun i => contDiffOn_const.mul (ha_cd_base i))
  have hfL_cd : ContDiffOn ℝ 1 (fderiv ℝ L) (Metric.ball 0 R_base) :=
    (hL_cd_base.fderivWithin Metric.isOpen_ball.uniqueDiffOn (by norm_num)).congr
      fun q hq => (fderivWithin_of_isOpen Metric.isOpen_ball hq).symm
  have hf2L_cd : ContDiffOn ℝ 0 (fderiv ℝ (fderiv ℝ L)) (Metric.ball 0 R_base) :=
    (hfL_cd.fderivWithin Metric.isOpen_ball.uniqueDiffOn (by norm_num)).congr
      fun q hq => (fderivWithin_of_isOpen Metric.isOpen_ball hq).symm
  have hf2L_cont0 : ContinuousAt (fderiv ℝ (fderiv ℝ L)) 0 :=
    hf2L_cd.continuousOn.continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR_base))
  have hf2L_ev : ∀ᶠ z in 𝓝 (0 : Vec d),
      ‖fderiv ℝ (fderiv ℝ L) z - fderiv ℝ (fderiv ℝ L) 0‖ < δ₀ :=
    clm2_ball_bound (fderiv ℝ (fderiv ℝ L)) hf2L_cont0 δ₀ hδ₀_pos
  obtain ⟨r_L, hr_L, hsub_L⟩ := Metric.mem_nhds_iff.mp hf2L_ev
  obtain ⟨r_b, hr_b, M₁, M₂, hM₁, hM₂, hderiv_bd⟩ :=
    deriv_bounds_fin a hR_base ha_cd_base
  obtain ⟨r_in, hr_in, α, hα_pos, hinactive⟩ :=
    inactive_bounds_fin a hR_base ha_cd_base ha_le I hI_iff
  let R₀ := (min (min R_base r_L) (min r_b r_in)) / 2
  have hR₀_pos : 0 < R₀ := by
    have hm : 0 < min (min R_base r_L) (min r_b r_in) :=
      lt_min (lt_min hR_base hr_L) (lt_min hr_b hr_in)
    dsimp only [R₀]
    linarith
  have h2R₀_base : 2 * R₀ ≤ R_base := by
    have : 2 * R₀ = min (min R_base r_L) (min r_b r_in) := by dsimp only [R₀]; ring
    linarith [min_le_left R_base r_L, min_le_left (min R_base r_L) (min r_b r_in)]
  have h2R₀_L : 2 * R₀ ≤ r_L := by
    have : 2 * R₀ = min (min R_base r_L) (min r_b r_in) := by dsimp only [R₀]; ring
    linarith [min_le_right R_base r_L, min_le_left (min R_base r_L) (min r_b r_in)]
  have h2R₀_b : 2 * R₀ ≤ r_b := by
    have : 2 * R₀ = min (min R_base r_L) (min r_b r_in) := by dsimp only [R₀]; ring
    linarith [min_le_left r_b r_in, min_le_right (min R_base r_L) (min r_b r_in)]
  have h2R₀_in : 2 * R₀ ≤ r_in := by
    have : 2 * R₀ = min (min R_base r_L) (min r_b r_in) := by dsimp only [R₀]; ring
    linarith [min_le_right r_b r_in, min_le_right (min R_base r_L) (min r_b r_in)]
  -- Step 3: Explicit w_min, r, C
  let w_min : ℝ := if hI : I.Nonempty then (I.image w).min' (hI.image w) / 2 else 1
  have hw_min_pos : 0 < w_min := by
    dsimp only [w_min]
    split_ifs with hI
    · have hm := (I.image w).min'_mem (hI.image w)
      rcases Finset.mem_image.mp hm with ⟨i, hi, heq⟩
      rw [← heq]
      have hai : a i 0 = 0 := (hI_iff i).mp hi
      have hwi : 0 < w i := by
        dsimp only [w]
        split_ifs
        exact mul_pos hc_pos (Real.exp_pos _)
      linarith
    · exact zero_lt_one
  have hw_ge_min : ∀ i ∈ I, 2 * w_min ≤ w i := by
    intro i hi
    have hI : I.Nonempty := ⟨i, hi⟩
    dsimp only [w_min]
    split_ifs
    have hle := Finset.min'_le (I.image w) (w i) (Finset.mem_image_of_mem w hi)
    linarith
  let r := min R₀ (min 1 (min (w_min / (16 * (M₁ + 1) * (K + 1)))
    (δ₀ / (2 * ((k : ℝ) + 1) * (K + 1) * (M₂ + 1) ^ 2))))
  have hr_pos : 0 < r := by
    have hden1 : 0 < 16 * (M₁ + 1) * (K + 1) :=
      mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
    have hden2 : 0 < 2 * ((k : ℝ) + 1) * (K + 1) * (M₂ + 1) ^ 2 := by
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hm : 0 < (M₂ + 1) ^ 2 := sq_pos_of_pos (by linarith)
      exact mul_pos (mul_pos (mul_pos (by norm_num) hk) (by linarith)) hm
    exact lt_min hR₀_pos (lt_min zero_lt_one (lt_min (div_pos hw_min_pos hden1)
      (div_pos hδ₀_pos hden2)))
  have hr_R₀ : r ≤ R₀ := min_le_left _ _
  have hr_1 : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hr_w : r ≤ w_min / (16 * (M₁ + 1) * (K + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_d : r ≤ δ₀ / (2 * ((k : ℝ) + 1) * (K + 1) * (M₂ + 1) ^ 2) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hclosed_ball : Metric.closedBall (0 : Vec d) r ⊆ Metric.ball (0 : Vec d) (2 * R₀) :=
    Metric.closedBall_subset_ball (lt_of_le_of_lt hr_R₀ (by linarith))
  have hg_cd_2R : ContDiffOn ℝ 2 g (Metric.ball 0 (2 * R₀)) :=
    hg_cd_base.mono (Metric.ball_subset_ball h2R₀_base)
  have ha_cd_2R : ∀ i, ContDiffOn ℝ 2 (a i) (Metric.ball 0 (2 * R₀)) := fun i =>
    (ha_cd_base i).mono (Metric.ball_subset_ball h2R₀_base)
  have hL_cd_2R : ContDiffOn ℝ 2 L (Metric.ball 0 (2 * R₀)) :=
    hL_cd_base.mono (Metric.ball_subset_ball h2R₀_base)
  have ha_diff_2R : ∀ i, ∀ z ∈ Metric.ball (0 : Vec d) (2 * R₀), DifferentiableAt ℝ (a i) z :=
    fun i z hz =>
      ((ha_cd_2R i).differentiableOn (by decide) z hz).differentiableAt
        (Metric.isOpen_ball.mem_nhds hz)
  have hf_a_diff_2R : ∀ i, ∀ z ∈ Metric.ball (0 : Vec d) (2 * R₀),
      DifferentiableAt ℝ (fderiv ℝ (a i)) z := fun i z hz => by
    have hf1 : ContDiffOn ℝ 1 (fderiv ℝ (a i)) (Metric.ball 0 (2 * R₀)) :=
      ((ha_cd_2R i).fderivWithin Metric.isOpen_ball.uniqueDiffOn (by norm_num)).congr
        fun q hq => (fderivWithin_of_isOpen Metric.isOpen_ball hq).symm
    exact (hf1.differentiableOn (by decide) z hz).differentiableAt
      (Metric.isOpen_ball.mem_nhds hz)
  have hf_L_diff_2R : ∀ z ∈ Metric.ball (0 : Vec d) (2 * R₀),
      DifferentiableAt ℝ (fderiv ℝ L) z := fun z hz => by
    have hf1 : ContDiffOn ℝ 1 (fderiv ℝ L) (Metric.ball 0 (2 * R₀)) :=
      (hL_cd_2R.fderivWithin Metric.isOpen_ball.uniqueDiffOn (by norm_num)).congr
        fun q hq => (fderivWithin_of_isOpen Metric.isOpen_ball hq).symm
    exact (hf1.differentiableOn (by decide) z hz).differentiableAt
      (Metric.isOpen_ball.mem_nhds hz)
  have ha_lip : ∀ i : Fin k, ∀ x ∈ Metric.closedBall (0 : Vec d) r,
      ∀ z ∈ Metric.closedBall (0 : Vec d) r, |a i x - a i z| ≤ M₁ * ‖x - z‖ := by
    intro i x hx z hz
    have hzx := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun q hq => ha_diff_2R i q (hclosed_ball hq))
      (fun q hq => (hderiv_bd i q (Metric.ball_subset_ball h2R₀_b (hclosed_ball hq))).1)
      (convex_closedBall (0 : Vec d) r) hz hx
    simpa [Real.norm_eq_abs] using hzx
  have hfa_lip : ∀ i : Fin k, ∀ z ∈ Metric.closedBall (0 : Vec d) r,
      ‖fderiv ℝ (a i) z - fderiv ℝ (a i) 0‖ ≤ M₂ * ‖z‖ := by
    intro i z hz
    have h0 : (0 : Vec d) ∈ Metric.closedBall (0 : Vec d) r :=
      Metric.mem_closedBall_self hr_pos.le
    have hres := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun q hq => hf_a_diff_2R i q (hclosed_ball hq))
      (fun q hq => (hderiv_bd i q (Metric.ball_subset_ball h2R₀_b (hclosed_ball hq))).2)
      (convex_closedBall (0 : Vec d) r) h0 hz
    simpa only [sub_zero] using hres
  have hL_fderiv_bd : ∀ z ∈ Metric.closedBall (0 : Vec d) r,
      ‖fderiv ℝ L z‖ ≤ (‖fderiv ℝ (fderiv ℝ L) 0‖ + δ₀) * ‖z‖ := by
    intro z hz
    have h0 : (0 : Vec d) ∈ Metric.closedBall (0 : Vec d) r :=
      Metric.mem_closedBall_self hr_pos.le
    have hres := Convex.norm_image_sub_le_of_norm_fderiv_le
      (C := ‖fderiv ℝ (fderiv ℝ L) 0‖ + δ₀)
      (fun q hq => hf_L_diff_2R q (hclosed_ball hq))
      (fun q hq => by
        have hqL : q ∈ Metric.ball (0 : Vec d) r_L :=
          Metric.ball_subset_ball h2R₀_L (hclosed_ball hq)
        have hlt : ‖fderiv ℝ (fderiv ℝ L) q - fderiv ℝ (fderiv ℝ L) 0‖ ≤ δ₀ := (hsub_L hqL).le
        exact (clm2_norm_le_sub_add _ _).trans (add_le_add hlt le_rfl) |>.trans_eq
          (add_comm _ _))
      (convex_closedBall (0 : Vec d) r) h0 hz
    simpa [hL_grad] using hres
  -- Explicit C_a, C_w, C₁, C_out
  let C_a := M₂ * ‖y‖ ^ 2
  have hC_a_nonneg : 0 ≤ C_a := mul_nonneg hM₂ (sq_nonneg _)
  let C_w_active : Fin k → ℝ := fun i => c * Real.exp (|fderiv ℝ (a i) 0 y| + 1) * C_a
  let C_w : ℝ := (∑ i : Fin k, C_w_active i) + c / α
  have hC_w_nonneg : 0 ≤ C_w := by
    have hsum : 0 ≤ ∑ i : Fin k, C_w_active i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg hc_pos.le (Real.exp_pos _).le) hC_a_nonneg
    exact add_nonneg hsum (div_nonneg hc_pos.le hα_pos.le)
  let C₁ := (‖fderiv ℝ (fderiv ℝ L) 0‖ + δ₀) * ‖y‖ + C_w * M₁ * (k : ℝ)
  have hC₁_nonneg : 0 ≤ C₁ := by
    have h1 : 0 ≤ (‖fderiv ℝ (fderiv ℝ L) 0‖ + δ₀) * ‖y‖ :=
      mul_nonneg (add_nonneg (norm_nonneg (fderiv ℝ (fderiv ℝ L) 0)) hδ₀_pos.le) (norm_nonneg y)
    have h2 : 0 ≤ C_w * M₁ * (k : ℝ) :=
      mul_nonneg (mul_nonneg hC_w_nonneg hM₁) (Nat.cast_nonneg k)
    exact add_nonneg h1 h2
  let C_out := ‖y‖ + 2 * C₁ / δ₀ + 1
  have hC_out_pos : 0 < C_out := by
    have : 0 ≤ ‖y‖ + 2 * C₁ / δ₀ :=
      add_nonneg (norm_nonneg _) (div_nonneg (mul_nonneg (by norm_num) hC₁_nonneg) hδ₀_pos.le)
    linarith
  refine ⟨r, C_out, hr_pos, hC_out_pos, fun ε hε => ?_⟩
  let ε' := min (ε / 2) 1
  have hε'_pos : 0 < ε' := lt_min (half_pos hε) zero_lt_one
  let C₂ := 2 * C₁ / δ₀
  let C₃ := 2 * C₁ * C₂ / w_min
  -- Thresholds for H
  have hH_ev : ∀ᶠ H in atTop,
      1 ≤ H ∧ ‖y‖ ≤ r * H ∧ C_a ≤ H ∧ C_w ≤ w_min * H ∧
        C_w * (M₂ + 1) * ((k : ℝ) + 1) ≤ δ₀ * H ∧
        8 * K ≤ w_min * H ∧
        C_a < ε' * H ∧
        C₃ * 2 * (1 + ε') < ε' ^ 2 * H := by
    have h1 : ∀ᶠ H in atTop, (1 : ℝ) ≤ H := eventually_ge_atTop (1 : ℝ)
    have h2 : ∀ᶠ H in atTop, ‖y‖ / r ≤ H := eventually_ge_atTop (‖y‖ / r)
    have h3 : ∀ᶠ H in atTop, C_a ≤ H := eventually_ge_atTop C_a
    have h4 : ∀ᶠ H in atTop, C_w / w_min ≤ H := eventually_ge_atTop (C_w / w_min)
    have h5 : ∀ᶠ H in atTop, C_w * (M₂ + 1) * ((k : ℝ) + 1) / δ₀ ≤ H :=
      eventually_ge_atTop (C_w * (M₂ + 1) * ((k : ℝ) + 1) / δ₀)
    have h6 : ∀ᶠ H in atTop, 8 * K / w_min ≤ H := eventually_ge_atTop (8 * K / w_min)
    have h7 : ∀ᶠ H in atTop, C_a / ε' + 1 ≤ H := eventually_ge_atTop (C_a / ε' + 1)
    have h8 : ∀ᶠ H in atTop, C₃ * 2 * (1 + ε') / ε' ^ 2 + 1 ≤ H :=
      eventually_ge_atTop (C₃ * 2 * (1 + ε') / ε' ^ 2 + 1)
    filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8] with H h1' h2' h3' h4' h5' h6' h7' h8'
    refine ⟨h1', ?_, h3', ?_, ?_, ?_, ?_, ?_⟩
    · exact ((div_le_iff₀ hr_pos).mp h2').trans_eq (mul_comm H r)
    · exact ((div_le_iff₀ hw_min_pos).mp h4').trans_eq (mul_comm H w_min)
    · exact ((div_le_iff₀ hδ₀_pos).mp h5').trans_eq (mul_comm H δ₀)
    · exact ((div_le_iff₀ hw_min_pos).mp h6').trans_eq (mul_comm H w_min)
    · have : C_a / ε' < H := by linarith
      exact ((div_lt_iff₀ hε'_pos).mp this).trans_eq (mul_comm H ε')
    · have : C₃ * 2 * (1 + ε') / ε' ^ 2 < H := by linarith
      exact ((div_lt_iff₀ (sq_pos_of_pos hε'_pos)).mp this).trans_eq (mul_comm H (ε' ^ 2))
  filter_upwards [hH_ev] with H hH x hmin
  rcases hH with ⟨hH1, hHy, hHC_a, hHw, hHδ, hHK, hHεa, hHε3⟩
  have hH_pos : 0 < H := lt_of_lt_of_le zero_lt_one hH1
  let z_star : Vec d := H⁻¹ • y
  have hz_star_norm : ‖z_star‖ = ‖y‖ / H := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hH_pos), inv_mul_eq_div]
  have hz_star_mem : z_star ∈ Metric.closedBall (0 : Vec d) r := by
    rw [Metric.mem_closedBall, dist_zero_right, hz_star_norm]
    exact (div_le_iff₀ hH_pos).mpr hHy
  have hx_mem : x ∈ Metric.closedBall (0 : Vec d) r := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hmin.1
  -- Active approximation for z_star
  have hz_active_approx : ∀ i ∈ I, |H * a i z_star - fderiv ℝ (a i) 0 y| ≤ C_a / H := by
    intro i hi
    have hai0 : a i 0 = 0 := (hI_iff i).mp hi
    have hball_z : Metric.closedBall (0 : Vec d) ‖z_star‖ ⊆ Metric.closedBall (0 : Vec d) r :=
      Metric.closedBall_subset_closedBall (by
        rw [Metric.mem_closedBall, dist_zero_right] at hz_star_mem; exact hz_star_mem)
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le'
      (f := a i) (φ := fderiv ℝ (a i) 0) (C := M₂ * ‖z_star‖)
      (fun q hq => ha_diff_2R i q (hclosed_ball (hball_z hq)))
      (fun q hq => (hfa_lip i q (hball_z hq)).trans
        (mul_le_mul_of_nonneg_left (by simpa [Metric.mem_closedBall, dist_zero_right] using hq) hM₂))
      (convex_closedBall (0 : Vec d) ‖z_star‖)
      (Metric.mem_closedBall_self (norm_nonneg _))
      (by rw [Metric.mem_closedBall, dist_zero_right])
    rw [hai0, sub_zero, sub_zero, Real.norm_eq_abs] at hmvt
    have hlin : H * (a i z_star - fderiv ℝ (a i) 0 z_star) =
        H * a i z_star - fderiv ℝ (a i) 0 y := by
      have hfd : fderiv ℝ (a i) 0 z_star = H⁻¹ * fderiv ℝ (a i) 0 y := by
        dsimp only [z_star]
        rw [map_smul, smul_eq_mul]
      rw [hfd]
      field_simp [hH_pos.ne']
    rw [← hlin, abs_mul, abs_of_pos hH_pos]
    calc H * |a i z_star - fderiv ℝ (a i) 0 z_star|
        ≤ H * (M₂ * ‖z_star‖ * ‖z_star‖) := mul_le_mul_of_nonneg_left hmvt hH_pos.le
      _ = M₂ * ‖y‖ ^ 2 / H := by
          rw [hz_star_norm]
          field_simp [hH_pos.ne']
  let w_H : Fin k → ℝ := fun i => c * Real.exp (H * a i z_star)
  have hwH_nonneg : ∀ i, 0 ≤ w_H i := fun i => mul_nonneg hc_pos.le (Real.exp_pos _).le
  have hw_diff_bd : ∀ i : Fin k, |w_H i - w i| ≤ C_w / H := by
    intro i
    by_cases hi : i ∈ I
    · have hai0 : a i 0 = 0 := (hI_iff i).mp hi
      have hwi : w i = c * Real.exp (fderiv ℝ (a i) 0 y) := by
        dsimp only [w]
        split_ifs
        rfl
      have happrox := hz_active_approx i hi
      have hle1 : |H * a i z_star - fderiv ℝ (a i) 0 y| ≤ 1 :=
        happrox.trans ((div_le_one hH_pos).mpr hHC_a)
      let B := |fderiv ℝ (a i) 0 y| + 1
      have hB1 : H * a i z_star ≤ B := by
        linarith [(abs_le.mp hle1).2, le_abs_self (fderiv ℝ (a i) 0 y)]
      have hB2 : fderiv ℝ (a i) 0 y ≤ B := by
        linarith [le_abs_self (fderiv ℝ (a i) 0 y)]
      have hexp_mvt : |Real.exp (H * a i z_star) - Real.exp (fderiv ℝ (a i) 0 y)| ≤
          Real.exp B * |H * a i z_star - fderiv ℝ (a i) 0 y| := by
        have hslope_le : ∀ {u v : ℝ}, u ≤ v → v ≤ B →
            Real.exp v - Real.exp u ≤ Real.exp B * (v - u) := by
          intro u v huv hvB
          rcases eq_or_lt_of_le huv with rfl | hlt
          · simp
          · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hlt
              Real.continuous_exp.continuousOn fun t _ => Real.hasDerivAt_exp t
            have hξ_le : Real.exp ξ ≤ Real.exp B := Real.exp_le_exp.mpr (hξ.2.le.trans hvB)
            have hdiv : (Real.exp v - Real.exp u) / (v - u) ≤ Real.exp B := by
              rw [← hslope]
              exact hξ_le
            exact (div_le_iff₀ (sub_pos.mpr hlt)).mp hdiv
        rcases le_total (H * a i z_star) (fderiv ℝ (a i) 0 y) with hle | hge
        · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hle)), neg_sub,
            abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
          exact hslope_le hle hB2
        · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hge)),
            abs_of_nonneg (sub_nonneg.mpr hge)]
          exact hslope_le hge hB1
      have hci : |w_H i - w i| ≤ C_w_active i / H := by
        rw [hwi]
        dsimp only [w_H, C_w_active]
        rw [← mul_sub, abs_mul, abs_of_pos hc_pos]
        calc c * |Real.exp (H * a i z_star) - Real.exp (fderiv ℝ (a i) 0 y)|
            ≤ c * (Real.exp B * |H * a i z_star - fderiv ℝ (a i) 0 y|) :=
              mul_le_mul_of_nonneg_left hexp_mvt hc_pos.le
          _ ≤ c * (Real.exp B * (C_a / H)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left happrox (Real.exp_pos _).le) hc_pos.le
          _ = c * Real.exp (|fderiv ℝ (a i) 0 y| + 1) * C_a / H := by ring
      have hsingle : C_w_active i ≤ ∑ j : Fin k, C_w_active j :=
        Finset.single_le_sum (f := C_w_active)
          (fun j _ => mul_nonneg (mul_nonneg hc_pos.le (Real.exp_pos _).le) hC_a_nonneg)
          (Finset.mem_univ i)
      exact hci.trans (div_le_div_of_nonneg_right
        (hsingle.trans (le_add_of_nonneg_right (div_nonneg hc_pos.le hα_pos.le))) hH_pos.le)
    · have hai0 : a i 0 ≠ 0 := fun heq => hi ((hI_iff i).mpr heq)
      have hwi : w i = 0 := by
        dsimp only [w]
        split_ifs
        · contradiction
        · rfl
      have hz_in : z_star ∈ Metric.ball (0 : Vec d) r_in :=
        Metric.ball_subset_ball h2R₀_in (hclosed_ball hz_star_mem)
      have hain : a i z_star ≤ -α := hinactive i hi z_star hz_in
      have hexp := exp_decay_inv_bound hα_pos hain hH_pos
      rw [hwi, sub_zero]
      dsimp only [w_H]
      rw [abs_of_nonneg (mul_nonneg hc_pos.le (Real.exp_pos _).le)]
      have hbd : c * Real.exp (H * a i z_star) ≤ c / α / H := by
        calc c * Real.exp (H * a i z_star)
            ≤ c * (α * H)⁻¹ := mul_le_mul_of_nonneg_left hexp hc_pos.le
          _ = c / α / H := by ring
      have hsum_nn : 0 ≤ ∑ j : Fin k, C_w_active j :=
        Finset.sum_nonneg fun j _ =>
          mul_nonneg (mul_nonneg hc_pos.le (Real.exp_pos _).le) hC_a_nonneg
      exact hbd.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_left hsum_nn) hH_pos.le)
  have hwH_ge_min : ∀ i ∈ I, w_min ≤ w_H i := fun i hi => by
    have h2w := hw_ge_min i hi
    have hdw := hw_diff_bd i
    have hcw : C_w / H ≤ w_min := (div_le_iff₀ hH_pos).mpr hHw
    linarith [(abs_le.mp hdw).1]
  -- Define L_H and bound its gradient at z_star and Hessian on closedBall 0 r
  let L_H : Vec d → ℝ := fun z => g z + ∑ i : Fin k, w_H i * a i z
  have hL_H_eq : L_H = fun z => L z + ∑ i : Fin k, (w_H i - w i) * a i z := by
    funext z
    dsimp only [L_H, L]
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hLH_cd_2R : ContDiffOn ℝ 2 L_H (Metric.ball 0 (2 * R₀)) :=
    hg_cd_2R.add (contDiffOn_sum_fin _ fun i => contDiffOn_const.mul (ha_cd_2R i))
  have hLH_diff_2R : ∀ z ∈ Metric.ball (0 : Vec d) (2 * R₀), DifferentiableAt ℝ L_H z :=
    fun z hz =>
      (hLH_cd_2R.differentiableOn (by decide) z hz).differentiableAt
        (Metric.isOpen_ball.mem_nhds hz)
  have hf_LH_diff_2R : ∀ z ∈ Metric.ball (0 : Vec d) (2 * R₀),
      DifferentiableAt ℝ (fderiv ℝ L_H) z := fun z hz => by
    have hf1 : ContDiffOn ℝ 1 (fderiv ℝ L_H) (Metric.ball 0 (2 * R₀)) :=
      (hLH_cd_2R.fderivWithin Metric.isOpen_ball.uniqueDiffOn (by norm_num)).congr
        fun q hq => (fderivWithin_of_isOpen Metric.isOpen_ball hq).symm
    exact (hf1.differentiableOn (by decide) z hz).differentiableAt
      (Metric.isOpen_ball.mem_nhds hz)
  have hLH_grad_bd : ‖fderiv ℝ L_H z_star‖ ≤ C₁ / H := by
    have hL_diff_z : DifferentiableAt ℝ L z_star :=
      (hL_cd_2R.differentiableOn (by decide) z_star (hclosed_ball hz_star_mem)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (hclosed_ball hz_star_mem))
    have had : ∀ i, DifferentiableAt ℝ (fun z => (w_H i - w i) * a i z) z_star := fun i =>
      (ha_diff_2R i z_star (hclosed_ball hz_star_mem)).const_mul _
    have hsd : DifferentiableAt ℝ (fun z => ∑ i : Fin k, (w_H i - w i) * a i z) z_star :=
      DifferentiableAt.fun_sum fun i _ => had i
    have hfa : fderiv ℝ (fun z => L z + ∑ i : Fin k, (w_H i - w i) * a i z) z_star =
        fderiv ℝ L z_star + fderiv ℝ (fun z => ∑ i : Fin k, (w_H i - w i) * a i z) z_star :=
      fderiv_add hL_diff_z hsd
    rw [hL_H_eq, hfa, fderiv_sum_fin _ z_star had]
    have h1 : ‖fderiv ℝ L z_star‖ ≤ (‖fderiv ℝ (fderiv ℝ L) 0‖ + δ₀) * ‖y‖ / H := by
      calc ‖fderiv ℝ L z_star‖
          ≤ (‖fderiv ℝ (fderiv ℝ L) 0‖ + δ₀) * ‖z_star‖ := hL_fderiv_bd z_star hz_star_mem
        _ = (‖fderiv ℝ (fderiv ℝ L) 0‖ + δ₀) * ‖y‖ / H := by
            rw [hz_star_norm]; ring
    have h2 : ‖∑ i : Fin k, fderiv ℝ (fun z => (w_H i - w i) * a i z) z_star‖ ≤
        C_w * M₁ * (k : ℝ) / H := by
      calc ‖∑ i : Fin k, fderiv ℝ (fun z => (w_H i - w i) * a i z) z_star‖
          ≤ ∑ i : Fin k, ‖fderiv ℝ (fun z => (w_H i - w i) * a i z) z_star‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin k, (C_w / H) * M₁ := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [fderiv_const_mul (ha_diff_2R i z_star (hclosed_ball hz_star_mem)),
              norm_smul, Real.norm_eq_abs]
            exact mul_le_mul (hw_diff_bd i)
              (hderiv_bd i z_star (Metric.ball_subset_ball h2R₀_b (hclosed_ball hz_star_mem))).1
              (norm_nonneg _) (div_nonneg hC_w_nonneg hH_pos.le)
        _ = C_w * M₁ * (k : ℝ) / H := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            ring
    calc ‖fderiv ℝ L z_star + ∑ i : Fin k, fderiv ℝ (fun z => (w_H i - w i) * a i z) z_star‖
        ≤ ‖fderiv ℝ L z_star‖ +
            ‖∑ i : Fin k, fderiv ℝ (fun z => (w_H i - w i) * a i z) z_star‖ := norm_add_le _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ L) 0‖ + δ₀) * ‖y‖ / H + C_w * M₁ * (k : ℝ) / H := add_le_add h1 h2
      _ = C₁ / H := by dsimp only [C₁]; ring
  have hLH_hess_lb : ∀ z ∈ Metric.closedBall (0 : Vec d) r, ∀ u : Vec d,
      2 * δ₀ * ‖u‖ ^ 2 - K * ∑ i ∈ I, (fderiv ℝ (a i) 0 u) ^ 2 ≤ hessAt L_H z u := by
    intro z hz u
    have hz2R : z ∈ Metric.ball (0 : Vec d) (2 * R₀) := hclosed_ball hz
    rw [hL_H_eq, hessAt_add_const_smul_fin L (fun i => w_H i - w i) a hL_cd_2R ha_cd_2R hz2R u]
    have hdiff_L : |hessAt L z u - hessAt L 0 u| ≤ δ₀ * ‖u‖ ^ 2 := by
      have hzL : z ∈ Metric.ball (0 : Vec d) r_L := Metric.ball_subset_ball h2R₀_L hz2R
      have hlt : ‖fderiv ℝ (fderiv ℝ L) z - fderiv ℝ (fderiv ℝ L) 0‖ ≤ δ₀ := (hsub_L hzL).le
      have heq : hessAt L z u - hessAt L 0 u =
          ((fderiv ℝ (fderiv ℝ L) z - fderiv ℝ (fderiv ℝ L) 0) u) u := rfl
      rw [heq]
      calc |((fderiv ℝ (fderiv ℝ L) z - fderiv ℝ (fderiv ℝ L) 0) u) u|
          ≤ ‖(fderiv ℝ (fderiv ℝ L) z - fderiv ℝ (fderiv ℝ L) 0) u‖ * ‖u‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ L) z - fderiv ℝ (fderiv ℝ L) 0‖ * ‖u‖) * ‖u‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (δ₀ * ‖u‖) * ‖u‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlt (norm_nonneg _))
              (norm_nonneg _)
        _ = δ₀ * ‖u‖ ^ 2 := by ring
    have hdiff_sum : |∑ i : Fin k, (w_H i - w i) * hessAt (a i) z u| ≤ δ₀ * ‖u‖ ^ 2 := by
      have h1 : |∑ i : Fin k, (w_H i - w i) * hessAt (a i) z u| ≤
          ∑ i : Fin k, |w_H i - w i| * |hessAt (a i) z u| := by
        simpa only [abs_mul] using
          Finset.abs_sum_le_sum_abs (fun i => (w_H i - w i) * hessAt (a i) z u) Finset.univ
      have h2 : ∑ i : Fin k, |w_H i - w i| * |hessAt (a i) z u| ≤
          ∑ _i : Fin k, (C_w / H) * (M₂ * ‖u‖ ^ 2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hha : |hessAt (a i) z u| ≤ M₂ * ‖u‖ ^ 2 := by
          have ha2 : ‖fderiv ℝ (fderiv ℝ (a i)) z‖ ≤ M₂ :=
            (hderiv_bd i z (Metric.ball_subset_ball h2R₀_b hz2R)).2
          calc |fderiv ℝ (fderiv ℝ (a i)) z u u|
              ≤ ‖fderiv ℝ (fderiv ℝ (a i)) z u‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ (‖fderiv ℝ (fderiv ℝ (a i)) z‖ * ‖u‖) * ‖u‖ :=
                mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
            _ ≤ (M₂ * ‖u‖) * ‖u‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha2 (norm_nonneg _))
                  (norm_nonneg _)
            _ = M₂ * ‖u‖ ^ 2 := by ring
        exact mul_le_mul (hw_diff_bd i) hha (abs_nonneg _) (div_nonneg hC_w_nonneg hH_pos.le)
      have h3 : (∑ _i : Fin k, (C_w / H) * (M₂ * ‖u‖ ^ 2)) ≤ δ₀ * ‖u‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have hsmall : (k : ℝ) * (C_w / H * M₂) ≤ δ₀ := by
          have hk1 : (k : ℝ) ≤ (k : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
          have hm2 : M₂ ≤ M₂ + 1 := le_add_of_nonneg_right zero_le_one
          have hmul : C_w * M₂ * (k : ℝ) ≤ C_w * (M₂ + 1) * ((k : ℝ) + 1) := by gcongr
          have hdiv := div_le_div_of_nonneg_right (hmul.trans hHδ) hH_pos.le
          calc (k : ℝ) * (C_w / H * M₂) = C_w * M₂ * (k : ℝ) / H := by ring
            _ ≤ δ₀ * H / H := hdiv
            _ = δ₀ := mul_div_cancel_right₀ δ₀ hH_pos.ne'
        calc (k : ℝ) * ((C_w / H) * (M₂ * ‖u‖ ^ 2))
            = ((k : ℝ) * (C_w / H * M₂)) * ‖u‖ ^ 2 := by ring
          _ ≤ δ₀ * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)
      exact h1.trans (h2.trans h3)
    have hL0 := hcoerc u
    linarith [(abs_le.mp hdiff_L).1, (abs_le.mp hdiff_sum).1]
  -- Step 4: Exact penalty difference + remainder absorption
  let u := x - z_star
  let R : ℝ → ℝ := fun t => Real.exp t - 1 - t
  have hmin_diff : highPenalty g a c H x - highPenalty g a c H z_star ≤ 0 :=
    sub_nonpos.mpr (hmin.2 z_star (by simpa [Metric.mem_closedBall, dist_zero_right] using hz_star_mem))
  have hid : highPenalty g a c H x - highPenalty g a c H z_star =
      (L_H x - L_H z_star) + ∑ i : Fin k, (w_H i / H) * R (H * (a i x - a i z_star)) := by
    dsimp only [highPenalty, L_H, w_H, R]
    have hsum_eq : ∑ i : Fin k,
        (w_H i * a i x - w_H i * a i z_star +
          c * Real.exp (H * a i z_star) / H *
            (Real.exp (H * (a i x - a i z_star)) - 1 - H * (a i x - a i z_star))) =
        c / H * (∑ i : Fin k, Real.exp (H * a i x) - ∑ i : Fin k, Real.exp (H * a i z_star)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [w_H]
      have hexp_mul : Real.exp (H * a i z_star) * Real.exp (H * (a i x - a i z_star)) =
          Real.exp (H * a i x) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc c * Real.exp (H * a i z_star) * a i x - c * Real.exp (H * a i z_star) * a i z_star +
            c * Real.exp (H * a i z_star) / H *
              (Real.exp (H * (a i x - a i z_star)) - 1 - H * (a i x - a i z_star))
          = c / H * (Real.exp (H * a i z_star) * Real.exp (H * (a i x - a i z_star)) -
              Real.exp (H * a i z_star)) := by
            field_simp [hH_pos.ne']
            ring
        _ = c / H * (Real.exp (H * a i x) - Real.exp (H * a i z_star)) := by rw [hexp_mul]
    calc g x + c / H * ∑ i : Fin k, Real.exp (H * a i x) -
          (g z_star + c / H * ∑ i : Fin k, Real.exp (H * a i z_star))
        = (g x - g z_star) +
            c / H * (∑ i : Fin k, Real.exp (H * a i x) - ∑ i : Fin k, Real.exp (H * a i z_star)) := by
          ring
      _ = (g x - g z_star) + ∑ i : Fin k,
            (w_H i * a i x - w_H i * a i z_star +
              c * Real.exp (H * a i z_star) / H *
                (Real.exp (H * (a i x - a i z_star)) - 1 - H * (a i x - a i z_star))) := by
          rw [hsum_eq]
      _ = (g x + ∑ i : Fin k, w_H i * a i x - (g z_star + ∑ i : Fin k, w_H i * a i z_star)) +
            ∑ i : Fin k, c * Real.exp (H * a i z_star) / H *
              (Real.exp (H * (a i x - a i z_star)) - 1 - H * (a i x - a i z_star)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          ring
  -- Second-order lower bound on L_H x - L_H z_star
  have hLH_lb : fderiv ℝ L_H z_star u + δ₀ * ‖u‖ ^ 2 -
      (K / 2) * ∑ i ∈ I, (fderiv ℝ (a i) 0 u) ^ 2 ≤ L_H x - L_H z_star := by
    let m := 2 * δ₀ * ‖u‖ ^ 2 - K * ∑ i ∈ I, (fderiv ℝ (a i) 0 u) ^ 2
    let γ : ℝ → Vec d := fun t => z_star + t • u
    have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.closedBall (0 : Vec d) r := by
      intro t ht
      have hconv : (1 - t) • z_star + t • x ∈ Metric.closedBall (0 : Vec d) r :=
        (convex_closedBall (0 : Vec d) r) hz_star_mem hx_mem (sub_nonneg.mpr ht.2) ht.1 (by ring)
      convert hconv using 1
      dsimp only [γ, u]
      module
    have hγ_deriv (t : ℝ) : HasDerivAt γ u t := by
      have hs : HasDerivAt (fun s : ℝ => s • u) ((1 : ℝ) • u) t :=
        (hasDerivAt_id' t).smul_const u
      rw [one_smul] at hs
      exact hs.const_add z_star
    let ψ₁ : ℝ → ℝ := fun t => fderiv ℝ L_H (γ t) u - fderiv ℝ L_H z_star u - t * m
    let ψ₀ : ℝ → ℝ := fun t => L_H (γ t) - L_H z_star - t * fderiv ℝ L_H z_star u - (t ^ 2 / 2) * m
    have hψ₁_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt ψ₁ (hessAt L_H (γ t) u - m) t := fun t ht => by
      have hf_diff := hf_LH_diff_2R (γ t) (hclosed_ball (hγ_mem t ht))
      have hc : HasDerivAt (fun s => fderiv ℝ L_H (γ s) u) (hessAt L_H (γ t) u) t := by
        have hcomp := hf_diff.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
        simpa [hessAt] using hcomp.clm_apply (hasDerivAt_const t u)
      have hl : HasDerivAt (fun s => fderiv ℝ L_H z_star u + s * m) m t := by
        have hm := (hasDerivAt_id' t).mul_const m
        simpa using hm.const_add (fderiv ℝ L_H z_star u)
      convert hc.sub hl using 1
      funext s; dsimp only [ψ₁, Pi.sub_apply]; ring
    have hψ₀_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ₀ (ψ₁ t) t := fun t ht => by
      have hL_diff := hLH_diff_2R (γ t) (hclosed_ball (hγ_mem t ht))
      have hc : HasDerivAt (fun s => L_H (γ s)) (fderiv ℝ L_H (γ t) u) t :=
        hL_diff.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
      have hlin : HasDerivAt (fun s => L_H z_star + s * fderiv ℝ L_H z_star u + (s ^ 2 / 2) * m)
          (fderiv ℝ L_H z_star u + t * m) t := by
        have h1 : HasDerivAt (fun s : ℝ => s * fderiv ℝ L_H z_star u) (fderiv ℝ L_H z_star u) t := by
          simpa using (hasDerivAt_id' t).mul_const (fderiv ℝ L_H z_star u)
        have h2 : HasDerivAt (fun s : ℝ => (s ^ 2 / 2) * m) (t * m) t := by
          have hsq := (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).div_const 2).mul_const m
          convert hsq using 1
          · funext s; simp [sq]
          · ring
        have hadd := (h1.const_add (L_H z_star)).add h2
        convert hadd using 1
      convert hc.sub hlin using 1
      · funext s; dsimp only [ψ₀, Pi.sub_apply]; ring
      · dsimp only [ψ₁]; ring
    have hψ₁_mono : MonotoneOn ψ₁ (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun t ht => (hψ₁_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hψ₁_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => ?_)
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
      rw [(hψ₁_deriv t ht_mem).deriv]
      exact sub_nonneg.mpr (hLH_hess_lb (γ t) (hγ_mem t ht_mem) u)
    have hψ₁_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψ₁ t := fun t ht => by
      have h0 : ψ₁ 0 = 0 := by simp [ψ₁, γ]
      rw [← h0]
      exact hψ₁_mono ⟨le_rfl, zero_le_one⟩ ht ht.1
    have hψ₀_mono : MonotoneOn ψ₀ (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun t ht => (hψ₀_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hψ₀_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => ?_)
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
      rw [(hψ₀_deriv t ht_mem).deriv]
      exact hψ₁_nonneg t ht_mem
    have h01 := hψ₀_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    have h0 : ψ₀ 0 = 0 := by simp [ψ₀, γ]
    have h1 : ψ₀ 1 = L_H x - L_H z_star - fderiv ℝ L_H z_star u - m / 2 := by
      have hγ1 : γ 1 = x := by simp [γ, u]
      dsimp only [ψ₀]
      rw [hγ1]
      ring
    rw [h0, h1] at h01
    linarith
  -- Bound (K/2) ∑ (Df_i 0 u)^2 by K ∑ Δ_i^2 + (δ₀/2) ‖u‖^2
  let Δ : Fin k → ℝ := fun i => a i x - a i z_star
  have hK_grad_le : (K / 2) * ∑ i ∈ I, (fderiv ℝ (a i) 0 u) ^ 2 ≤
      K * ∑ i ∈ I, (Δ i) ^ 2 + (δ₀ / 2) * ‖u‖ ^ 2 := by
    have hterm : ∀ i ∈ I, (fderiv ℝ (a i) 0 u) ^ 2 ≤
        2 * (Δ i) ^ 2 + 2 * (M₂ * r) ^ 2 * ‖u‖ ^ 2 := fun i _ => by
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le'
        (f := a i) (φ := fderiv ℝ (a i) 0) (C := M₂ * r)
        (fun q hq => ha_diff_2R i q (hclosed_ball hq))
        (fun q hq => (hfa_lip i q hq).trans
          (mul_le_mul_of_nonneg_left (by simpa [Metric.mem_closedBall, dist_zero_right] using hq) hM₂))
        (convex_closedBall (0 : Vec d) r) hz_star_mem hx_mem
      have hdiff_eq : a i x - a i z_star = Δ i := rfl
      have hx_sub : x - z_star = u := rfl
      rw [hdiff_eq, hx_sub, Real.norm_eq_abs] at hmvt
      exact (sq_le_two_sq_add hmvt).trans_eq (by ring)
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum
    have hcard : (I.card : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (Finset.card_le_univ I).trans_eq (Fintype.card_fin k)
    have hr_sq : r ^ 2 ≤ r := by
      rw [sq]
      exact mul_le_of_le_one_right hr_pos.le hr_1
    have hquad_le : (K / 2) * (2 * (I.card : ℝ) * (M₂ * r) ^ 2 * ‖u‖ ^ 2) ≤ (δ₀ / 2) * ‖u‖ ^ 2 := by
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hM21_pos : 0 < M₂ + 1 := add_pos_of_nonneg_of_pos hM₂ zero_lt_one
      have hK1_pos : 0 < K + 1 := add_pos hK_pos zero_lt_one
      have hden_pos : 0 < (K + 1) * ((k : ℝ) + 1) * (M₂ + 1) ^ 2 :=
        mul_pos (mul_pos hK1_pos hk1_pos) (sq_pos_of_pos hM21_pos)
      have hcoeff : K * (I.card : ℝ) * M₂ ^ 2 * r ^ 2 ≤ δ₀ / 2 := by
        have hc1 : K * (I.card : ℝ) * M₂ ^ 2 ≤ (K + 1) * ((k : ℝ) + 1) * (M₂ + 1) ^ 2 := by
          have h1 : K ≤ K + 1 := le_add_of_nonneg_right zero_le_one
          have h2 : (I.card : ℝ) ≤ (k : ℝ) + 1 := hcard.trans (le_add_of_nonneg_right zero_le_one)
          have h3 : M₂ ^ 2 ≤ (M₂ + 1) ^ 2 :=
            pow_le_pow_left₀ hM₂ (le_add_of_nonneg_right zero_le_one) 2
          exact mul_le_mul (mul_le_mul h1 h2 (Nat.cast_nonneg _) hK1_pos.le) h3
            (sq_nonneg M₂) (mul_nonneg hK1_pos.le hk1_pos.le)
        have hc2 : (K + 1) * ((k : ℝ) + 1) * (M₂ + 1) ^ 2 * r ≤ δ₀ / 2 := by
          have hmul_d := mul_le_mul_of_nonneg_left hr_d hden_pos.le
          calc (K + 1) * ((k : ℝ) + 1) * (M₂ + 1) ^ 2 * r
              ≤ (K + 1) * ((k : ℝ) + 1) * (M₂ + 1) ^ 2 *
                  (δ₀ / (2 * ((k : ℝ) + 1) * (K + 1) * (M₂ + 1) ^ 2)) := hmul_d
            _ = δ₀ / 2 := by field_simp [hk1_pos.ne', hK1_pos.ne', hM21_pos.ne']
        calc K * (I.card : ℝ) * M₂ ^ 2 * r ^ 2
            ≤ (K + 1) * ((k : ℝ) + 1) * (M₂ + 1) ^ 2 * r ^ 2 :=
              mul_le_mul_of_nonneg_right hc1 (sq_nonneg r)
          _ ≤ (K + 1) * ((k : ℝ) + 1) * (M₂ + 1) ^ 2 * r :=
              mul_le_mul_of_nonneg_left hr_sq hden_pos.le
          _ ≤ δ₀ / 2 := hc2
      calc (K / 2) * (2 * (I.card : ℝ) * (M₂ * r) ^ 2 * ‖u‖ ^ 2)
          = (K * (I.card : ℝ) * M₂ ^ 2 * r ^ 2) * ‖u‖ ^ 2 := by ring
        _ ≤ (δ₀ / 2) * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left hsum (div_nonneg hK_pos.le zero_le_two)
    calc (K / 2) * ∑ i ∈ I, (fderiv ℝ (a i) 0 u) ^ 2
        ≤ (K / 2) * (2 * ∑ i ∈ I, (Δ i) ^ 2 + (I.card : ℝ) * (2 * (M₂ * r) ^ 2 * ‖u‖ ^ 2)) := hmul
      _ = K * ∑ i ∈ I, (Δ i) ^ 2 +
            (K / 2) * (2 * (I.card : ℝ) * (M₂ * r) ^ 2 * ‖u‖ ^ 2) := by ring
      _ ≤ K * ∑ i ∈ I, (Δ i) ^ 2 + (δ₀ / 2) * ‖u‖ ^ 2 := add_le_add le_rfl hquad_le
  -- Absorb K ∑ Δ_i^2 using half of active remainder
  have hrem_half : K * ∑ i ∈ I, (Δ i) ^ 2 ≤
      ∑ i ∈ I, (w_H i / (2 * H)) * R (H * Δ i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hwH_i := hwH_ge_min i hi
    have hΔ_bd : |Δ i| ≤ w_min / (8 * K) := by
      have hlip := ha_lip i x hx_mem z_star hz_star_mem
      have hnorm_u : ‖x - z_star‖ ≤ 2 * r := by
        have hx' : ‖x‖ ≤ r := hmin.1
        have hz' : ‖z_star‖ ≤ r := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hz_star_mem
        exact (norm_sub_le x z_star).trans ((add_le_add hx' hz').trans_eq (two_mul r).symm)
      have hM1 : M₁ * (2 * r) ≤ w_min / (8 * K) := by
        have hM1_1 : M₁ ≤ M₁ + 1 := le_add_of_nonneg_right zero_le_one
        have h1 : 2 * M₁ * r ≤ 2 * (M₁ + 1) * (w_min / (16 * (M₁ + 1) * (K + 1))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hM1_1 zero_le_two) hr_w hr_pos.le
            (mul_nonneg zero_le_two (by linarith))
        have h2 : 2 * (M₁ + 1) * (w_min / (16 * (M₁ + 1) * (K + 1))) = w_min / (8 * (K + 1)) := by
          field_simp [(by positivity : (0 : ℝ) < M₁ + 1), (by positivity : (0 : ℝ) < K + 1)]
          ring
        have h3 : w_min / (8 * (K + 1)) ≤ w_min / (8 * K) :=
          div_le_div_of_nonneg_left hw_min_pos.le (by positivity) (by linarith)
        calc M₁ * (2 * r) = 2 * M₁ * r := by ring
          _ ≤ w_min / (8 * K) := (h1.trans_eq h2).trans h3
      exact hlip.trans (mul_le_mul_of_nonneg_left hnorm_u hM₁ |>.trans hM1)
    have hM510_i := hM510 (H * Δ i)
    have hR_lb : (H * Δ i) ^ 2 / (2 * (1 + H * |Δ i|)) ≤ R (H * Δ i) := by
      simpa [R, abs_mul, abs_of_pos hH_pos] using hM510_i
    have hw_half : w_min / (2 * H) ≤ w_H i / (2 * H) :=
      div_le_div_of_nonneg_right hwH_i (by positivity)
    have hquad_lb : K * (Δ i) ^ 2 ≤ (w_min / (2 * H)) * ((H * Δ i) ^ 2 / (2 * (1 + H * |Δ i|))) := by
      by_cases hcase : H * |Δ i| ≤ 1
      · have hden : 1 + H * |Δ i| ≤ 2 := by linarith
        have hfrac : (H * Δ i) ^ 2 / 4 ≤ (H * Δ i) ^ 2 / (2 * (1 + H * |Δ i|)) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
        have hmul1 : (w_min / (2 * H)) * ((H * Δ i) ^ 2 / 4) ≤
            (w_min / (2 * H)) * ((H * Δ i) ^ 2 / (2 * (1 + H * |Δ i|))) :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
        have hsimpl : (w_min / (2 * H)) * ((H * Δ i) ^ 2 / 4) = (w_min * H / 8) * (Δ i) ^ 2 := by
          field_simp [hH_pos.ne']
          ring
        have hHK' : K ≤ w_min * H / 8 :=
          (le_div_iff₀ (by norm_num)).mpr ((mul_comm K 8).le.trans hHK)
        calc K * (Δ i) ^ 2 ≤ (w_min * H / 8) * (Δ i) ^ 2 := mul_le_mul_of_nonneg_right hHK' (sq_nonneg _)
          _ = (w_min / (2 * H)) * ((H * Δ i) ^ 2 / 4) := hsimpl.symm
          _ ≤ _ := hmul1
      · push Not at hcase
        have hden : 1 + H * |Δ i| ≤ 2 * (H * |Δ i|) := by linarith
        have hfrac : (H * Δ i) ^ 2 / (4 * (H * |Δ i|)) ≤
            (H * Δ i) ^ 2 / (2 * (1 + H * |Δ i|)) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
        have hmul1 : (w_min / (2 * H)) * ((H * Δ i) ^ 2 / (4 * (H * |Δ i|))) ≤
            (w_min / (2 * H)) * ((H * Δ i) ^ 2 / (2 * (1 + H * |Δ i|))) :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
        have hΔ_pos : 0 < |Δ i| := by
          have : 0 < H * |Δ i| := by linarith
          exact pos_of_mul_pos_right this hH_pos.le
        have hsimpl : (w_min / (2 * H)) * ((H * Δ i) ^ 2 / (4 * (H * |Δ i|))) =
            (w_min / 8) * |Δ i| := by
          rw [mul_pow, ← sq_abs (Δ i)]
          field_simp [hH_pos.ne', hΔ_pos.ne']
          ring
        have hKΔ' : K * |Δ i| ≤ w_min / 8 := by
          have := mul_le_mul_of_nonneg_left hΔ_bd (by positivity : 0 ≤ K)
          calc K * |Δ i| ≤ K * (w_min / (8 * K)) := this
            _ = w_min / 8 := by field_simp [hK_pos.ne']
        have hK_sq : K * (Δ i) ^ 2 ≤ (w_min / 8) * |Δ i| := by
          rw [← sq_abs (Δ i), sq]
          calc K * (|Δ i| * |Δ i|) = (K * |Δ i|) * |Δ i| := by ring
            _ ≤ (w_min / 8) * |Δ i| := mul_le_mul_of_nonneg_right hKΔ' hΔ_pos.le
        exact hK_sq.trans (hsimpl.symm.le.trans hmul1)
    exact hquad_lb.trans (mul_le_mul hw_half hR_lb
      (div_nonneg (sq_nonneg _) (by positivity)) (by positivity))
  -- Combine into main quadratic + remainder inequality
  have hrem_split : ∑ i ∈ I, (w_H i / (2 * H)) * R (H * Δ i) +
      ∑ i ∈ I, (w_H i / (2 * H)) * R (H * Δ i) ≤
      ∑ i : Fin k, (w_H i / H) * R (H * Δ i) := by
    have hsplit_I : ∑ i ∈ I, (w_H i / (2 * H)) * R (H * Δ i) +
        ∑ i ∈ I, (w_H i / (2 * H)) * R (H * Δ i) =
        ∑ i ∈ I, (w_H i / H) * R (H * Δ i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit_I]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun i _ _ =>
      mul_nonneg (div_nonneg (hwH_nonneg i) hH_pos.le)
        (exp_sub_linear_remainder_nonneg hM510 (H * Δ i))
  have hfLH_u : -(C₁ / H * ‖u‖) ≤ fderiv ℝ L_H z_star u := by
    have hnorm := ContinuousLinearMap.le_opNorm (fderiv ℝ L_H z_star) u
    have hbd := mul_le_mul_of_nonneg_right hLH_grad_bd (norm_nonneg u)
    linarith [(abs_le.mp (Real.norm_eq_abs _ ▸ hnorm.trans hbd)).1]
  have hmain_ineq : (δ₀ / 2) * ‖u‖ ^ 2 + ∑ i ∈ I, (w_H i / (2 * H)) * R (H * Δ i) ≤
      C₁ / H * ‖u‖ := by
    linarith [hmin_diff, hid, hLH_lb, hK_grad_le, hrem_half, hrem_split, hfLH_u]
  -- Conclusion 1: ‖x‖ ≤ C_out / H
  have hsum_R_nonneg : 0 ≤ ∑ i ∈ I, (w_H i / (2 * H)) * R (H * Δ i) :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (div_nonneg (hwH_nonneg i) (by positivity))
        (exp_sub_linear_remainder_nonneg hM510 (H * Δ i))
  have hu_quad : (δ₀ / 2) * ‖u‖ ^ 2 ≤ C₁ / H * ‖u‖ := by linarith
  have hu_bd : ‖u‖ ≤ C₂ / H := by
    by_cases hu0 : ‖u‖ = 0
    · rw [hu0]
      exact div_nonneg (div_nonneg (mul_nonneg (by norm_num) hC₁_nonneg) hδ₀_pos.le) hH_pos.le
    · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
      have hdiv : (δ₀ / 2) * ‖u‖ ≤ C₁ / H :=
        le_of_mul_le_mul_right
          (by calc ((δ₀ / 2) * ‖u‖) * ‖u‖ = (δ₀ / 2) * ‖u‖ ^ 2 := by ring
            _ ≤ (C₁ / H) * ‖u‖ := hu_quad) hu_pos
      dsimp only [C₂]
      calc ‖u‖ ≤ (C₁ / H) / (δ₀ / 2) :=
            (le_div_iff₀ (half_pos hδ₀_pos)).mpr ((mul_comm ‖u‖ (δ₀ / 2)).trans_le hdiv)
        _ = 2 * C₁ / δ₀ / H := by ring
  refine ⟨?_, ?_⟩
  · have htri : ‖x‖ ≤ ‖z_star‖ + ‖u‖ := by
      simpa [u] using norm_add_le z_star (x - z_star)
    calc ‖x‖ ≤ ‖z_star‖ + ‖u‖ := htri
      _ ≤ ‖y‖ / H + C₂ / H := add_le_add hz_star_norm.le hu_bd
      _ = (‖y‖ + C₂) / H := by ring
      _ ≤ C_out / H := by
          apply div_le_div_of_nonneg_right _ hH_pos.le
          dsimp only [C_out, C₂]
          exact le_add_of_nonneg_right zero_le_one
  -- Conclusion 2: Active weight convergence
  intro i hai0
  have hi : i ∈ I := (hI_iff i).mpr hai0
  have hsingle_R : (w_min / (2 * H)) * R (H * Δ i) ≤
      ∑ j ∈ I, (w_H j / (2 * H)) * R (H * Δ j) := by
    have h1 : (w_min / (2 * H)) * R (H * Δ i) ≤ (w_H i / (2 * H)) * R (H * Δ i) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hwH_ge_min i hi) (by positivity))
        (exp_sub_linear_remainder_nonneg hM510 (H * Δ i))
    have h2 : (w_H i / (2 * H)) * R (H * Δ i) ≤
        ∑ j ∈ I, (w_H j / (2 * H)) * R (H * Δ j) :=
      Finset.single_le_sum (f := fun j => (w_H j / (2 * H)) * R (H * Δ j))
        (fun j _ => mul_nonneg (div_nonneg (hwH_nonneg j) (by positivity))
          (exp_sub_linear_remainder_nonneg hM510 (H * Δ j))) hi
    exact h1.trans h2
  have hR_bd : R (H * Δ i) ≤ C₃ / H := by
    have h1 : (w_min / (2 * H)) * R (H * Δ i) ≤ C₁ / H * ‖u‖ := by
      have hquad_nn : 0 ≤ (δ₀ / 2) * ‖u‖ ^ 2 := mul_nonneg (half_pos hδ₀_pos).le (sq_nonneg ‖u‖)
      exact (le_add_of_nonneg_of_le hquad_nn hsingle_R).trans hmain_ineq
    have h2 : C₁ / H * ‖u‖ ≤ C₁ * C₂ / H ^ 2 := by
      calc C₁ / H * ‖u‖ ≤ C₁ / H * (C₂ / H) :=
            mul_le_mul_of_nonneg_left hu_bd (div_nonneg hC₁_nonneg hH_pos.le)
        _ = C₁ * C₂ / H ^ 2 := by ring
    have h3 : (w_min / (2 * H)) * R (H * Δ i) ≤ C₁ * C₂ / H ^ 2 := h1.trans h2
    have hmul := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * H / w_min)
    have hlhs : 2 * H / w_min * ((w_min / (2 * H)) * R (H * Δ i)) = R (H * Δ i) := by
      field_simp [hw_min_pos.ne', hH_pos.ne']
    have hrhs : 2 * H / w_min * (C₁ * C₂ / H ^ 2) = C₃ / H := by
      dsimp only [C₃]
      field_simp [hw_min_pos.ne', hH_pos.ne']
    rw [hlhs, hrhs] at hmul
    exact hmul
  have hΔ_small : |H * Δ i| < ε' := by
    by_contra hge
    push Not at hge
    have hmono := quad_remainder_mono hε'_pos.le hge
    have hM510_bd := hM510 (H * Δ i)
    have heq_sq : |H * Δ i| ^ 2 = (H * Δ i) ^ 2 := sq_abs (H * Δ i)
    rw [heq_sq] at hmono
    have hcontra : ε' ^ 2 / (2 * (1 + ε')) ≤ C₃ / H := hmono.trans (hM510_bd.trans hR_bd)
    have hcontra2 : ε' ^ 2 * H ≤ C₃ * 2 * (1 + ε') :=
      ((div_le_div_iff₀ (by positivity : 0 < 2 * (1 + ε')) hH_pos).mp hcontra).trans_eq
        (mul_assoc C₃ 2 (1 + ε')).symm
    exact not_lt_of_ge hcontra2 hHε3
  have happrox : |H * a i z_star - fderiv ℝ (a i) 0 y| < ε' :=
    (hz_active_approx i hi).trans_lt ((div_lt_iff₀ hH_pos).mpr hHεa)
  have heq_split : H * a i x - fderiv ℝ (a i) 0 y =
      H * Δ i + (H * a i z_star - fderiv ℝ (a i) 0 y) := by
    dsimp only [Δ]
    ring
  rw [heq_split]
  have hε'_half : ε' ≤ ε / 2 := min_le_left _ _
  calc |H * Δ i + (H * a i z_star - fderiv ℝ (a i) 0 y)|
      ≤ |H * Δ i| + |H * a i z_star - fderiv ℝ (a i) 0 y| := abs_add_le _ _
    _ < ε' + ε' := add_lt_add hΔ_small happrox
    _ ≤ ε := (add_le_add hε'_half hε'_half).trans_eq (add_halves ε)

end Sphere.Proofs

