import SphereWork.M819.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Calculus.ContDiff.Bounds

noncomputable section
open Filter Metric Set Topology MeasureTheory
open scoped RealInnerProductSpace BigOperators

namespace Sphere.Proofs.M819Work
open Sphere Sphere.Tasks

set_option maxHeartbeats 1000000

/-! ## A local uniqueness lemma for critical points in an anti-invariant eigenspace -/

lemma iteratedFDeriv_two_diag_smul (Φ : Vec 13 → ℝ) (q w : Vec 13) (r : ℝ) :
    (iteratedFDeriv ℝ 2 Φ q : (Fin 2 → Vec 13) → ℝ) (fun _ => r • w) =
      r ^ 2 * (iteratedFDeriv ℝ 2 Φ q : (Fin 2 → Vec 13) → ℝ) (fun _ => w) := by
  let F := (iteratedFDeriv ℝ 2 Φ q : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Vec 13) ℝ)
  have h := ContinuousMultilinearMap.map_smul_univ F (fun _ : Fin 2 => r) (fun _ : Fin 2 => w)
  have hprod : (∏ _ : Fin 2, r) = r ^ 2 := by
    simp [Fin.prod_univ_two, sq]
  simpa [F, hprod, smul_eq_mul] using h

/-- Continuity of the diagonal second Fréchet derivative in both variables. -/
lemma continuous_iteratedFDeriv_two_diag {Φ : Vec 13 → ℝ} (hΦ : ContDiff ℝ 2 Φ) :
    Continuous fun p : Vec 13 × Vec 13 =>
      (iteratedFDeriv ℝ 2 Φ p.1 : (Fin 2 → Vec 13) → ℝ) (fun _ => p.2) := by
  classical
  let F := ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Vec 13) ℝ
  have hiter : Continuous fun q : Vec 13 => iteratedFDeriv ℝ 2 Φ q :=
    hΦ.continuous_iteratedFDeriv le_rfl
  have hdiag : Continuous fun w : Vec 13 => (fun _ : Fin 2 => w : Fin 2 → Vec 13) :=
    continuous_pi fun _ => continuous_id
  have hA : Continuous fun p : Vec 13 × Vec 13 =>
      (iteratedFDeriv ℝ 2 Φ p.1, fun _ : Fin 2 => p.2) :=
    (hiter.comp continuous_fst).prodMk (hdiag.comp continuous_snd)
  have heval : Continuous fun z : F × (Fin 2 → Vec 13) => z.1 z.2 :=
    ContinuousEval.continuous_eval
  exact heval.comp hA

/-- If the diagonal second derivative is bounded below at `q = 0` on the whole
subspace `W`, then it stays bounded below uniformly on a small neighborhood of `q = 0`. -/
lemma uniform_second_neighborhood
    (T : Vec 13 →ₗ[ℝ] Vec 13) (Φ : Vec 13 → ℝ) (hΦ : ContDiff ℝ 2 Φ)
    (hne : ∃ w : WmSub T, w ≠ 0) {c : ℝ} (hc : 0 < c)
    (h0 : ∀ w : WmSub T, c * ‖(w : Vec 13)‖ ^ 2 ≤
      (iteratedFDeriv ℝ 2 Φ 0 : (Fin 2 → Vec 13) → ℝ) (fun _ => (w : Vec 13))) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ q : Vec 13, ‖q‖ < ρ → ∀ w : WmSub T,
      (c / 2) * ‖(w : Vec 13)‖ ^ 2 ≤
        (iteratedFDeriv ℝ 2 Φ q : (Fin 2 → Vec 13) → ℝ) (fun _ => (w : Vec 13)) := by
  classical
  let W := WmSub T
  let P : Vec 13 × Vec 13 → ℝ := fun p =>
    (iteratedFDeriv ℝ 2 Φ p.1 : (Fin 2 → Vec 13) → ℝ) (fun _ => p.2)
  have hPcont : Continuous P := continuous_iteratedFDeriv_two_diag hΦ
  have hPcontW : Continuous fun p : Vec 13 × W => P (p.1, (p.2 : Vec 13)) :=
    hPcont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hcompact : IsCompact (Metric.sphere (0 : W) (1 : ℝ)) := isCompact_sphere _ _
  have hunit : ∃ ρ > 0, ∀ q : Vec 13, ‖q‖ < ρ →
      ∀ w : W, w ∈ Metric.sphere (0 : W) (1 : ℝ) → c / 2 ≤ P (q, (w : Vec 13)) := by
    by_contra h
    push_neg at h
    have hex : ∀ n : ℕ, ∃ (q : Vec 13) (w : W), ‖q‖ < 1 / ((n : ℝ) + 1) ∧
        w ∈ Metric.sphere (0 : W) 1 ∧ P (q, (w : Vec 13)) < c / 2 := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨q, hq, w, hw, hqQ⟩ := h (1 / ((n : ℝ) + 1)) hpos
      exact ⟨q, w, hq, hw, hqQ⟩
    choose q w hqnorm hwsphere hQle using hex
    obtain ⟨w0, hw0, φ, hφ_mono, hwlim⟩ := hcompact.tendsto_subseq hwsphere
    have hqlim : Tendsto (fun n => q (φ n)) atTop (𝓝 (0 : Vec 13)) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound : ∀ n, ‖q (φ n)‖ ≤ 1 / ((n : ℝ) + 1) := by
        intro n
        have h1 := hqnorm (φ n)
        have hle_n : (n : ℝ) + 1 ≤ (φ n : ℝ) + 1 := by
          have := hφ_mono.id_le n
          exact_mod_cast Nat.add_le_add_right this 1
        have hpos1 : 0 < (n : ℝ) + 1 := by positivity
        calc ‖q (φ n)‖ ≤ 1 / ((φ n : ℝ) + 1) := le_of_lt h1
          _ ≤ 1 / ((n : ℝ) + 1) := by
              apply one_div_le_one_div_of_le hpos1 hle_n
      refine squeeze_zero (fun n => norm_nonneg _) hbound ?_
      have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact hlim
    have hpairlim : Tendsto (fun n => (q (φ n), w (φ n))) atTop (𝓝 ((0 : Vec 13), w0)) :=
      hqlim.prodMk_nhds hwlim
    have hlimQ : Tendsto (fun n => P (q (φ n), ((w (φ n)) : Vec 13))) atTop
        (𝓝 (P (0, (w0 : Vec 13)))) := by
      have := (hPcontW.tendsto ((0 : Vec 13), w0)).comp hpairlim
      simpa [Function.comp_def] using this
    have h0gt : c / 2 < P (0, (w0 : Vec 13)) := by
      have hle := h0 w0
      have hwnorm : ‖(w0 : Vec 13)‖ = 1 := by
        simpa [Metric.mem_sphere, dist_zero_right] using hw0
      rw [hwnorm] at hle
      norm_num at hle
      linarith
    have hev : ∀ᶠ n in atTop, c / 2 < P (q (φ n), ((w (φ n)) : Vec 13)) :=
      hlimQ.eventually (Ioi_mem_nhds h0gt)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    exact lt_asymm (hN N le_rfl) (hQle (φ N))
  obtain ⟨ρ, hρ, hρbound⟩ := hunit
  refine ⟨ρ, hρ, ?_⟩
  intro q hq w
  by_cases hw0 : w = 0
  · subst hw0
    have hz : (fun _ : Fin 2 => ((0 : W) : Vec 13)) = (0 : Fin 2 → Vec 13) := rfl
    rw [hz]
    simp [ContinuousMultilinearMap.map_zero]
  have hwnorm : ‖(w : Vec 13)‖ ≠ 0 := norm_ne_zero_iff.mpr (by
    intro h
    apply hw0
    apply Subtype.ext
    simpa using h)
  let r : ℝ := ‖(w : Vec 13)‖
  have hr : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hwnorm)
  let u : W := (r⁻¹ : ℝ) • w
  have hu_norm : ‖(u : Vec 13)‖ = 1 := by
    change ‖(r⁻¹ : ℝ) • (w : Vec 13)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    field_simp [hr.ne']
  have hu_sphere : u ∈ Metric.sphere (0 : W) 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hu_norm
  have hPeq : P (q, (w : Vec 13)) = r ^ 2 * P (q, (u : Vec 13)) := by
    have h := iteratedFDeriv_two_diag_smul Φ q (u : Vec 13) r
    have hwu : r • (u : Vec 13) = (w : Vec 13) := by
      change r • ((r⁻¹ : ℝ) • (w : Vec 13)) = (w : Vec 13)
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    simpa [P, hwu] using h
  have hbound := hρbound q hq u hu_sphere
  change (c / 2) * ‖(w : Vec 13)‖ ^ 2 ≤ P (q, (w : Vec 13))
  rw [hPeq]
  have hsq : r ^ 2 = ‖(w : Vec 13)‖ ^ 2 := rfl
  rw [← hsq]
  simpa [mul_comm] using mul_le_mul_of_nonneg_left hbound (sq_nonneg r)

/-- Derivative of `s ↦ Φ (t + s • w)` is `fderiv Φ (t + s • w) w`. -/
lemma hasDerivAt_line {Φ : Vec 13 → ℝ} (hΦ : Differentiable ℝ Φ)
    (t w : Vec 13) (s : ℝ) :
    HasDerivAt (fun u : ℝ => Φ (t + u • w))
      (fderiv ℝ Φ (t + s • w) w) s := by
  have hline : HasDerivAt (fun u : ℝ => t + u • w) w s := by
    simpa using ((hasDerivAt_id (s : ℝ)).smul_const w).const_add t
  have hd : HasFDerivAt Φ (fderiv ℝ Φ (t + s • w)) (t + s • w) :=
    (hΦ (t + s • w)).hasFDerivAt
  simpa [Function.comp_def] using hd.comp_hasDerivAt s hline

/-- Second derivative along a line is the diagonal second Fréchet derivative. -/
lemma iteratedDeriv_two_line_eq {Φ : Vec 13 → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (t w : Vec 13) (s : ℝ) :
    iteratedDeriv 2 (fun u : ℝ => Φ (t + u • w)) s =
      (iteratedFDeriv ℝ 2 Φ (t + s • w) : (Fin 2 → Vec 13) → ℝ) (fun _ => w) := by
  let line : ℝ → Vec 13 := fun u => t + u • w
  have hline : ContDiffAt ℝ 2 line s := by fun_prop
  have hval := iteratedDeriv_vcomp_two (g := Φ) (f := line) (x := s)
    (hΦ.contDiffAt) hline
  have hf0 : line s = t + s • w := rfl
  have hderiv : deriv line s = w := by
    have h := ((hasDerivAt_id (s : ℝ)).smul_const w).const_add t
    simpa [line] using h.deriv
  have hline_deriv : deriv line = fun _ => w := by
    funext u
    have h := ((hasDerivAt_id u).smul_const w).const_add t
    simpa [line] using h.deriv
  have hsecond : iteratedDeriv 2 line s = 0 := by
    rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one,
      hline_deriv]
    simp
  rw [hf0, hderiv, hsecond] at hval
  simp only [ContinuousLinearMap.map_zero, add_zero] at hval
  simpa [Function.comp_def, line] using hval

lemma deriv_eq_zero_of_even (E : ℝ → ℝ) (hE : ∀ s, E (-s) = E s)
    (hd : DifferentiableAt ℝ E 0) : deriv E 0 = 0 := by
  have hneg : HasDerivAt (fun s : ℝ => -s) (-1) 0 := by simpa using hasDerivAt_neg (0 : ℝ)
  have hcomp : HasDerivAt (fun s : ℝ => E (-s)) (deriv E 0 * (-1)) 0 := by
    have := HasDerivAt.comp (h := fun s : ℝ => -s) (h₂ := E) (x := 0)
      hd.hasDerivAt hneg
    simpa [Function.comp_def] using this
  have heq : (fun s : ℝ => E (-s)) = E := by funext s; exact hE s
  rw [heq] at hcomp
  have hdiff := hcomp.unique hd.hasDerivAt
  linarith

/-- Local critical-point uniqueness in the anti-invariant eigenspace. -/
theorem local_critical_odd_zero
    (T : Vec 13 →ₗ[ℝ] Vec 13) (hT : ∀ p, T (T p) = p)
    (Φ : Vec 13 → ℝ) (hΦ : ContDiff ℝ 2 Φ)
    (hTeven : ∀ p, Φ (T p) = Φ p)
    (hne : ∃ w : WmSub T, w ≠ 0) {c : ℝ} (hc : 0 < c)
    (hpos : ∀ w : WmSub T, c * ‖(w : Vec 13)‖ ^ 2 ≤
      (iteratedFDeriv ℝ 2 Φ 0 : (Fin 2 → Vec 13) → ℝ) (fun _ => (w : Vec 13))) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ p : Vec 13, ‖p‖ < ρ → fderiv ℝ Φ p = 0 → PmLin T p = 0 := by
  obtain ⟨ρ0, hρ0, hnear⟩ := uniform_second_neighborhood T Φ hΦ hne hc hpos
  let Tc : Vec 13 →L[ℝ] Vec 13 := T.toContinuousLinearMap
  let B : ℝ := ‖Tc‖ + 1
  have hB : 0 < B := by
    dsimp [B]
    linarith [norm_nonneg Tc]
  let ρ : ℝ := ρ0 / (2 * B)
  have hρ : 0 < ρ := by positivity
  refine ⟨ρ, hρ, ?_⟩
  intro p hp hgrad
  let t : Vec 13 := PpLin T p
  let z : Vec 13 := PmLin T p
  have hTt : T t = t := T_Pp T hT p
  have hTz : T z = -z := T_Pm T hT p
  have htz : t + z = p := Pp_add_Pm T p
  have hzmem : z ∈ WmSub T := Pm_mem T hT p
  by_contra hz
  have hznonzero : (⟨z, hzmem⟩ : WmSub T) ≠ 0 := by
    intro h
    apply hz
    exact congrArg Subtype.val h
  have hznorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hTbound : ‖T p‖ ≤ ‖Tc‖ * ‖p‖ := by
    simpa [Tc] using Tc.le_opNorm p
  have ht_bound : ‖t‖ ≤ B / 2 * ‖p‖ := by
    have ht_eq : t = (1 / 2 : ℝ) • (p + T p) := rfl
    have hsum : ‖p + T p‖ ≤ B * ‖p‖ := by
      have h1 := norm_add_le p (T p)
      dsimp [B]
      nlinarith [norm_nonneg p]
    calc ‖t‖ = ‖(1 / 2 : ℝ) • (p + T p)‖ := by rw [ht_eq]
      _ = (1 / 2) * ‖p + T p‖ := by
          simpa using norm_smul (1 / 2 : ℝ) (p + T p)
      _ ≤ (1 / 2) * (B * ‖p‖) := by gcongr
      _ = B / 2 * ‖p‖ := by ring
  have hz_bound : ‖z‖ ≤ B / 2 * ‖p‖ := by
    have hz_eq : z = (1 / 2 : ℝ) • (p - T p) := rfl
    have hdiff : ‖p - T p‖ ≤ B * ‖p‖ := by
      have h1 := norm_sub_le p (T p)
      dsimp [B]
      nlinarith [norm_nonneg p]
    calc ‖z‖ = ‖(1 / 2 : ℝ) • (p - T p)‖ := by rw [hz_eq]
      _ = (1 / 2) * ‖p - T p‖ := by
          simpa using norm_smul (1 / 2 : ℝ) (p - T p)
      _ ≤ (1 / 2) * (B * ‖p‖) := by gcongr
      _ = B / 2 * ‖p‖ := by ring
  have hline_norm : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖t + s • z‖ < ρ0 := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hsz : ‖s • z‖ ≤ ‖z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
      exact mul_le_of_le_one_left (norm_nonneg z) hs.2
    have hsum : ‖t + s • z‖ ≤ ‖t‖ + ‖s • z‖ := norm_add_le _ _
    have hcomb : ‖t‖ + ‖z‖ ≤ B * ‖p‖ := by
      nlinarith [ht_bound, hz_bound]
    have hBp : B * ‖p‖ < ρ0 := by
      have hpB : ‖p‖ < ρ0 / (2 * B) := by simpa [ρ] using hp
      rw [lt_div_iff₀ (by positivity : 0 < 2 * B)] at hpB
      nlinarith
    linarith
  let E : ℝ → ℝ := fun s => Φ (t + s • z)
  have hEdiff : Differentiable ℝ E := by
    intro s
    exact ((hasDerivAt_line (hΦ.differentiable (by norm_num)) t z s).differentiableAt)
  have hEderiv (s : ℝ) : deriv E s = fderiv ℝ Φ (t + s • z) z := by
    exact (hasDerivAt_line (hΦ.differentiable (by norm_num)) t z s).deriv
  have hEderiv2 (s : ℝ) : deriv (deriv E) s =
      (iteratedFDeriv ℝ 2 Φ (t + s • z) : (Fin 2 → Vec 13) → ℝ) (fun _ => z) := by
    have h := iteratedDeriv_two_line_eq hΦ t z s
    rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one] at h
    exact h
  have hderiv0 : deriv E 0 = 0 := by
    apply deriv_eq_zero_of_even E
    · intro s
      dsimp [E]
      have hTs : T (t + s • z) = t + (-s) • z := by
        rw [map_add, map_smul, hTt, hTz]
        simp [smul_neg]
      rw [← hTs]
      exact hTeven (t + s • z)
    · exact hEdiff 0
  have hderiv1 : deriv E 1 = 0 := by
    rw [hEderiv 1]
    have htp : t + (1 : ℝ) • z = p := by rw [one_smul, htz]
    rw [htp]
    have := congrArg (fun L : Vec 13 →L[ℝ] ℝ => L z) hgrad
    simpa using this
  have hsecond_pos : ∀ s ∈ Set.Ioo (0:ℝ) 1, 0 < deriv (deriv E) s := by
    intro s hs
    rw [hEderiv2 s]
    have hsIcc : s ∈ Set.Icc (0:ℝ) 1 := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
    have hq := hnear (t + s • z) (hline_norm s hsIcc) ⟨z, hzmem⟩
    have hzsq : 0 < ‖(⟨z, hzmem⟩ : WmSub T)‖ ^ 2 := by
      simpa using (sq_pos_of_pos hznorm_pos : 0 < ‖z‖ ^ 2)
    have hthis : (c / 2) * ‖(⟨z, hzmem⟩ : WmSub T)‖ ^ 2 ≤
        (iteratedFDeriv ℝ 2 Φ (t + s • z) : (Fin 2 → Vec 13) → ℝ) (fun _ => z) := by
      simpa using hq
    nlinarith [hc, hzsq, hthis]
  have hcont_deriv : ContinuousOn (deriv E) (Set.Icc (0:ℝ) 1) := by
    apply Continuous.continuousOn
    have hfun : deriv E = fun s => fderiv ℝ Φ (t + s • z) z := by
      funext s; exact hEderiv s
    rw [hfun]
    have hline : Continuous fun s : ℝ => t + s • z := by fun_prop
    have hf : Continuous fun s : ℝ => fderiv ℝ Φ (t + s • z) :=
      (hΦ.continuous_fderiv (by norm_num)).comp hline
    exact hf.clm_apply (continuous_const : Continuous fun _ : ℝ => z)
  have hmono : StrictMonoOn (deriv E) (Set.Icc (0:ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) hcont_deriv
    intro s hs
    rw [interior_Icc] at hs
    exact hsecond_pos s hs
  have hlt : deriv E 0 < deriv E 1 := hmono (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- Variant of `local_critical_odd_zero` taking an explicit uniform Hessian
positivity neighborhood. -/
theorem local_critical_odd_zero_of_near
    (T : Vec 13 →ₗ[ℝ] Vec 13) (hT : ∀ p, T (T p) = p)
    (Φ : Vec 13 → ℝ) (hΦ : ContDiff ℝ 2 Φ)
    (hTeven : ∀ p, Φ (T p) = Φ p)
    {ρ0 c : ℝ} (hρ0 : 0 < ρ0) (hc : 0 < c)
    (hnear : ∀ q : Vec 13, ‖q‖ < ρ0 → ∀ w : WmSub T,
      (c / 2) * ‖(w : Vec 13)‖ ^ 2 ≤
        (iteratedFDeriv ℝ 2 Φ q : (Fin 2 → Vec 13) → ℝ) (fun _ => (w : Vec 13))) :
    ∀ p : Vec 13, ‖p‖ < ρ0 / (2 * (‖T.toContinuousLinearMap‖ + 1)) →
      fderiv ℝ Φ p = 0 → PmLin T p = 0 := by
  let Tc : Vec 13 →L[ℝ] Vec 13 := T.toContinuousLinearMap
  let B : ℝ := ‖Tc‖ + 1
  have hB : 0 < B := by
    dsimp [B]
    linarith [norm_nonneg Tc]
  let ρ : ℝ := ρ0 / (2 * B)
  intro p hp hgrad
  have hpρ : ‖p‖ < ρ := by simpa [ρ, B, Tc] using hp
  let t : Vec 13 := PpLin T p
  let z : Vec 13 := PmLin T p
  have hTt : T t = t := T_Pp T hT p
  have hTz : T z = -z := T_Pm T hT p
  have htz : t + z = p := Pp_add_Pm T p
  have hzmem : z ∈ WmSub T := Pm_mem T hT p
  by_contra hz
  have hznonzero : (⟨z, hzmem⟩ : WmSub T) ≠ 0 := by
    intro h
    apply hz
    exact congrArg Subtype.val h
  have hznorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hTbound : ‖T p‖ ≤ ‖Tc‖ * ‖p‖ := by
    simpa [Tc] using Tc.le_opNorm p
  have ht_bound : ‖t‖ ≤ B / 2 * ‖p‖ := by
    have ht_eq : t = (1 / 2 : ℝ) • (p + T p) := rfl
    have hsum : ‖p + T p‖ ≤ B * ‖p‖ := by
      have h1 := norm_add_le p (T p)
      dsimp [B]
      nlinarith [norm_nonneg p]
    calc ‖t‖ = ‖(1 / 2 : ℝ) • (p + T p)‖ := by rw [ht_eq]
      _ = (1 / 2) * ‖p + T p‖ := by
          simpa using norm_smul (1 / 2 : ℝ) (p + T p)
      _ ≤ (1 / 2) * (B * ‖p‖) := by gcongr
      _ = B / 2 * ‖p‖ := by ring
  have hz_bound : ‖z‖ ≤ B / 2 * ‖p‖ := by
    have hz_eq : z = (1 / 2 : ℝ) • (p - T p) := rfl
    have hdiff : ‖p - T p‖ ≤ B * ‖p‖ := by
      have h1 := norm_sub_le p (T p)
      dsimp [B]
      nlinarith [norm_nonneg p]
    calc ‖z‖ = ‖(1 / 2 : ℝ) • (p - T p)‖ := by rw [hz_eq]
      _ = (1 / 2) * ‖p - T p‖ := by
          simpa using norm_smul (1 / 2 : ℝ) (p - T p)
      _ ≤ (1 / 2) * (B * ‖p‖) := by gcongr
      _ = B / 2 * ‖p‖ := by ring
  have hline_norm : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖t + s • z‖ < ρ0 := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hsz : ‖s • z‖ ≤ ‖z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
      exact mul_le_of_le_one_left (norm_nonneg z) hs.2
    have hsum : ‖t + s • z‖ ≤ ‖t‖ + ‖s • z‖ := norm_add_le _ _
    have hcomb : ‖t‖ + ‖z‖ ≤ B * ‖p‖ := by
      nlinarith [ht_bound, hz_bound]
    have hBp : B * ‖p‖ < ρ0 := by
      have hpB : ‖p‖ < ρ0 / (2 * B) := by simpa [ρ] using hpρ
      rw [lt_div_iff₀ (by positivity : 0 < 2 * B)] at hpB
      nlinarith
    linarith
  let E : ℝ → ℝ := fun s => Φ (t + s • z)
  have hEdiff : Differentiable ℝ E := by
    intro s
    exact ((hasDerivAt_line (hΦ.differentiable (by norm_num)) t z s).differentiableAt)
  have hEderiv (s : ℝ) : deriv E s = fderiv ℝ Φ (t + s • z) z := by
    exact (hasDerivAt_line (hΦ.differentiable (by norm_num)) t z s).deriv
  have hEderiv2 (s : ℝ) : deriv (deriv E) s =
      (iteratedFDeriv ℝ 2 Φ (t + s • z) : (Fin 2 → Vec 13) → ℝ) (fun _ => z) := by
    have h := iteratedDeriv_two_line_eq hΦ t z s
    rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one] at h
    exact h
  have hderiv0 : deriv E 0 = 0 := by
    apply deriv_eq_zero_of_even E
    · intro s
      dsimp [E]
      have hTs : T (t + s • z) = t + (-s) • z := by
        rw [map_add, map_smul, hTt, hTz]
        simp [smul_neg]
      rw [← hTs]
      exact hTeven (t + s • z)
    · exact hEdiff 0
  have hderiv1 : deriv E 1 = 0 := by
    rw [hEderiv 1]
    have htp : t + (1 : ℝ) • z = p := by rw [one_smul, htz]
    rw [htp]
    have := congrArg (fun L : Vec 13 →L[ℝ] ℝ => L z) hgrad
    simpa using this
  have hsecond_pos : ∀ s ∈ Set.Ioo (0:ℝ) 1, 0 < deriv (deriv E) s := by
    intro s hs
    rw [hEderiv2 s]
    have hsIcc : s ∈ Set.Icc (0:ℝ) 1 := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
    have hq := hnear (t + s • z) (hline_norm s hsIcc) ⟨z, hzmem⟩
    have hzsq : 0 < ‖(⟨z, hzmem⟩ : WmSub T)‖ ^ 2 := by
      simpa using (sq_pos_of_pos hznorm_pos : 0 < ‖z‖ ^ 2)
    have hthis : (c / 2) * ‖(⟨z, hzmem⟩ : WmSub T)‖ ^ 2 ≤
        (iteratedFDeriv ℝ 2 Φ (t + s • z) : (Fin 2 → Vec 13) → ℝ) (fun _ => z) := by
      simpa using hq
    nlinarith [hc, hzsq, hthis]
  have hcont_deriv : ContinuousOn (deriv E) (Set.Icc (0:ℝ) 1) := by
    apply Continuous.continuousOn
    have hfun : deriv E = fun s => fderiv ℝ Φ (t + s • z) z := by
      funext s; exact hEderiv s
    rw [hfun]
    have hline : Continuous fun s : ℝ => t + s • z := by fun_prop
    have hf : Continuous fun s : ℝ => fderiv ℝ Φ (t + s • z) :=
      (hΦ.continuous_fderiv (by norm_num)).comp hline
    exact hf.clm_apply (continuous_const : Continuous fun _ : ℝ => z)
  have hmono : StrictMonoOn (deriv E) (Set.Icc (0:ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) hcont_deriv
    intro s hs
    rw [interior_Icc] at hs
    exact hsecond_pos s hs
  have hlt : deriv E 0 < deriv E 1 := hmono (by norm_num) (by norm_num) (by norm_num)
  linarith


end Sphere.Proofs.M819Work
