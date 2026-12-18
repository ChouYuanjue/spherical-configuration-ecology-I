import SphereWork.M819.Analysis
import SphereWork.M819.Involution
import SphereWork.M819.LocalCritical
import SphereWork.M819.Perturb

noncomputable section
open Filter Metric Set Topology MeasureTheory
open scoped RealInnerProductSpace BigOperators

namespace Sphere.Proofs.M819Work
open Sphere Sphere.Tasks

set_option maxHeartbeats 2000000

/-- The scalar inner product of two slice coordinates. -/
def hpair (q : ℝ) (L : Vec 13 →ₗ[ℝ] Points 8) (i j : Fin 8) (p : Vec 13) : ℝ :=
  ⟪sliceMap q L p i, sliceMap q L p j⟫

lemma hpair_contDiff {q : ℝ} {L : Vec 13 →ₗ[ℝ] Points 8}
    (hq0 : 0 < q) (hq1 : q < 1) (hL : ∀ p, normalSlice (antiprism q) (L p))
    (i j : Fin 8) : ContDiff ℝ 2 (hpair q L i j) := by
  have hS := slice_contDiff q L hq0 hq1 hL
  have hi : ContDiff ℝ 2 (fun p : Vec 13 => sliceMap q L p i) := (contDiff_pi.mp hS) i
  have hj : ContDiff ℝ 2 (fun p : Vec 13 => sliceMap q L p j) := (contDiff_pi.mp hS) j
  exact hi.inner ℝ hj

/-- A small ball on which the slice coordinates have all pair inner products in
`[-1, 1/2]`. -/
lemma exists_ball_hpair_le_half {q : ℝ} {L : Vec 13 →ₗ[ℝ] Points 8}
    (hq0 : 0 < q) (hq1 : q < 1) (hL : ∀ p, normalSlice (antiprism q) (L p))
    (hinner0 : ∀ i j : Fin 8, i < j → ⟪antiprism q i, antiprism q j⟫ < 1 / 2) :
    ∃ R > 0, ∀ p : Vec 13, ‖p‖ ≤ R → ∀ i j : Fin 8, i < j →
      -1 ≤ hpair q L i j p ∧ hpair q L i j p ≤ 1 / 2 := by
  have hcont : ∀ i j : Fin 8, Continuous (hpair q L i j) :=
    fun i j => (hpair_contDiff hq0 hq1 hL i j).continuous
  have hpoint : ∀ i j : Fin 8, i < j →
      ∀ᶠ p in 𝓝 (0 : Vec 13), hpair q L i j p < 1 / 2 := by
    intro i j hij
    have hlt : hpair q L i j 0 < 1 / 2 := by
      simpa [hpair, sliceMap_zero] using hinner0 i j hij
    exact (hcont i j).continuousAt.eventually_lt continuousAt_const hlt
  have hev : ∀ᶠ p in 𝓝 (0 : Vec 13), ∀ i j : Fin 8, i < j → hpair q L i j p < 1 / 2 := by
    have h : ∀ᶠ p in 𝓝 (0 : Vec 13),
        ∀ x ∈ Finset.univ.filter (fun x : Fin 8 × Fin 8 => x.1 < x.2),
          hpair q L x.1 x.2 p < 1 / 2 := by
      rw [eventually_all_finset]
      intro x hx
      exact hpoint x.1 x.2 (Finset.mem_filter.mp hx).2
    refine h.mono ?_
    intro p hp i j hij
    exact hp (i, j) (by simp [hij])
  obtain ⟨R, hR, hRmem⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨R / 2, half_pos hR, fun p hp i j hij => ?_⟩
  have hpR : ‖p‖ < R := lt_of_le_of_lt hp (half_lt_self hR)
  have himem : p ∈ Metric.ball (0 : Vec 13) R := by
    simpa [Metric.mem_ball, dist_zero_right] using hpR
  have hlt := hRmem himem i j hij
  have hu : ‖sliceMap q L p i‖ = 1 := sliceMap_unit q L hq0 hq1 hL p i
  have hv : ‖sliceMap q L p j‖ = 1 := sliceMap_unit q L hq0 hq1 hL p j
  have hlow : -1 ≤ hpair q L i j p := by
    have h := abs_real_inner_le_norm (sliceMap q L p i) (sliceMap q L p j)
    rw [hu, hv, mul_one] at h
    exact (abs_le.mp h).1
  exact ⟨hlow, le_of_lt hlt⟩

/-- Formula for the second derivative of the slice energy along a line, in terms
of the scalar pair functions `hpair`. -/
private lemma iteratedDeriv_two_sliceEnergy_line {q : ℝ} {L : Vec 13 →ₗ[ℝ] Points 8}
    (hq0 : 0 < q) (hq1 : q < 1) (hL : ∀ p, normalSlice (antiprism q) (L p))
    {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) (p w : Vec 13) :
    iteratedDeriv 2 (fun u : ℝ => sliceEnergy q L F (p + u • w)) 0 =
      ∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j),
        (iteratedDeriv 2 F (hpair q L i j p) *
            (fderiv ℝ (hpair q L i j) p w) ^ 2 +
          deriv F (hpair q L i j p) *
            ((iteratedFDeriv ℝ 2 (hpair q L i j) p : (Fin 2 → Vec 13) → ℝ)
              (fun _ => w))) := by
  have hline : ∀ u : ℝ, p + u • w = p + u • w := fun _ => rfl
  have hterm_cd : ∀ i j : Fin 8,
      ContDiff ℝ 2 (fun u : ℝ => F (hpair q L i j (p + u • w))) := by
    intro i j
    have h1 : ContDiff ℝ 2 (hpair q L i j) := hpair_contDiff hq0 hq1 hL i j
    have h2 : ContDiff ℝ 2 (fun u : ℝ => p + u • w) := by fun_prop
    exact hF.comp (h1.comp h2)
  have hfun : (fun u : ℝ => sliceEnergy q L F (p + u • w)) =
      fun u : ℝ => ∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j),
        F (hpair q L i j (p + u • w)) := by
    funext u
    simp only [sliceEnergy, sliceMap, Energy, dot, hpair]
  rw [hfun]
  have hsum1 : iteratedDeriv 2
      (fun u : ℝ => ∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j),
        F (hpair q L i j (p + u • w))) 0 =
      ∑ i : Fin 8, iteratedDeriv 2
        (fun u : ℝ => ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j),
          F (hpair q L i j (p + u • w))) 0 := by
    apply iteratedDeriv_fun_sum
    intro i _
    apply ContDiff.contDiffAt
    apply ContDiff.sum
    intro j _
    exact hterm_cd i j
  rw [hsum1]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsum2 : iteratedDeriv 2
      (fun u : ℝ => ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j),
        F (hpair q L i j (p + u • w))) 0 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j),
        iteratedDeriv 2 (fun u : ℝ => F (hpair q L i j (p + u • w))) 0 := by
    apply iteratedDeriv_fun_sum
    intro j _
    exact ContDiff.contDiffAt (hterm_cd i j)
  rw [hsum2]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcdp : ContDiff ℝ 2 (hpair q L i j) := hpair_contDiff hq0 hq1 hL i j
  have hlinec : ContDiffAt ℝ 2 (fun u : ℝ => p + u • w) 0 := by fun_prop
  have hcomp_cd : ContDiffAt ℝ 2 (fun u : ℝ => hpair q L i j (p + u • w)) 0 :=
    hcdp.contDiffAt.comp 0 hlinec
  have hmain := iteratedDeriv_comp_two (g := F)
    (f := fun u : ℝ => hpair q L i j (p + u • w)) (x := 0) hF.contDiffAt hcomp_cd
  have hd1 : deriv (fun u : ℝ => hpair q L i j (p + u • w)) 0 =
      fderiv ℝ (hpair q L i j) p w := by
    have h := hasDerivAt_line (hcdp.differentiable (by norm_num)) p w 0
    simpa [zero_smul, add_zero] using h.deriv
  have hd2 : iteratedDeriv 2 (fun u : ℝ => hpair q L i j (p + u • w)) 0 =
      (iteratedFDeriv ℝ 2 (hpair q L i j) p : (Fin 2 → Vec 13) → ℝ) (fun _ => w) := by
    have h := iteratedDeriv_two_line_eq hcdp p w 0
    simpa [zero_smul, add_zero] using h
  have h0 : hpair q L i j (p + (0 : ℝ) • w) = hpair q L i j p := by simp
  simpa [Function.comp_def, hd1, hd2, h0] using hmain

/-- Uniform second-derivative bound for potentials `C²`-close to the reference
potential on `[-1, 1/2]`, on a fixed small ball in the slice coordinates. -/
lemma uniform_sliceEnergy_hessian_bound {q : ℝ} {L : Vec 13 →ₗ[ℝ] Points 8}
    (hq0 : 0 < q) (hq1 : q < 1) (hL : ∀ p, normalSlice (antiprism q) (L p))
    (T : Vec 13 →ₗ[ℝ] Vec 13) (hne : ∃ w : WmSub T, w ≠ 0)
    (hinner0 : ∀ i j : Fin 8, i < j → ⟪antiprism q i, antiprism q j⟫ < 1 / 2)
    {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) :
    ∃ R > 0, ∃ C > 0, ∀ (g : ℝ → ℝ), ContDiff ℝ 2 g → ∀ {δ : ℝ}, 0 ≤ δ →
      (∀ k : ℕ, k ≤ 2 → ∀ t ∈ Set.Icc (-1 : ℝ) (1 / 2),
        |iteratedDeriv k g t - iteratedDeriv k F t| < δ) →
      ∀ p : Vec 13, ‖p‖ ≤ R → ∀ w : WmSub T,
        |(iteratedFDeriv ℝ 2 (sliceEnergy q L g) p : (Fin 2 → Vec 13) → ℝ)
            (fun _ => (w : Vec 13)) -
          (iteratedFDeriv ℝ 2 (sliceEnergy q L F) p : (Fin 2 → Vec 13) → ℝ)
            (fun _ => (w : Vec 13))| ≤ C * δ * ‖(w : Vec 13)‖ ^ 2 := by
  obtain ⟨R, hRpos, hRinner⟩ := exists_ball_hpair_le_half hq0 hq1 hL hinner0
  -- The compact set of pairs (p, w) with ‖p‖ ≤ R and ‖w‖ = 1 in Wm.
  let W := WmSub T
  let K : Set (Vec 13 × W) := Metric.closedBall (0 : Vec 13) R ×ˢ Metric.sphere (0 : W) 1
  have hKcompact : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hWnonempty : (∃ w : W, w ≠ 0) := hne
  -- continuous bound function
  let D : Vec 13 × W → ℝ := fun z =>
    ∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j),
      ((fderiv ℝ (hpair q L i j) z.1 (z.2 : Vec 13)) ^ 2 +
        |(iteratedFDeriv ℝ 2 (hpair q L i j) z.1 : (Fin 2 → Vec 13) → ℝ)
          (fun _ => (z.2 : Vec 13))|)
  have hDcont : Continuous D := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    have hcd : ContDiff ℝ 2 (hpair q L i j) := hpair_contDiff hq0 hq1 hL i j
    have hf : Continuous fun z : Vec 13 × W =>
        fderiv ℝ (hpair q L i j) z.1 (z.2 : Vec 13) :=
      (hcd.continuous_fderiv (by norm_num)).comp continuous_fst |>.clm_apply
        (continuous_subtype_val.comp continuous_snd)
    exact (hf.pow 2).add ((continuous_iteratedFDeriv_two_diag (Φ := hpair q L i j) hcd).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)) |>.abs)
  have hKne : K.Nonempty := by
    obtain ⟨w, hw⟩ := hWnonempty
    have hwn : ‖(w : Vec 13)‖ ≠ 0 := norm_ne_zero_iff.mpr (fun h => hw (Subtype.ext h))
    have hmunit : (‖(w : Vec 13)‖⁻¹ : ℝ) • w ∈ Metric.sphere (0 : W) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]
      change ‖(‖(w : Vec 13)‖⁻¹ : ℝ) • (w : Vec 13)‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
      field_simp [hwn]
    exact ⟨(0, (‖(w : Vec 13)‖⁻¹ : ℝ) • w),
      ⟨by simp [Metric.mem_closedBall, hRpos.le], hmunit⟩⟩
  obtain ⟨M, hM⟩ := hKcompact.exists_bound_of_continuousOn
    (f := D) hDcont.continuousOn
  have hMnonneg : 0 ≤ M := by
    obtain ⟨z, hz⟩ := hKne
    have := hM z hz
    exact le_trans (norm_nonneg (D z)) this
  refine ⟨R, hRpos, M + 1, by linarith, ?_⟩
  intro g hg δ hδ hclose p hp w
  -- First prove the bound on the unit sphere in W, then scale.
  by_cases hw0 : w = 0
  · subst hw0
    have hmapzero : ∀ f : ℝ → ℝ, (iteratedFDeriv ℝ 2 (sliceEnergy q L f) p :
        (Fin 2 → Vec 13) → ℝ) (fun _ => (0 : Vec 13)) = 0 := by
      intro f
      change (iteratedFDeriv ℝ 2 (sliceEnergy q L f) p :
        ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Vec 13) ℝ) (0 : Fin 2 → Vec 13) = 0
      exact ContinuousMultilinearMap.map_zero _
    simp [hmapzero]
  · let r : ℝ := ‖(w : Vec 13)‖
    have hrpos : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm (norm_ne_zero_iff.mpr (by
      intro h
      apply hw0
      apply Subtype.ext
      simpa using h)))
    let u : W := (r⁻¹ : ℝ) • w
    have huvec : (u : Vec 13) = (r⁻¹ : ℝ) • (w : Vec 13) := rfl
    have hunorm : ‖(u : Vec 13)‖ = 1 := by
      have hwn : ‖(w : Vec 13)‖ ≠ 0 := norm_ne_zero_iff.mpr (by
        intro h
        apply hw0
        apply Subtype.ext
        simpa using h)
      change ‖(r⁻¹ : ℝ) • (w : Vec 13)‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
      change r⁻¹ * ‖(w : Vec 13)‖ = 1
      rw [show ‖(w : Vec 13)‖ = r from rfl]
      exact inv_mul_cancel₀ hrpos.ne'
    have huK : (p, u) ∈ K := by
      refine ⟨?_, ?_⟩
      · simpa [Metric.mem_closedBall, dist_zero_right] using hp
      · simpa [Metric.mem_sphere, dist_zero_right] using hunorm
    have hDbound : D (p, u) ≤ M := by
      have := hM (p, u) huK
      rw [Real.norm_eq_abs] at this
      exact (le_abs_self (D (p, u))).trans this
    -- the formula at unit u
    have hformula (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
        (hclose' : ∀ k : ℕ, k ≤ 2 → ∀ t ∈ Set.Icc (-1 : ℝ) (1 / 2),
          |iteratedDeriv k g t - iteratedDeriv k f t| < δ) :
        |(iteratedFDeriv ℝ 2 (sliceEnergy q L g) p : (Fin 2 → Vec 13) → ℝ)
              (fun _ => (u : Vec 13)) -
            (iteratedFDeriv ℝ 2 (sliceEnergy q L f) p : (Fin 2 → Vec 13) → ℝ)
              (fun _ => (u : Vec 13))| ≤ δ * D (p, u) := by
      have hg_cont := sliceEnergy_contDiff L hq0 hq1 hL hg
      have hf_cont := sliceEnergy_contDiff L hq0 hq1 hL hf
      have hSLg := iteratedDeriv_two_sliceEnergy_line hq0 hq1 hL hg p u
      have hSLf := iteratedDeriv_two_sliceEnergy_line hq0 hq1 hL hf p u
      rw [iteratedFDeriv_two_diag_eq_iteratedDeriv hg_cont p (u : Vec 13),
          iteratedFDeriv_two_diag_eq_iteratedDeriv hf_cont p (u : Vec 13), hSLg, hSLf]
      let A : Fin 8 → Fin 8 → ℝ := fun i j =>
        iteratedDeriv 2 g (hpair q L i j p) *
            (fderiv ℝ (hpair q L i j) p (u : Vec 13)) ^ 2 +
          deriv g (hpair q L i j p) *
            ((iteratedFDeriv ℝ 2 (hpair q L i j) p : (Fin 2 → Vec 13) → ℝ)
              (fun _ => (u : Vec 13)))
      let B : Fin 8 → Fin 8 → ℝ := fun i j =>
        iteratedDeriv 2 f (hpair q L i j p) *
            (fderiv ℝ (hpair q L i j) p (u : Vec 13)) ^ 2 +
          deriv f (hpair q L i j p) *
            ((iteratedFDeriv ℝ 2 (hpair q L i j) p : (Fin 2 → Vec 13) → ℝ)
              (fun _ => (u : Vec 13)))
      let E : Fin 8 → Fin 8 → ℝ := fun i j =>
        δ * ((fderiv ℝ (hpair q L i j) p (u : Vec 13)) ^ 2 +
          |(iteratedFDeriv ℝ 2 (hpair q L i j) p : (Fin 2 → Vec 13) → ℝ)
            (fun _ => (u : Vec 13))|)
      have hAB : ∀ i j : Fin 8, i < j → |A i j - B i j| ≤ E i j := by
        intro i j hij
        have hpball := hRinner p hp i j hij
        have hcl2 := hclose' 2 (by norm_num) (hpair q L i j p) hpball
        have hcl1 : |deriv g (hpair q L i j p) - deriv f (hpair q L i j p)| < δ := by
          have := hclose' 1 (by norm_num) (hpair q L i j p) hpball
          simpa [iteratedDeriv_one] using this
        have hΔ2 : |iteratedDeriv 2 g (hpair q L i j p) -
            iteratedDeriv 2 f (hpair q L i j p)| ≤ δ := le_of_lt hcl2
        have hΔ1 : |deriv g (hpair q L i j p) - deriv f (hpair q L i j p)| ≤ δ := le_of_lt hcl1
        set dh : ℝ := fderiv ℝ (hpair q L i j) p (u : Vec 13) with hdh
        set d2h : ℝ := (iteratedFDeriv ℝ 2 (hpair q L i j) p : (Fin 2 → Vec 13) → ℝ)
          (fun _ => (u : Vec 13)) with hd2h
        have hrew : A i j - B i j =
            (iteratedDeriv 2 g (hpair q L i j p) -
                iteratedDeriv 2 f (hpair q L i j p)) * dh ^ 2 +
              (deriv g (hpair q L i j p) - deriv f (hpair q L i j p)) * d2h := by
          simp only [A, B, ← hdh, ← hd2h]
          ring
        rw [hrew]
        calc |(iteratedDeriv 2 g (hpair q L i j p) -
                iteratedDeriv 2 f (hpair q L i j p)) * dh ^ 2 +
              (deriv g (hpair q L i j p) - deriv f (hpair q L i j p)) * d2h|
            ≤ |(iteratedDeriv 2 g (hpair q L i j p) -
                  iteratedDeriv 2 f (hpair q L i j p)) * dh ^ 2| +
                |(deriv g (hpair q L i j p) - deriv f (hpair q L i j p)) * d2h| :=
              abs_add_le _ _
          _ = |iteratedDeriv 2 g (hpair q L i j p) -
                  iteratedDeriv 2 f (hpair q L i j p)| * dh ^ 2 +
                |deriv g (hpair q L i j p) - deriv f (hpair q L i j p)| * |d2h| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg dh)]
          _ ≤ δ * dh ^ 2 + δ * |d2h| :=
              add_le_add (mul_le_mul_of_nonneg_right hΔ2 (sq_nonneg dh))
                (mul_le_mul_of_nonneg_right hΔ1 (abs_nonneg d2h))
          _ = E i j := by simp only [E, ← hdh, ← hd2h]; ring
      have hsum_sub : (∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j), A i j) -
          (∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j), B i j) =
          ∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j), (A i j - B i j) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
      rw [hsum_sub]
      have hsum_le : |∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j),
            (A i j - B i j)| ≤
          ∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j), E i j := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
        exact Finset.sum_le_sum fun j hj => hAB i j (Finset.mem_filter.mp hj).2
      have hEeq : (∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => i < j), E i j) =
          δ * D (p, u) := by
        simp only [E, D, Finset.mul_sum]
      exact hsum_le.trans_eq hEeq
    -- apply at g and F, then scale back
    have hFu : |(iteratedFDeriv ℝ 2 (sliceEnergy q L g) p : (Fin 2 → Vec 13) → ℝ)
          (fun _ => (u : Vec 13)) -
        (iteratedFDeriv ℝ 2 (sliceEnergy q L F) p : (Fin 2 → Vec 13) → ℝ)
          (fun _ => (u : Vec 13))| ≤ δ * M := by
      have h1 := hformula F hF hclose
      have h2 : δ * D (p, u) ≤ δ * M := mul_le_mul_of_nonneg_left hDbound hδ
      exact h1.trans h2
    have hscale (f : ℝ → ℝ) : (iteratedFDeriv ℝ 2 (sliceEnergy q L f) p :
        (Fin 2 → Vec 13) → ℝ) (fun _ => (w : Vec 13)) =
        r ^ 2 * (iteratedFDeriv ℝ 2 (sliceEnergy q L f) p : (Fin 2 → Vec 13) → ℝ)
          (fun _ => (u : Vec 13)) := by
      have hwu : r • (u : Vec 13) = (w : Vec 13) := by
        change r • ((r⁻¹ : ℝ) • (w : Vec 13)) = (w : Vec 13)
        rw [smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul]
      have h := iteratedFDeriv_two_diag_smul (sliceEnergy q L f) p (u : Vec 13) r
      simpa [hwu] using h
    rw [hscale g, hscale F, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg r)]
    have hle : r ^ 2 * |(iteratedFDeriv ℝ 2 (sliceEnergy q L g) p :
          (Fin 2 → Vec 13) → ℝ) (fun _ => (u : Vec 13)) -
        (iteratedFDeriv ℝ 2 (sliceEnergy q L F) p : (Fin 2 → Vec 13) → ℝ)
          (fun _ => (u : Vec 13))| ≤ r ^ 2 * (δ * M) :=
      mul_le_mul_of_nonneg_left hFu (sq_nonneg r)
    have hrw : r ^ 2 = ‖(w : Vec 13)‖ ^ 2 := rfl
    have hMnonneg' : 0 ≤ M := hMnonneg
    calc r ^ 2 * |(iteratedFDeriv ℝ 2 (sliceEnergy q L g) p :
            (Fin 2 → Vec 13) → ℝ) (fun _ => (u : Vec 13)) -
          (iteratedFDeriv ℝ 2 (sliceEnergy q L F) p : (Fin 2 → Vec 13) → ℝ)
            (fun _ => (u : Vec 13))|
        ≤ r ^ 2 * (δ * M) := hle
      _ ≤ (M + 1) * δ * ‖(w : Vec 13)‖ ^ 2 := by
          rw [← hrw]
          nlinarith [hδ, hMnonneg', sq_nonneg r]

end Sphere.Proofs.M819Work
