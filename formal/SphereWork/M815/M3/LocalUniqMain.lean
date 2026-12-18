import SphereWork.M815.M3.MomentReg
import SphereWork.M815.M3.ExcludePerms
import SphereWork.M815.M1.Limit

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Real Classical Filter
open Sphere Sphere.Tasks
open Sphere.Work.M815

namespace Sphere.Work.M815.M3

/-! ## The inverse chart as an open partial homeomorphism -/

noncomputable def chartHomeo : OpenPartialHomeomorph V6 MC :=
  (contDiffAt_G.hasStrictFDerivAt hasFDerivAt_G (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).toOpenPartialHomeomorph G

lemma chartInv_eq_homeo : chartInv = chartHomeo.symm := by
  unfold chartInv chartHomeo
  rw [ContDiffAt.localInverse]
  rw [HasStrictFDerivAt.localInverse_def]

lemma chartHomeo_target_open : IsOpen chartHomeo.target := chartHomeo.open_target

lemma zero_mem_chartHomeo_target : (0 : MC) ∈ chartHomeo.target := by
  have h := (contDiffAt_G.hasStrictFDerivAt hasFDerivAt_G
    (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).image_mem_toOpenPartialHomeomorph_target
  rwa [G_rawP] at h

lemma rawP_mem_chartHomeo_source : rawP ∈ chartHomeo.source := by
  have h := (contDiffAt_G.hasStrictFDerivAt hasFDerivAt_G
    (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).mem_toOpenPartialHomeomorph_source
  exact h

lemma chartHomeo_right {z : MC} (hz : z ∈ chartHomeo.target) :
    G (chartInv z) = z := by
  rw [chartInv_eq_homeo]
  exact chartHomeo.right_inv hz

lemma chartHomeo_left {r : V6} (hr : r ∈ chartHomeo.source) :
    chartInv (G r) = r := by
  rw [chartInv_eq_homeo]
  exact chartHomeo.left_inv hr

lemma source_nhds : chartHomeo.source ∈ 𝓝 rawP :=
  chartHomeo.open_source.mem_nhds rawP_mem_chartHomeo_source

lemma target_nhds : chartHomeo.target ∈ 𝓝 (0 : MC) :=
  chartHomeo.open_target.mem_nhds zero_mem_chartHomeo_target

/-! ## Domain of the canonical configuration and the moment penalty identity -/

lemma canon_dom {r : V6} (hcfg : Configuration (canon r)) :
    0 < 1 - r 0 ^ 2 - r 1 ^ 2 ∧ 0 < 1 - r 2 ^ 2 - r 3 ^ 2 ∧
      0 < 1 - r 4 ^ 2 - r 5 ^ 2 := by
  have eq_of_nonpos : ∀ x y : ℝ, 1 - x ^ 2 - y ^ 2 ≤ 0 → pairPoint x y = pairBack x y := by
    intro x y hle
    have hz : Real.sqrt (1 - x ^ 2 - y ^ 2) = 0 := Real.sqrt_eq_zero_of_nonpos hle
    simp only [pairPoint, pairBack, hz, neg_zero]
  refine ⟨?_, ?_, ?_⟩
  · by_contra hle
    push Not at hle
    have heq := eq_of_nonpos (r 0) (r 1) hle
    have hne : canon r 1 ≠ canon r 2 := fun h => by
      have := hcfg.1 h; norm_num at this
    exact hne (by rw [canon_one, canon_two]; exact heq)
  · by_contra hle
    push Not at hle
    have heq := eq_of_nonpos (r 2) (r 3) hle
    have hne : canon r 3 ≠ canon r 4 := fun h => by
      have := hcfg.1 h; norm_num at this
    exact hne (by rw [canon_three, canon_four]; exact heq)
  · by_contra hle
    push Not at hle
    have heq := eq_of_nonpos (r 4) (r 5) hle
    have hne : canon r 5 ≠ canon r 6 := fun h => by
      have := hcfg.1 h; norm_num at this
    exact hne (by rw [canon_five, canon_six]; exact heq)

lemma canon_mirrorCount {r : V6} (hcfg : Configuration (canon r)) :
    mirrorCount (canon r) 1 := by
  refine ⟨mirrorNormal, ⟨glue_mirrorNormal_norm, ?_⟩, ?_⟩
  · unfold Preserves
    ext x
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨stdPair i, (refl_canon r i).symm⟩
    · rintro ⟨i, rfl⟩
      refine ⟨canon r (stdPair i), ⟨stdPair i, rfl⟩, ?_⟩
      rw [refl_canon, stdPair_invol]
  · have hfixset : fixed (canon r) mirrorNormal =
        canon r '' {i : Fin 7 | stdPair i = i} := by
      ext x
      constructor
      · rintro ⟨⟨i, rfl⟩, hx⟩
        refine ⟨i, ?_, rfl⟩
        apply hcfg.1
        rw [refl_canon] at hx
        exact hx
      · rintro ⟨i, hi, rfl⟩
        refine ⟨⟨i, rfl⟩, ?_⟩
        rw [refl_canon, hi]
    have hset : {i : Fin 7 | stdPair i = i} = {0} := by
      ext i
      fin_cases i <;> simp [stdPair_zero, stdPair_one, stdPair_two, stdPair_three,
        stdPair_four, stdPair_five, stdPair_six]
    rw [hfixset, Set.ncard_image_of_injective _ hcfg.1, hset, Set.ncard_singleton]

lemma penaltyCanon_eq_momentPenalty {f : ℝ → ℝ} {k : ℕ} {c : ℝ} {w lam : Fin k → ℝ}
    (hfeq : ∀ t : ℝ, t < 1 → f t = extF c w lam t)
    {r : V6} (hcfg : Configuration (canon r)) (hleft : chartInv (G r) = r) (a b : ℝ) :
    penaltyCanon f a b r =
      momentPenalty (Dvec a b) 0 zeroT (Pz (extF c w lam)) (G r) := by
  have hdom := canon_dom hcfg
  rw [penaltyCanon_eq f a b r (by linarith [hdom.1]) (by linarith [hdom.2.1])
    (by linarith [hdom.2.2])]
  unfold momentPenalty Pz zeroT
  rw [hleft, ← energy_eq_extF hfeq hcfg]
  simp only [Dvec, G, mcEquiv_apply, mcFun, Fin.sum_univ_five,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.reduceFinMk,
    Fin.reduceEq, ite_true, ite_false, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    mul_zero, zero_div, add_zero, zero_add]
  ring

lemma pairBound_of_dom {r : V6}
    (h : 0 < 1 - r 0 ^ 2 - r 1 ^ 2 ∧ 0 < 1 - r 2 ^ 2 - r 3 ^ 2 ∧
      0 < 1 - r 4 ^ 2 - r 5 ^ 2) : PairBound r := by
  refine ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩

lemma eventually_dom_nhds {r : V6} (hdom : 0 < 1 - r 0 ^ 2 - r 1 ^ 2 ∧
    0 < 1 - r 2 ^ 2 - r 3 ^ 2 ∧ 0 < 1 - r 4 ^ 2 - r 5 ^ 2) :
    ∀ᶠ r' in 𝓝 r, 0 < 1 - r' 0 ^ 2 - r' 1 ^ 2 ∧ 0 < 1 - r' 2 ^ 2 - r' 3 ^ 2 ∧
      0 < 1 - r' 4 ^ 2 - r' 5 ^ 2 := by
  have hc0 : Continuous (fun r' : V6 => 1 - r' 0 ^ 2 - r' 1 ^ 2) := by fun_prop
  have hc1 : Continuous (fun r' : V6 => 1 - r' 2 ^ 2 - r' 3 ^ 2) := by fun_prop
  have hc2 : Continuous (fun r' : V6 => 1 - r' 4 ^ 2 - r' 5 ^ 2) := by fun_prop
  filter_upwards [hc0.continuousAt.tendsto.eventually (Ioi_mem_nhds hdom.1),
    hc1.continuousAt.tendsto.eventually (Ioi_mem_nhds hdom.2.1),
    hc2.continuousAt.tendsto.eventually (Ioi_mem_nhds hdom.2.2)] with r' h0 h1 h2
  exact ⟨h0, h1, h2⟩

lemma eventually_config_canon_nhds {r : V6} (hcfg : Configuration (canon r)) :
    ∀ᶠ r' in 𝓝 r, Configuration (canon r') := by
  have hdom := canon_dom hcfg
  have hev_dom := eventually_dom_nhds hdom
  have hev_inj : ∀ᶠ r' in 𝓝 r, ∀ i j : Fin 7, i ≠ j → canon r' i ≠ canon r' j := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    by_cases hij : i = j
    · subst hij
      exact Eventually.of_forall fun r' h => (h rfl).elim
    · have hi : Continuous (fun r' : V6 => canon r' i) :=
        (continuous_apply i).comp continuous_canon
      have hj : Continuous (fun r' : V6 => canon r' j) :=
        (continuous_apply j).comp continuous_canon
      have hcont : Continuous (fun r' : V6 => canon r' i - canon r' j) := hi.sub hj
      have hne : canon r i - canon r j ≠ 0 :=
        sub_ne_zero.mpr (fun h => hij (hcfg.1 h))
      filter_upwards [hcont.continuousAt.eventually_ne hne] with r' hr'
      intro _ h
      exact hr' (sub_eq_zero.mpr h)
  filter_upwards [hev_dom, hev_inj] with r' hdom' hinj
  refine ⟨fun i j h => ?_, fun i => ?_⟩
  · by_contra hne
    exact hinj i j hne h
  · exact canon_unit (pairBound_of_dom hdom') i

lemma isLocalMin_momentPenalty_of_restrictedMin {f : ℝ → ℝ} {k : ℕ} {c : ℝ}
    {w lam : Fin k → ℝ} (hfeq : ∀ t : ℝ, t < 1 → f t = extF c w lam t)
    {a b : ℝ} {r : V6} (hcfg : Configuration (canon r))
    (hsrc : r ∈ chartHomeo.source)
    (hmin : ∀ Y : Points 7, Configuration Y → mirrorCount Y 1 →
      mirrorPenalty f a b (canon r) ≤ mirrorPenalty f a b Y) :
    IsLocalMin (momentPenalty (Dvec a b) 0 zeroT (Pz (extF c w lam))) (G r) := by
  have hzmem : G r ∈ chartHomeo.target := chartHomeo.map_source hsrc
  have hzcont : ContinuousAt chartInv (G r) := by
    rw [chartInv_eq_homeo]
    exact chartHomeo.continuousAt_symm hzmem
  have hleft0 : chartInv (G r) = r := chartHomeo_left hsrc
  have hsrc_nhds : chartHomeo.source ∈ 𝓝 (chartInv (G r)) := by
    rw [hleft0]; exact chartHomeo.open_source.mem_nhds hsrc
  have hcfg_ev : ∀ᶠ y in 𝓝 (chartInv (G r)), Configuration (canon y) := by
    rw [hleft0]; exact eventually_config_canon_nhds hcfg
  have hev_left : ∀ᶠ z' in 𝓝 (G r),
      chartInv z' ∈ chartHomeo.source ∧ Configuration (canon (chartInv z')) := by
    filter_upwards [hzcont.tendsto.eventually hsrc_nhds,
      hzcont.tendsto.eventually hcfg_ev] with z' h1 h2
    exact ⟨h1, h2⟩
  have htarget_nhds : chartHomeo.target ∈ 𝓝 (G r) :=
    chartHomeo.open_target.mem_nhds hzmem
  filter_upwards [hev_left, htarget_nhds] with z' hleftz hzt
  obtain ⟨hsrc', hcfg'⟩ := hleftz
  have hright : G (chartInv z') = z' := chartHomeo_right hzt
  have hEq := penaltyCanon_eq_momentPenalty (f := f) (c := c) (w := w) (lam := lam)
    hfeq hcfg (chartHomeo_left hsrc) a b
  have hEq' : penaltyCanon f a b (chartInv z') =
      momentPenalty (Dvec a b) 0 zeroT (Pz (extF c w lam)) z' := by
    have h := penaltyCanon_eq_momentPenalty (f := f) (c := c) (w := w) (lam := lam)
      hfeq hcfg' (chartHomeo_left hsrc') a b
    rwa [hright] at h
  have hle := hmin (canon (chartInv z')) hcfg' (canon_mirrorCount hcfg')
  change momentPenalty (Dvec a b) 0 zeroT (Pz (extF c w lam)) (G r) ≤
    momentPenalty (Dvec a b) 0 zeroT (Pz (extF c w lam)) z'
  rw [← hEq, ← hEq']
  exact hle

lemma flipY_invol (p : E) : flipY (flipY p) = p := by
  apply V811.ext3 <;> simp [flipY, V811.xyz_apply0, V811.xyz_apply1, V811.xyz_apply2]

lemma flipY_injective : Function.Injective (flipY : E → E) :=
  Function.Involutive.injective flipY_invol

lemma norm_flipY (p : E) : ‖flipY p‖ = ‖p‖ := by
  have h : ‖flipY p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [V811.norm_sq_coord, V811.norm_sq_coord]
    simp [flipY, V811.xyz_apply0, V811.xyz_apply1, V811.xyz_apply2]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

lemma config_canon_T {r : V6} (hcfg : Configuration (canon r)) :
    Configuration (canon (T r)) := by
  refine ⟨fun i j h => ?_, fun i => ?_⟩
  · rw [canon_T, canon_T] at h
    have h' := flipY_injective h
    have h'' := hcfg.1 h'
    have := congrArg pairSwap h''
    simpa [pairSwap_invol] using this
  · rw [canon_T, norm_flipY]
    exact hcfg.2 _

lemma continuous_T : Continuous T := by
  rw [continuous_pi_iff]
  intro i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
    simp only [T_apply0, T_apply1, T_apply2, T_apply3, T_apply4, T_apply5] <;> fun_prop

lemma tendsto_rawP_of_G_tendsto_zero {r : ℕ → V6}
    (hsrc : ∀ᶠ n in atTop, r n ∈ chartHomeo.source)
    (hz : Tendsto (fun n => G (r n)) atTop (𝓝 0)) :
    Tendsto r atTop (𝓝 rawP) := by
  have hcont : ContinuousAt chartInv 0 := by
    rw [chartInv_eq_homeo]
    exact chartHomeo.continuousAt_symm zero_mem_chartHomeo_target
  have hcomp : Tendsto (fun n => chartInv (G (r n))) atTop (𝓝 rawP) := by
    have h := hcont.tendsto.comp hz
    rw [chartInv_zero] at h
    exact h
  refine hcomp.congr' ?_
  filter_upwards [hsrc] with n hn
  exact chartHomeo_left hn

/-- Item (3): local uniqueness of restricted minimizers near the reference
point implies preservation of the second reflection, i.e. `T r = r`. -/
theorem local_unique_second_mirror (hM811 : M811) (hM814 : M814)
    (hM513 : M513) (hM514 : M514)
    {f : ℝ → ℝ} (hf : ∃ k, FiniteSpectrum f k)
    {a b : ℕ → ℝ} (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop)
    (hapos : ∀ n, 0 < a n) (hbpos : ∀ n, 0 < b n)
    {r : ℕ → V6}
    (hcfg : ∀ n, Configuration (canon (r n)))
    (hmin : ∀ n, ∀ Y : Points 7, Configuration Y → mirrorCount Y 1 →
      mirrorPenalty f (a n) (b n) (canon (r n)) ≤ mirrorPenalty f (a n) (b n) Y)
    (hsrc : ∀ n, r n ∈ chartHomeo.source)
    (hTsrc : ∀ n, T (r n) ∈ chartHomeo.source)
    (hz : Tendsto (fun n => G (r n)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, T (r n) = r n := by
  obtain ⟨k, hkSpec⟩ := hf
  obtain ⟨hk, w, lam, c, hpos, hfeq⟩ := finiteSpectrum_exists hkSpec
  have hw : ∀ j, 0 < w j := fun j => (hpos j).1
  have hlam : ∀ j, 0 < lam j := fun j => (hpos j).2
  let F := extF c w lam
  have hr_tend : Tendsto r atTop (𝓝 rawP) :=
    tendsto_rawP_of_G_tendsto_zero (Filter.Eventually.of_forall hsrc) hz
  have hT_tend : Tendsto (fun n => T (r n)) atTop (𝓝 rawP) := by
    have h : Tendsto (fun n => T (r n)) atTop (𝓝 (T rawP)) :=
      continuous_T.continuousAt.tendsto.comp hr_tend
    rwa [T_rawP] at h
  have hGT_zero : Tendsto (fun n => G (T (r n))) atTop (𝓝 0) := by
    have hGcont : ContinuousAt G rawP := contDiffAt_G.continuousAt
    have h := hGcont.tendsto.comp hT_tend
    rwa [G_rawP] at h
  have hmr := momentReg_m815 hM814 hk c w lam hw hlam ha hb hapos hbpos
  have hstat : ∀ n,
      fderiv ℝ (momentPenalty (Dvec (a n) (b n)) (bseq a b n) zeroT (Pz F)) (G (r n)) = 0 ∧
      fderiv ℝ (momentPenalty (Dvec (a n) (b n)) (bseq a b n) zeroT (Pz F))
        (G (T (r n))) = 0 := by
    intro n
    have hfun : momentPenalty (Dvec (a n) (b n)) (bseq a b n) zeroT (Pz F) =
        momentPenalty (Dvec (a n) (b n)) 0 zeroT (Pz F) := by
      funext z
      simp [momentPenalty, zeroT]
    constructor
    · rw [hfun]
      have hloc := isLocalMin_momentPenalty_of_restrictedMin hfeq (hcfg n) (hsrc n) (hmin n)
      exact hloc.fderiv_eq_zero
    · rw [hfun]
      have hdom := canon_dom (hcfg n)
      have hpenT : mirrorPenalty f (a n) (b n) (canon (T (r n))) =
          mirrorPenalty f (a n) (b n) (canon (r n)) :=
        penaltyCanon_T f (a n) (b n) (r n) (by linarith [hdom.1])
          (by linarith [hdom.2.1]) (by linarith [hdom.2.2])
      have hminT : ∀ Y : Points 7, Configuration Y → mirrorCount Y 1 →
          mirrorPenalty f (a n) (b n) (canon (T (r n))) ≤ mirrorPenalty f (a n) (b n) Y := by
        intro Y hYc hYm
        rw [hpenT]
        exact hmin n Y hYc hYm
      have hloc := isLocalMin_momentPenalty_of_restrictedMin hfeq
        (config_canon_T (hcfg n)) (hTsrc n) hminT
      exact hloc.fderiv_eq_zero
  have h514 := hM514 5 0 1 0
    (fun n => Dvec (a n) (b n)) (bseq a b) zeroT (fun _ => Pz F) (Pz F) hmr
    (fun n => G (r n)) (fun n => G (T (r n))) hz hGT_zero hstat
  filter_upwards [h514] with n hn
  have hxeq : G (r n) = G (T (r n)) := hn.1
  calc T (r n) = chartInv (G (T (r n))) := (chartHomeo_left (hTsrc n)).symm
    _ = chartInv (G (r n)) := by rw [hxeq]
    _ = r n := chartHomeo_left (hsrc n)

end Sphere.Work.M815.M3
