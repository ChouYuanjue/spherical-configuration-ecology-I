import SphereTasks.Part1B
import SphereTasks.Part2
import SphereTasks.Part5
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators Topology
open MeasureTheory

namespace M561Aux

private abbrev Idx := Fin 8 × Fin 3

private noncomputable def eb (p : Idx) : Points 8 :=
  fun i => if i = p.1 then WithLp.toLp 2 (fun c : Fin 3 => if c = p.2 then (1 : ℝ) else 0) else 0

private noncomputable def coord (p : Idx) (u : Points 8) : ℝ :=
  (u p.1).ofLp p.2

private lemma coord_apply_eb (p q : Idx) :
    coord p (eb q) = if p = q then 1 else 0 := by
  by_cases hpq : p = q
  · subst hpq
    simp [coord, eb]
  · rcases p with ⟨i, c⟩
    rcases q with ⟨j, d⟩
    have hne : i ≠ j ∨ c ≠ d := by
      by_contra h
      push Not at h
      exact hpq (Prod.ext h.1 h.2)
    rcases hne with hij | hcd
    · simp [coord, eb, hij, hpq]
    · by_cases hij : i = j
      · subst hij
        simp [coord, eb, hcd, hpq]
      · simp [coord, eb, hij, hpq]

private lemma coord_decomp (u : Points 8) : u = ∑ p : Idx, coord p u • eb p := by
  ext i c
  have hsum_eval : ∀ (f : Idx → Points 8), (∑ p : Idx, f p) i c = ∑ p : Idx, f p i c := by
    intro f
    have : ∀ s : Finset Idx, (∑ p ∈ s, f p) i c = ∑ p ∈ s, f p i c := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha _ => simp [Finset.sum_insert ha]
    exact this Finset.univ
  rw [hsum_eval]
  have hterm (p : Idx) : (coord p u • eb p) i c = if p = (i, c) then (u i).ofLp c else 0 := by
    by_cases hp : p = (i, c)
    · subst hp
      simp [coord, eb]
    · rcases p with ⟨j, d⟩
      by_cases hji : i = j
      · subst hji
        have hdc : d ≠ c := fun h => hp (Prod.ext rfl h)
        simp [coord, eb, hdc.symm, hp]
      · simp [coord, eb, hji, hp]
  simp_rw [hterm]
  simp

private lemma abs_coord_le (p : Idx) (u : Points 8) : |coord p u| ≤ ‖u‖ := by
  have h1 : |coord p u| ≤ ‖u p.1‖ := by
    change ‖(u p.1).ofLp p.2‖ ≤ ‖u p.1‖
    exact PiLp.norm_apply_le (u p.1) p.2
  exact h1.trans (norm_le_pi_norm u p.1)

private lemma eb_norm_le (p : Idx) : ‖eb p‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  by_cases hi : i = p.1
  · subst hi
    simp only [eb, ↓reduceIte]
    have hsq : ‖WithLp.toLp 2 (fun c : Fin 3 => if c = p.2 then (1 : ℝ) else 0)‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp
    have hn : ‖WithLp.toLp 2 (fun c : Fin 3 => if c = p.2 then (1 : ℝ) else 0)‖ = 1 := by
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun c : Fin 3 => if c = p.2 then (1 : ℝ) else 0))]
    exact hn.le
  · simp [eb, hi]

private lemma ae_mem_Ioc {μ : Measure ℝ} {ε : ℝ} (hsm : smallMeasure μ ε) :
    ∀ᵐ s ∂μ, s ∈ Set.Ioc 0 ε := by
  rw [ae_iff]
  refine measure_mono_null (fun s hs => ?_) (measure_union_null hsm.1.2.1 hsm.2)
  change ¬ (0 < s ∧ s ≤ ε) at hs
  by_cases h0 : s ≤ 0
  · exact Set.mem_union_left _ h0
  · exact Set.mem_union_right _ (lt_of_not_ge fun hle => hs ⟨lt_of_not_ge h0, hle⟩)

private lemma finite_of_posMeasure {μ : Measure ℝ} (hpos : PosMeasure μ) :
    IsFiniteMeasure μ := by
  have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) μ := by
    simpa [expPot] using hpos.2.2 0 (by norm_num)
  exact (integrable_const_iff.mp h1).resolve_left one_ne_zero

private lemma integrable_of_continuous {μ : Measure ℝ} [IsFiniteMeasure μ]
    {ε : ℝ} (_hε : 0 < ε) (hae : ∀ᵐ s ∂μ, s ∈ Set.Ioc 0 ε)
    {g : ℝ → ℝ} (hg : Continuous g) : Integrable g μ := by
  have hK : IsCompact (Set.Icc (0 : ℝ) ε) := isCompact_Icc
  obtain ⟨M, hM⟩ := hK.bddAbove_image (continuous_norm.comp hg).continuousOn
  exact (integrable_const (max M 0)).mono hg.aestronglyMeasurable
    (hae.mono fun s hs => by
      have h1 : ‖g s‖ ≤ M := hM ⟨s, Set.Ioc_subset_Icc_self hs, rfl⟩
      exact h1.trans (le_trans (le_max_left M 0) (le_abs_self _)))

private lemma integrable_sum_of_mem {α : Type*} (s : Finset α) {μ : Measure ℝ}
    {f : α → ℝ → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma part1 (hM202 : M202) :
    ∀ (μ : Measure ℝ) (ε : ℝ), 0 < ε → smallMeasure μ ε → ∀ j : ℕ,
      0 < atomMoment μ j ∧ atomMoment μ (j + 1) ≤ ε * atomMoment μ j / (j + 1 : ℝ) := by
  intro μ ε hε hsm j
  have hpos := hsm.1
  have : IsFiniteMeasure μ := finite_of_posMeasure hpos
  have hae : ∀ᵐ s ∂μ, s ∈ Set.Ioc 0 ε := ae_mem_Ioc hsm
  obtain ⟨_, heq, hgt⟩ := hM202 μ hpos j 0 zero_lt_one
  have hint_pos : 0 < ∫ s, s ^ j ∂μ := by
    simpa [expPot] using heq.symm.trans_gt hgt
  have hj_pos : 0 < atomMoment μ j := by
    unfold atomMoment
    exact div_pos hint_pos (Nat.cast_pos.mpr (Nat.factorial_pos j))
  refine ⟨hj_pos, ?_⟩
  have hint_j1 : Integrable (fun s : ℝ => s ^ (j + 1)) μ :=
    integrable_of_continuous hε hae (continuous_pow (j + 1))
  have hint_j : Integrable (fun s : ℝ => ε * s ^ j) μ :=
    integrable_of_continuous hε hae (continuous_const.mul (continuous_pow j))
  have hmono : ∫ s, s ^ (j + 1) ∂μ ≤ ε * ∫ s, s ^ j ∂μ := by
    have hle : ∀ᵐ s ∂μ, s ^ (j + 1) ≤ ε * s ^ j := hae.mono fun s hs => by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right hs.2 (pow_nonneg hs.1.le j)
    calc
      ∫ s, s ^ (j + 1) ∂μ ≤ ∫ s, ε * s ^ j ∂μ := integral_mono_ae hint_j1 hint_j hle
      _ = ε * ∫ s, s ^ j ∂μ := integral_const_mul ε (fun s => s ^ j)
  have hfac_pos : (0 : ℝ) < ((j + 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (j + 1))
  have hfac : ((j + 1).factorial : ℝ) = (j + 1 : ℝ) * (j.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  calc
    atomMoment μ (j + 1) = (∫ s, s ^ (j + 1) ∂μ) / ((j + 1).factorial : ℝ) := rfl
    _ ≤ (ε * ∫ s, s ^ j ∂μ) / ((j + 1).factorial : ℝ) :=
      div_le_div_of_nonneg_right hmono hfac_pos.le
    _ = ε * atomMoment μ j / (j + 1 : ℝ) := by
      unfold atomMoment
      rw [hfac]
      have hf0 : (j.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos j)).ne'
      have hj10 : (j + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hf0, hj10]

private lemma softRemainder_eq {μ : Measure ℝ} {ε : ℝ} (hε : 0 < ε) (hsm : smallMeasure μ ε)
    (Y : Points 8) :
    softRemainder μ Y =
      ∫ s, (atomMoment μ 4)⁻¹ * expTailEnergy (n := 8) 4 s Y ∂μ := by
  have : IsFiniteMeasure μ := finite_of_posMeasure hsm.1
  have hae : ∀ᵐ s ∂μ, s ∈ Set.Ioc 0 ε := ae_mem_Ioc hsm
  have hint_pair (i k : Fin 8) : Integrable (fun s : ℝ => expPot s ⟪Y i, Y k⟫) μ :=
    integrable_of_continuous hε hae
      (Real.continuous_exp.comp (continuous_id.mul continuous_const))
  have hE : Energy (dot (Laplace μ)) Y = ∫ s, Energy (dot (expPot s)) Y ∂μ := by
    simp only [Energy, dot, Laplace]
    have hinner (i : Fin 8) :
        (∑ k ∈ Finset.univ.filter (fun k => i < k), ∫ s, expPot s ⟪Y i, Y k⟫ ∂μ) =
          ∫ s, ∑ k ∈ Finset.univ.filter (fun k => i < k), expPot s ⟪Y i, Y k⟫ ∂μ :=
      (integral_finsetSum _ fun k _ => hint_pair i k).symm
    simp_rw [hinner]
    refine (integral_finsetSum Finset.univ fun i _ => ?_).symm
    exact integrable_sum_of_mem _ fun k _ => hint_pair i k
  have hint_mom (j : ℕ) : Integrable (fun s : ℝ => s ^ j / (j.factorial : ℝ) * moment Y j) μ :=
    integrable_of_continuous hε hae (((continuous_pow j).div_const _).mul continuous_const)
  have hM : (∑ j ∈ Finset.range 5, atomMoment μ j * moment Y j) =
      ∫ s, ∑ j ∈ Finset.range 5, s ^ j / (j.factorial : ℝ) * moment Y j ∂μ := by
    have hterm (j : ℕ) :
        atomMoment μ j * moment Y j = ∫ s, s ^ j / (j.factorial : ℝ) * moment Y j ∂μ := by
      unfold atomMoment
      have h1 : (∫ s, s ^ j ∂μ) / (j.factorial : ℝ) * moment Y j =
          (moment Y j / (j.factorial : ℝ)) * ∫ s, s ^ j ∂μ := by ring
      rw [h1, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun s => by ring)
    simp_rw [hterm]
    exact (integral_finsetSum _ fun j _ => hint_mom j).symm
  have hint_E : Integrable (fun s : ℝ => Energy (dot (expPot s)) Y) μ :=
    integrable_sum_of_mem _ fun i _ => integrable_sum_of_mem _ fun k _ => hint_pair i k
  have hint_M : Integrable (fun s : ℝ => ∑ j ∈ Finset.range 5, s ^ j / (j.factorial : ℝ) * moment Y j) μ :=
    integrable_sum_of_mem _ fun j _ => hint_mom j
  have hsub :
      Energy (dot (Laplace μ)) Y - ∑ j ∈ Finset.range 5, atomMoment μ j * moment Y j =
        ∫ s, expTailEnergy (n := 8) 4 s Y ∂μ := by
    rw [hE, hM, ← integral_sub hint_E hint_M]
    rfl
  unfold softRemainder
  rw [hsub, div_eq_inv_mul, ← integral_const_mul]

private lemma contDiff_pairInner (i k : Fin 8) :
    ContDiff ℝ ⊤ (fun p : ℝ × Points 8 => ⟪p.2 i, p.2 k⟫) := by
  have hcoord (idx : Fin 8) (c : Fin 3) :
      ContDiff ℝ ⊤ (fun p : ℝ × Points 8 => (p.2 idx).ofLp c) := by
    let L : (ℝ × Points 8) →L[ℝ] ℝ :=
      (EuclideanSpace.proj c).comp
        ((ContinuousLinearMap.proj idx).comp (ContinuousLinearMap.snd ℝ ℝ (Points 8)))
    exact L.contDiff
  have hsum : (fun p : ℝ × Points 8 => ⟪p.2 i, p.2 k⟫) =
      fun p => ∑ c : Fin 3, (p.2 i).ofLp c * (p.2 k).ofLp c := by
    ext p
    rw [PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [hsum]
  exact ContDiff.sum fun c _ => (hcoord i c).mul (hcoord k c)

private lemma contDiff_expTailEnergy4 :
    ContDiff ℝ ⊤ (fun p : ℝ × Points 8 => expTailEnergy (n := 8) 4 p.1 p.2) := by
  have hE : ContDiff ℝ ⊤ (fun p : ℝ × Points 8 => Energy (dot (expPot p.1)) p.2) := by
    simp only [Energy, dot, expPot]
    exact ContDiff.sum fun i _ => ContDiff.sum fun k _ =>
      (contDiff_fst.mul (contDiff_pairInner i k)).exp
  have hM : ContDiff ℝ ⊤
      (fun p : ℝ × Points 8 => ∑ j ∈ Finset.range 5, p.1 ^ j / (j.factorial : ℝ) * moment p.2 j) := by
    refine ContDiff.sum fun j _ => ?_
    have hmom : ContDiff ℝ ⊤ (fun p : ℝ × Points 8 => moment p.2 j) := by
      simp only [moment, Energy, dot]
      exact ContDiff.sum fun i _ => ContDiff.sum fun k _ => (contDiff_pairInner i k).pow j
    exact ((contDiff_fst.pow j).div_const _).mul hmom
  exact hE.sub hM

private lemma contDiff_fderiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (fderiv ℝ f) := by
  have h_on : ContDiffOn ℝ ⊤ f Set.univ := hf.contDiffOn
  have h_w : ContDiffOn ℝ ⊤ (fderivWithin ℝ f Set.univ) Set.univ :=
    h_on.fderivWithin uniqueDiffOn_univ le_top
  rw [fderivWithin_univ, contDiffOn_univ] at h_w
  exact h_w

private lemma contDiff_partialDir {G : ℝ × Points 8 → ℝ} (hG : ContDiff ℝ ⊤ G)
    (u : Points 8) :
    ContDiff ℝ ⊤ (fun p : ℝ × Points 8 => fderiv ℝ G p (0, u)) := by
  change ContDiff ℝ ⊤ (ContinuousLinearMap.apply ℝ ℝ (0, u) ∘ fderiv ℝ G)
  exact (ContinuousLinearMap.apply ℝ ℝ (0, u)).contDiff.comp (contDiff_fderiv hG)

private lemma partial_eq_fderiv {G : ℝ × Points 8 → ℝ} (hG : ContDiff ℝ ⊤ G)
    (s : ℝ) (Y u : Points 8) :
    fderiv ℝ (fun Z => G (s, Z)) Y u = fderiv ℝ G (s, Y) (0, u) := by
  have hG_diff : DifferentiableAt ℝ G (s, Y) := (hG.differentiable (by simp)) (s, Y)
  have hinr : HasFDerivAt (fun Z : Points 8 => (s, Z))
      (ContinuousLinearMap.inr ℝ ℝ (Points 8)) Y :=
    (hasFDerivAt_const s Y).prodMk (hasFDerivAt_id Y)
  exact congrArg (fun L : Points 8 →L[ℝ] ℝ => L u) (hG_diff.hasFDerivAt.comp Y hinr).fderiv

private lemma hasFDerivAt_integral_scalar (G : ℝ × Points 8 → ℝ) (hG : ContDiff ℝ ⊤ G)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hae : ∀ᵐ s ∂μ, s ∈ Set.Ioc 0 1)
    (Y : Points 8) :
    let L0 : Points 8 →ₗ[ℝ] ℝ :=
      { toFun := fun u => ∫ s, fderiv ℝ (fun Z => G (s, Z)) Y u ∂μ
        map_add' := fun u₁ u₂ => by
          have hint (u : Points 8) : Integrable (fun s => fderiv ℝ (fun Z => G (s, Z)) Y u) μ := by
            have hfun : (fun s => fderiv ℝ (fun Z => G (s, Z)) Y u) = fun s => fderiv ℝ G (s, Y) (0, u) := by
              ext s; exact partial_eq_fderiv hG s Y u
            rw [hfun]
            exact integrable_of_continuous zero_lt_one hae
              ((contDiff_partialDir hG u).continuous.comp (continuous_id.prodMk continuous_const))
          simp only [map_add]
          exact integral_add (hint u₁) (hint u₂)
        map_smul' := fun c u => by
          simp only [map_smul, smul_eq_mul, RingHom.id_apply]
          exact integral_const_mul c _ }
    ∃ L : Points 8 →L[ℝ] ℝ, (∀ u : Points 8, L u = L0 u) ∧
      HasFDerivAt (fun Z => ∫ s, G (s, Z) ∂μ) L Y := by
  intro L0
  let Gp (p : Idx) : ℝ × Points 8 → ℝ := fun r => fderiv ℝ G r (0, eb p)
  have hGp (p : Idx) : ContDiff ℝ ⊤ (Gp p) := contDiff_partialDir hG (eb p)
  have hIcc : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  have hM_ex (p : Idx) : ∃ B : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, |Gp p (s, Y)| ≤ B := by
    obtain ⟨B, hB⟩ := hIcc.bddAbove_image
      (continuous_norm.comp ((hGp p).continuous.comp (continuous_id.prodMk continuous_const))).continuousOn
    exact ⟨B, fun s hs => hB ⟨s, hs, rfl⟩⟩
  let M (p : Idx) : ℝ := (hM_ex p).choose
  have hM (p : Idx) : ∀ s ∈ Set.Icc (0 : ℝ) 1, |Gp p (s, Y)| ≤ M p :=
    (hM_ex p).choose_spec
  let C : ℝ := (μ Set.univ).toReal * ∑ p : Idx, max (M p) 0
  have hL0_bound : ∀ u : Points 8, ‖L0 u‖ ≤ C * ‖u‖ := by
    intro u
    have hdecomp (s : ℝ) :
        fderiv ℝ (fun Z => G (s, Z)) Y u = ∑ p : Idx, coord p u * Gp p (s, Y) := by
      conv_lhs => rw [coord_decomp u]
      rw [map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_smul, smul_eq_mul, partial_eq_fderiv hG s Y (eb p)]
    have hint_abs : Integrable (fun s => |fderiv ℝ (fun Z => G (s, Z)) Y u|) μ := by
      have hfun (s : ℝ) : fderiv ℝ (fun Z => G (s, Z)) Y u = fderiv ℝ G (s, Y) (0, u) :=
        partial_eq_fderiv hG s Y u
      simp_rw [hfun]
      exact (integrable_of_continuous zero_lt_one hae
        ((contDiff_partialDir hG u).continuous.comp (continuous_id.prodMk continuous_const))).norm
    have hint_rhs : Integrable (fun _ : ℝ => (∑ p : Idx, max (M p) 0) * ‖u‖) μ :=
      integrable_const _
    have hle_ae : ∀ᵐ s ∂μ, |fderiv ℝ (fun Z => G (s, Z)) Y u| ≤ (∑ p : Idx, max (M p) 0) * ‖u‖ := by
      refine hae.mono fun s hs => ?_
      rw [hdecomp s]
      calc
        |∑ p : Idx, coord p u * Gp p (s, Y)|
            ≤ ∑ p : Idx, |coord p u * Gp p (s, Y)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p : Idx, ‖u‖ * max (M p) 0 := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [abs_mul]
          exact mul_le_mul (abs_coord_le p u)
            ((hM p s (Set.Ioc_subset_Icc_self hs)).trans (le_max_left _ 0))
            (abs_nonneg _) (norm_nonneg _)
        _ = (∑ p : Idx, max (M p) 0) * ‖u‖ := by
          rw [← Finset.mul_sum]; ring
    change ‖∫ s, fderiv ℝ (fun Z => G (s, Z)) Y u ∂μ‖ ≤ C * ‖u‖
    calc
      ‖∫ s, fderiv ℝ (fun Z => G (s, Z)) Y u ∂μ‖
          ≤ ∫ s, ‖fderiv ℝ (fun Z => G (s, Z)) Y u‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _, (∑ p : Idx, max (M p) 0) * ‖u‖ ∂μ := integral_mono_ae hint_abs hint_rhs hle_ae
      _ = C * ‖u‖ := by
        rw [integral_const, smul_eq_mul, Measure.real]
        dsimp [C]; ring
  let L : Points 8 →L[ℝ] ℝ := L0.mkContinuous C hL0_bound
  refine ⟨L, fun u => rfl, ?_⟩
  let Gpq (p q : Idx) : ℝ × Points 8 → ℝ := fun r => fderiv ℝ (Gp p) r (0, eb q)
  have hGpq (p q : Idx) : ContDiff ℝ ⊤ (Gpq p q) := contDiff_partialDir (hGp p) (eb q)
  have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall Y 1) :=
    isCompact_Icc.prod (isCompact_closedBall Y 1)
  let Bpq (p q : Idx) : ℝ :=
    max (hK.bddAbove_image (continuous_norm.comp (hGpq p q).continuous).continuousOn).some 0
  have hBpq_nonneg (p q : Idx) : 0 ≤ Bpq p q := le_max_right _ 0
  have hBpq_bound (p q : Idx) : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ W ∈ Metric.closedBall Y 1,
      |Gpq p q (s, W)| ≤ Bpq p q := fun s hs W hW =>
    ((hK.bddAbove_image (continuous_norm.comp (hGpq p q).continuous).continuousOn).some_mem
      ⟨(s, W), ⟨hs, hW⟩, rfl⟩).trans (le_max_left _ 0)
  let B1 : ℝ := ∑ p : Idx, ∑ q : Idx, Bpq p q
  have hB1_nonneg : 0 ≤ B1 := Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => hBpq_nonneg p q
  have hGp_lip (p : Idx) (s : ℝ) (hs : s ∈ Set.Ioc 0 1) (Z : Points 8) (hZ : Z ∈ Metric.ball Y 1) :
      |Gp p (s, Z) - Gp p (s, Y)| ≤ B1 * ‖Z - Y‖ := by
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le'
      (f := fun W => Gp p (s, W)) (φ := (0 : Points 8 →L[ℝ] ℝ)) (C := B1)
      (fun W _ => (((hGp p).differentiable (by simp) (s, W)).hasFDerivAt.comp W
        ((hasFDerivAt_const s W).prodMk (hasFDerivAt_id W))).differentiableAt)
      (fun W hW => by
        rw [sub_zero]
        refine ContinuousLinearMap.opNorm_le_bound _ hB1_nonneg fun u => ?_
        have hdecomp : fderiv ℝ (fun Z => Gp p (s, Z)) W u =
            ∑ q : Idx, coord q u * Gpq p q (s, W) := by
          conv_lhs => rw [coord_decomp u]
          rw [map_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [map_smul, smul_eq_mul, partial_eq_fderiv (hGp p) s W (eb q)]
        rw [Real.norm_eq_abs, hdecomp]
        calc
          |∑ q : Idx, coord q u * Gpq p q (s, W)|
              ≤ ∑ q : Idx, |coord q u * Gpq p q (s, W)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ q : Idx, ‖u‖ * Bpq p q := by
            refine Finset.sum_le_sum fun q _ => ?_
            rw [abs_mul]
            exact mul_le_mul (abs_coord_le q u)
              (hBpq_bound p q s (Set.Ioc_subset_Icc_self hs) W (Metric.ball_subset_closedBall hW))
              (abs_nonneg _) (norm_nonneg _)
          _ = (∑ q : Idx, Bpq p q) * ‖u‖ := by rw [← Finset.mul_sum]; ring
          _ ≤ B1 * ‖u‖ := by
            have hle : ∑ q : Idx, Bpq p q ≤ B1 :=
              Finset.single_le_sum (fun p' _ => Finset.sum_nonneg fun q _ => hBpq_nonneg p' q) (Finset.mem_univ p)
            exact mul_le_mul_of_nonneg_right hle (norm_nonneg u))
      (convex_ball Y 1) (Metric.mem_ball_self zero_lt_one) hZ
    simpa [Real.norm_eq_abs] using hmvt
  let B : ℝ := 24 * B1
  have hB_nonneg : 0 ≤ B := by positivity
  have hG_quad (s : ℝ) (hs : s ∈ Set.Ioc 0 1) (Z : Points 8) (hZ : Z ∈ Metric.ball Y 1) :
      |G (s, Z) - G (s, Y) - fderiv ℝ (fun W => G (s, W)) Y (Z - Y)| ≤ B * ‖Z - Y‖ ^ 2 := by
    have hZ_lt : dist Z Y < 1 := hZ
    have hcb_sub : Metric.closedBall Y (dist Z Y) ⊆ Metric.ball Y 1 :=
      Metric.closedBall_subset_ball hZ_lt
    have hmvt2 := Convex.norm_image_sub_le_of_norm_fderiv_le'
      (f := fun W => G (s, W)) (φ := fderiv ℝ (fun W => G (s, W)) Y) (C := B * ‖Z - Y‖)
      (fun W _ => ((hG.differentiable (by simp) (s, W)).hasFDerivAt.comp W
        ((hasFDerivAt_const s W).prodMk (hasFDerivAt_id W))).differentiableAt)
      (fun W hW => by
        have hW_ball : W ∈ Metric.ball Y 1 := hcb_sub hW
        have hW_norm : ‖W - Y‖ ≤ ‖Z - Y‖ := by
          simpa [dist_eq_norm] using (Metric.mem_closedBall.mp hW)
        refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hB_nonneg (norm_nonneg _)) fun u => ?_
        have hdecomp :
            (fderiv ℝ (fun Z => G (s, Z)) W - fderiv ℝ (fun Z => G (s, Z)) Y) u =
              ∑ p : Idx, coord p u * (Gp p (s, W) - Gp p (s, Y)) := by
          rw [sub_apply]
          conv_lhs => rw [coord_decomp u]
          simp only [map_sum, map_smul, smul_eq_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [partial_eq_fderiv hG s W (eb p), partial_eq_fderiv hG s Y (eb p)]
          ring
        rw [Real.norm_eq_abs, hdecomp]
        calc
          |∑ p : Idx, coord p u * (Gp p (s, W) - Gp p (s, Y))|
              ≤ ∑ p : Idx, |coord p u * (Gp p (s, W) - Gp p (s, Y))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _p : Idx, ‖u‖ * (B1 * ‖Z - Y‖) := by
            refine Finset.sum_le_sum fun p _ => ?_
            rw [abs_mul]
            exact mul_le_mul (abs_coord_le p u)
              ((hGp_lip p s hs W hW_ball).trans (mul_le_mul_of_nonneg_left hW_norm hB1_nonneg))
              (abs_nonneg _) (norm_nonneg _)
          _ = B * ‖Z - Y‖ * ‖u‖ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have hcard : Fintype.card Idx = 24 := by decide
            dsimp [B]
            rw [hcard]
            norm_num
            ring)
      (convex_closedBall Y (dist Z Y))
      (Metric.mem_closedBall_self dist_nonneg)
      (Metric.mem_closedBall.mpr le_rfl)
    have hsq : B * ‖Z - Y‖ * ‖Z - Y‖ = B * ‖Z - Y‖ ^ 2 := by ring
    simpa [Real.norm_eq_abs, hsq] using hmvt2
  have hint_G (W : Points 8) : Integrable (fun s => G (s, W)) μ :=
    integrable_of_continuous zero_lt_one hae
      (hG.continuous.comp (continuous_id.prodMk continuous_const))
  have hint_L (u : Points 8) : Integrable (fun s => fderiv ℝ (fun W => G (s, W)) Y u) μ := by
    have hfun : (fun s => fderiv ℝ (fun W => G (s, W)) Y u) = fun s => fderiv ℝ G (s, Y) (0, u) := by
      ext s; exact partial_eq_fderiv hG s Y u
    rw [hfun]
    exact integrable_of_continuous zero_lt_one hae
      ((contDiff_partialDir hG u).continuous.comp (continuous_id.prodMk continuous_const))
  have hI_quad (Z : Points 8) (hZ : Z ∈ Metric.ball Y 1) :
      ‖(∫ s, G (s, Z) ∂μ) - (∫ s, G (s, Y) ∂μ) - L (Z - Y)‖ ≤
        ((μ Set.univ).toReal * B) * ‖Z - Y‖ ^ 2 := by
    have hsub :
        (∫ s, G (s, Z) ∂μ) - (∫ s, G (s, Y) ∂μ) - L (Z - Y) =
          ∫ s, (G (s, Z) - G (s, Y) - fderiv ℝ (fun W => G (s, W)) Y (Z - Y)) ∂μ := by
      change (∫ s, G (s, Z) ∂μ) - (∫ s, G (s, Y) ∂μ) -
          (∫ s, fderiv ℝ (fun W => G (s, W)) Y (Z - Y) ∂μ) = _
      exact Eq.trans
        (congrArg (· - ∫ s, fderiv ℝ (fun W => G (s, W)) Y (Z - Y) ∂μ)
          (integral_sub (hint_G Z) (hint_G Y)).symm)
        (integral_sub ((hint_G Z).sub (hint_G Y)) (hint_L (Z - Y))).symm
    rw [hsub]
    have hint_diff : Integrable (fun s => ‖G (s, Z) - G (s, Y) - fderiv ℝ (fun W => G (s, W)) Y (Z - Y)‖) μ :=
      ((hint_G Z).sub (hint_G Y)).sub (hint_L (Z - Y)) |>.norm
    have hint_c : Integrable (fun _ : ℝ => B * ‖Z - Y‖ ^ 2) μ := integrable_const _
    calc
      ‖∫ s, (G (s, Z) - G (s, Y) - fderiv ℝ (fun W => G (s, W)) Y (Z - Y)) ∂μ‖
          ≤ ∫ s, ‖G (s, Z) - G (s, Y) - fderiv ℝ (fun W => G (s, W)) Y (Z - Y)‖ ∂μ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ _, B * ‖Z - Y‖ ^ 2 ∂μ :=
        integral_mono_ae hint_diff hint_c (hae.mono fun s hs => by
          simpa [Real.norm_eq_abs] using hG_quad s hs Z hZ)
      _ = ((μ Set.univ).toReal * B) * ‖Z - Y‖ ^ 2 := by
        rw [integral_const, smul_eq_mul, Measure.real]
        ring
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  let M : ℝ := (μ Set.univ).toReal * B + 1
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := min 1 (c / M)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hc hM_pos)
  filter_upwards [Metric.ball_mem_nhds Y hδ_pos] with Z hZ
  have hZ1 : Z ∈ Metric.ball Y 1 := Metric.ball_subset_ball (min_le_left _ _) hZ
  have hZ_norm : ‖Z - Y‖ < c / M := by
    simpa [dist_eq_norm] using lt_of_lt_of_le (Metric.mem_ball.mp hZ) (min_le_right _ _)
  calc
    ‖(∫ s, G (s, Z) ∂μ) - (∫ s, G (s, Y) ∂μ) - L (Z - Y)‖
        ≤ ((μ Set.univ).toReal * B) * ‖Z - Y‖ ^ 2 := hI_quad Z hZ1
    _ ≤ (M * ‖Z - Y‖) * ‖Z - Y‖ := by
      have h1 : (μ Set.univ).toReal * B ≤ M := by linarith
      have h2 : ((μ Set.univ).toReal * B) * ‖Z - Y‖ ^ 2 = ((μ Set.univ).toReal * B) * ‖Z - Y‖ * ‖Z - Y‖ := by
        ring
      rw [h2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (norm_nonneg _)
    _ ≤ c * ‖Z - Y‖ := by
      have hMc : M * ‖Z - Y‖ ≤ c := (le_div_iff₀' hM_pos).mp hZ_norm.le
      exact mul_le_mul_of_nonneg_right hMc (norm_nonneg _)

private noncomputable def basisCMM (k : ℕ) (α : Fin k → Idx) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k => Points 8) ℝ :=
  MultilinearMap.mkContinuous
    { toFun := fun u => ∏ i : Fin k, coord (α i) (u i)
      map_update_add' := fun u i x y => by
        classical
        have h1 : (∏ j : Fin k, coord (α j) (Function.update u i (x + y) j)) =
            (coord (α i) (x + y)) * ∏ j ∈ Finset.univ.erase i, coord (α j) (u j) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          congr 1
          · simp
          · refine Finset.prod_congr rfl fun j hj => ?_
            simp [(Finset.mem_erase.mp hj).1]
        have h2 : (∏ j : Fin k, coord (α j) (Function.update u i x j)) =
            (coord (α i) x) * ∏ j ∈ Finset.univ.erase i, coord (α j) (u j) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          congr 1
          · simp
          · refine Finset.prod_congr rfl fun j hj => ?_
            simp [(Finset.mem_erase.mp hj).1]
        have h3 : (∏ j : Fin k, coord (α j) (Function.update u i y j)) =
            (coord (α i) y) * ∏ j ∈ Finset.univ.erase i, coord (α j) (u j) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          congr 1
          · simp
          · refine Finset.prod_congr rfl fun j hj => ?_
            simp [(Finset.mem_erase.mp hj).1]
        rw [h1, h2, h3]
        have hadd : coord (α i) (x + y) = coord (α i) x + coord (α i) y := rfl
        rw [hadd, add_mul]
      map_update_smul' := fun u i c x => by
        classical
        have h1 : (∏ j : Fin k, coord (α j) (Function.update u i (c • x) j)) =
            (coord (α i) (c • x)) * ∏ j ∈ Finset.univ.erase i, coord (α j) (u j) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          congr 1
          · simp
          · refine Finset.prod_congr rfl fun j hj => ?_
            simp [(Finset.mem_erase.mp hj).1]
        have h2 : (∏ j : Fin k, coord (α j) (Function.update u i x j)) =
            (coord (α i) x) * ∏ j ∈ Finset.univ.erase i, coord (α j) (u j) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          congr 1
          · simp
          · refine Finset.prod_congr rfl fun j hj => ?_
            simp [(Finset.mem_erase.mp hj).1]
        rw [h1, h2]
        have hsmul : coord (α i) (c • x) = c * coord (α i) x := rfl
        rw [hsmul, smul_eq_mul, RingHom.id_apply, mul_assoc] }
    1 (fun u => by
      change |∏ i : Fin k, coord (α i) (u i)| ≤ 1 * ∏ i : Fin k, ‖u i‖
      rw [one_mul, Finset.abs_prod]
      have hprod : ∀ s : Finset (Fin k),
          ∏ i ∈ s, |coord (α i) (u i)| ≤ ∏ i ∈ s, ‖u i‖ := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (abs_coord_le (α a) (u a)) ih
            (Finset.prod_nonneg fun i _ => abs_nonneg _) (norm_nonneg _)
      exact hprod Finset.univ)

private lemma cmm_eq_sum_basis (k : ℕ) :
    ∀ (M : ContinuousMultilinearMap ℝ (fun _ : Fin k => Points 8) ℝ) (u : Fin k → Points 8),
      M u = ∑ α : Fin k → Idx, M (fun i => eb (α i)) * basisCMM k α u := by
  induction k with
  | zero =>
    intro M u
    have heq : (fun i : Fin 0 => eb (Fin.elim0 i)) = u := Subsingleton.elim _ _
    have huniv : (Finset.univ : Finset (Fin 0 → Idx)) = {Fin.elim0} := by
      ext α
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim _ _
    rw [huniv, Finset.sum_singleton, heq]
    simp [basisCMM]
  | succ k ih =>
    intro M u
    let L0 : Points 8 →ₗ[ℝ] ℝ :=
      { toFun := fun x => M (Fin.cons (α := fun _ => Points 8) x (Fin.tail u))
        map_add' := fun x y => by
          simpa using M.map_update_add (Fin.cons (α := fun _ => Points 8) x (Fin.tail u)) 0 x y
        map_smul' := fun c x => by
          simpa using M.map_update_smul (Fin.cons (α := fun _ => Points 8) x (Fin.tail u)) 0 c x }
    have hL0 : M u = ∑ p : Idx, coord p (u 0) * M (Fin.cons (α := fun _ => Points 8) (eb p) (Fin.tail u)) := by
      have hu : Fin.cons (α := fun _ => Points 8) (u 0) (Fin.tail u) = u := Fin.cons_self_tail u
      rw [← hu]
      change L0 (u 0) = _
      conv_lhs => rw [coord_decomp (u 0)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun p _ => by
        rw [map_smul, smul_eq_mul]
        rfl
    have hup (p : Idx) [DecidableEq (Fin k)] (w : Fin k → Points 8) (i : Fin k) (z : Points 8) :
        Fin.cons (α := fun _ => Points 8) (eb p) (Function.update w i z) =
          Function.update (Fin.cons (α := fun _ => Points 8) (eb p) w) i.succ z := by
      ext j
      refine Fin.cases ?_ (fun j' => ?_) j
      · rfl
      · by_cases hj : j' = i
        · subst hj; simp
        · simp [hj]
    have htail (p : Idx) :
        M (Fin.cons (α := fun _ => Points 8) (eb p) (Fin.tail u)) =
          ∑ β : Fin k → Idx, M (Fin.cons (α := fun _ => Points 8) (eb p) (fun i => eb (β i))) *
            basisCMM k β (Fin.tail u) := by
      let Mp : ContinuousMultilinearMap ℝ (fun _ : Fin k => Points 8) ℝ :=
        MultilinearMap.mkContinuous
          { toFun := fun w => M (Fin.cons (α := fun _ => Points 8) (eb p) w)
            map_update_add' := fun w i x y => by
              rw [hup p w i (x + y), hup p w i x, hup p w i y]
              convert M.map_update_add (Fin.cons (α := fun _ => Points 8) (eb p) w) i.succ x y
            map_update_smul' := fun w i c x => by
              rw [hup p w i (c • x), hup p w i x]
              convert M.map_update_smul (Fin.cons (α := fun _ => Points 8) (eb p) w) i.succ c x }
          ‖M‖ (fun w => by
            calc
              ‖M (Fin.cons (α := fun _ => Points 8) (eb p) w)‖
                  ≤ ‖M‖ * ∏ j : Fin (k + 1), ‖Fin.cons (α := fun _ => Points 8) (eb p) w j‖ :=
                M.le_opNorm _
              _ = ‖M‖ * (‖eb p‖ * ∏ i : Fin k, ‖w i‖) := by rw [Fin.prod_univ_succ]; rfl
              _ ≤ ‖M‖ * (1 * ∏ i : Fin k, ‖w i‖) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (eb_norm_le p) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
                  (norm_nonneg M)
              _ = ‖M‖ * ∏ i : Fin k, ‖w i‖ := by rw [one_mul])
      exact ih Mp (Fin.tail u)
    rw [hL0]
    simp_rw [htail, Finset.mul_sum]
    let e : (Fin (k + 1) → Idx) ≃ Idx × (Fin k → Idx) :=
      { toFun := fun α => (α 0, Fin.tail α)
        invFun := fun q => Fin.cons (α := fun _ => Idx) q.1 q.2
        left_inv := fun α => Fin.cons_self_tail α
        right_inv := fun q => Prod.ext rfl (funext fun _ => rfl) }
    let f1 : Idx × (Fin k → Idx) → ℝ := fun q =>
      M (Fin.cons (α := fun _ => Points 8) (eb q.1) (fun i => eb (q.2 i))) *
        (coord q.1 (u 0) * basisCMM k q.2 (Fin.tail u))
    let f2 : (Fin (k + 1) → Idx) → ℝ := fun α => M (fun i => eb (α i)) * basisCMM (k + 1) α u
    have hsum_prod :
        (∑ p : Idx, ∑ β : Fin k → Idx,
          coord p (u 0) * (M (Fin.cons (α := fun _ => Points 8) (eb p) (fun i => eb (β i))) *
            basisCMM k β (Fin.tail u))) = ∑ q : Idx × (Fin k → Idx), f1 q := by
      rw [Fintype.sum_prod_type f1]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun β _ => by dsimp [f1]; ring
    rw [hsum_prod]
    refine (Fintype.sum_equiv e f2 f1 (fun α => ?_)).symm
    have h1 : (fun i : Fin (k + 1) => eb (α i)) =
        Fin.cons (α := fun _ => Points 8) (eb (α 0)) (fun i => eb (Fin.tail α i)) := by
      ext i; refine Fin.cases rfl (fun _ => rfl) i
    have h2 : basisCMM (k + 1) α u = coord (α 0) (u 0) * basisCMM k (Fin.tail α) (Fin.tail u) := by
      dsimp [basisCMM]
      rw [Fin.prod_univ_succ]
      rfl
    dsimp [f1, f2, e]
    rw [h1, h2]

private lemma fderiv_eval_eq_eval_fderiv {k : ℕ}
    (Φ : Points 8 → ContinuousMultilinearMap ℝ (fun _ : Fin k => Points 8) ℝ)
    (Y : Points 8)
    (hdiff : ∀ α : Fin k → Idx,
      DifferentiableAt ℝ (fun Z => Φ Z (fun i => eb (α i))) Y)
    (v : Fin k → Points 8) (u : Points 8) :
    (fderiv ℝ Φ Y u) v = fderiv ℝ (fun Z => Φ Z v) Y u := by
  let φ (α : Fin k → Idx) (Z : Points 8) : ℝ := Φ Z (fun i => eb (α i))
  have hΦ_eq : Φ = fun Z => ∑ α : Fin k → Idx, φ α Z • basisCMM k α := by
    ext Z w
    rw [cmm_eq_sum_basis k (Φ Z) w]
    simp [φ]
  have hΦ_deriv : HasFDerivAt Φ
      (∑ α : Fin k → Idx, (fderiv ℝ (φ α) Y).smulRight (basisCMM k α)) Y := by
    rw [hΦ_eq]
    refine HasFDerivAt.fun_sum fun α _ => ?_
    exact (hdiff α).hasFDerivAt.smul_const (basisCMM k α)
  have hφv_eq : (fun Z => Φ Z v) = fun Z => ∑ α : Fin k → Idx, φ α Z * basisCMM k α v := by
    ext Z
    exact cmm_eq_sum_basis k (Φ Z) v
  have hφv_deriv : HasFDerivAt (fun Z => Φ Z v)
      (∑ α : Fin k → Idx, (basisCMM k α v) • fderiv ℝ (φ α) Y) Y := by
    rw [hφv_eq]
    refine HasFDerivAt.fun_sum fun α _ => ?_
    simpa [mul_comm] using ((hdiff α).hasFDerivAt.mul_const (basisCMM k α v))
  rw [hΦ_deriv.fderiv, hφv_deriv.fderiv]
  simp [smul_eq_mul, mul_comm]

private lemma iteratedFDeriv_integral_and_contDiff (k : ℕ) :
    ∀ (G : ℝ × Points 8 → ℝ), ContDiff ℝ ⊤ G →
      (∀ m : Fin k → Points 8,
        ContDiff ℝ ⊤ (fun p : ℝ × Points 8 => iteratedFDeriv ℝ k (fun Z => G (p.1, Z)) p.2 m)) ∧
      (∀ (μ : Measure ℝ) [IsFiniteMeasure μ], (∀ᵐ s ∂μ, s ∈ Set.Ioc 0 1) →
        ∀ (Y : Points 8) (m : Fin k → Points 8),
          iteratedFDeriv ℝ k (fun Z => ∫ s, G (s, Z) ∂μ) Y m =
            ∫ s, iteratedFDeriv ℝ k (fun Z => G (s, Z)) Y m ∂μ) := by
  induction k with
  | zero =>
    intro G hG
    refine ⟨fun m => ?_, fun μ _ _ Y m => ?_⟩
    · have hfn : (fun p : ℝ × Points 8 => iteratedFDeriv ℝ 0 (fun Z => G (p.1, Z)) p.2 m) = G := by
        ext p; exact iteratedFDeriv_zero_apply (m := m)
      rw [hfn]
      exact hG
    · rw [iteratedFDeriv_zero_apply]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      dsimp only
      exact (iteratedFDeriv_zero_apply (f := fun Z => G (s, Z)) (x := Y) (m := m)).symm
  | succ k ih =>
    intro G hG
    have ihG := ih G hG
    have hdiff_s (s : ℝ) (Y : Points 8) (α : Fin k → Idx) :
        DifferentiableAt ℝ (fun Z => iteratedFDeriv ℝ k (fun W => G (s, W)) Z (fun i => eb (α i))) Y := by
      have hcd := (ihG.1 (fun i => eb (α i))).comp ((contDiff_const (c := s)).prodMk contDiff_id)
      exact (hcd.differentiable (by simp)) Y
    have hsucc_s (s : ℝ) (Y : Points 8) (m : Fin (k + 1) → Points 8) :
        iteratedFDeriv ℝ (k + 1) (fun W => G (s, W)) Y m =
          fderiv ℝ (fun Z => iteratedFDeriv ℝ k (fun W => G (s, W)) Z (Fin.tail m)) Y (m 0) := by
      rw [iteratedFDeriv_succ_apply_left]
      exact fderiv_eval_eq_eval_fderiv
        (fun Z => iteratedFDeriv ℝ k (fun W => G (s, W)) Z) Y (hdiff_s s Y) (Fin.tail m) (m 0)
    refine ⟨fun m => ?_, fun μ _ hae Y m => ?_⟩
    · let Gv : ℝ × Points 8 → ℝ := fun p => iteratedFDeriv ℝ k (fun W => G (p.1, W)) p.2 (Fin.tail m)
      have hGv : ContDiff ℝ ⊤ Gv := ihG.1 (Fin.tail m)
      have hfn : (fun p : ℝ × Points 8 => iteratedFDeriv ℝ (k + 1) (fun W => G (p.1, W)) p.2 m) =
          fun p => fderiv ℝ Gv p (0, m 0) := by
        ext p
        rw [hsucc_s p.1 p.2 m, partial_eq_fderiv hGv p.1 p.2 (m 0)]
      rw [hfn]
      exact contDiff_partialDir hGv (m 0)
    · let I_G : Points 8 → ℝ := fun Z => ∫ s, G (s, Z) ∂μ
      have hdiff_I (α : Fin k → Idx) :
          DifferentiableAt ℝ (fun Z => iteratedFDeriv ℝ k I_G Z (fun i => eb (α i))) Y := by
        let Gα : ℝ × Points 8 → ℝ :=
          fun p => iteratedFDeriv ℝ k (fun W => G (p.1, W)) p.2 (fun i => eb (α i))
        have hGα : ContDiff ℝ ⊤ Gα := ihG.1 (fun i => eb (α i))
        have hfun : (fun Z => iteratedFDeriv ℝ k I_G Z (fun i => eb (α i))) =
            fun Z => ∫ s, Gα (s, Z) ∂μ := by
          ext Z
          exact ihG.2 μ hae Z (fun i => eb (α i))
        rw [hfun]
        obtain ⟨Lα, _, hLα⟩ := hasFDerivAt_integral_scalar Gα hGα μ hae Y
        exact hLα.differentiableAt
      let Gv : ℝ × Points 8 → ℝ := fun p => iteratedFDeriv ℝ k (fun W => G (p.1, W)) p.2 (Fin.tail m)
      have hGv : ContDiff ℝ ⊤ Gv := ihG.1 (Fin.tail m)
      have hfun_v : (fun Z => iteratedFDeriv ℝ k I_G Z (Fin.tail m)) =
          fun Z => ∫ s, Gv (s, Z) ∂μ := by
        ext Z
        exact ihG.2 μ hae Z (Fin.tail m)
      obtain ⟨Lv, hLv_eq, hLv⟩ := hasFDerivAt_integral_scalar Gv hGv μ hae Y
      rw [iteratedFDeriv_succ_apply_left,
        fderiv_eval_eq_eval_fderiv (fun Z => iteratedFDeriv ℝ k I_G Z) Y hdiff_I (Fin.tail m) (m 0),
        hfun_v, hLv.fderiv, hLv_eq]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      exact (hsucc_s s Y m).symm

private lemma iteratedFDeriv_const_smul_scalar (k : ℕ) :
    ∀ (f : Points 8 → ℝ), ContDiff ℝ ⊤ f → ∀ (c : ℝ) (Y : Points 8) (m : Fin k → Points 8),
      iteratedFDeriv ℝ k (fun Z => c * f Z) Y m = c * iteratedFDeriv ℝ k f Y m := by
  induction k with
  | zero =>
    intro f _ c Y m
    simp [iteratedFDeriv_zero_apply]
  | succ k ih =>
    intro f hf c Y m
    have hdiff_f (α : Fin k → Idx) :
        DifferentiableAt ℝ (fun Z => iteratedFDeriv ℝ k f Z (fun i => eb (α i))) Y := by
      have hcd := (iteratedFDeriv_integral_and_contDiff k (fun p : ℝ × Points 8 => f p.2)
        (hf.comp contDiff_snd)).1 (fun i => eb (α i))
      exact ((hcd.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)).differentiable (by simp)) Y
    have hdiff_cf (α : Fin k → Idx) :
        DifferentiableAt ℝ (fun Z => iteratedFDeriv ℝ k (fun W => c * f W) Z (fun i => eb (α i))) Y := by
      have hfun : (fun Z => iteratedFDeriv ℝ k (fun W => c * f W) Z (fun i => eb (α i))) =
          fun Z => c * iteratedFDeriv ℝ k f Z (fun i => eb (α i)) := by
        ext Z; exact ih f hf c Z (fun i => eb (α i))
      rw [hfun]
      exact (hdiff_f α).const_mul c
    have hfun_tail : (fun Z => iteratedFDeriv ℝ k (fun W => c * f W) Z (Fin.tail m)) =
        fun Z => c * iteratedFDeriv ℝ k f Z (Fin.tail m) := by
      ext Z; exact ih f hf c Z (Fin.tail m)
    have hdiff_tail : DifferentiableAt ℝ (fun Z => iteratedFDeriv ℝ k f Z (Fin.tail m)) Y := by
      have hcd := (iteratedFDeriv_integral_and_contDiff k (fun p : ℝ × Points 8 => f p.2)
        (hf.comp contDiff_snd)).1 (Fin.tail m)
      exact ((hcd.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)).differentiable (by simp)) Y
    have hfd_mul :
        fderiv ℝ (fun Z => c * iteratedFDeriv ℝ k f Z (Fin.tail m)) Y =
          c • fderiv ℝ (fun Z => iteratedFDeriv ℝ k f Z (Fin.tail m)) Y :=
      (hdiff_tail.hasFDerivAt.const_mul c).fderiv
    rw [iteratedFDeriv_succ_apply_left,
      fderiv_eval_eq_eval_fderiv (fun Z => iteratedFDeriv ℝ k (fun W => c * f W) Z) Y hdiff_cf (Fin.tail m) (m 0),
      hfun_tail, hfd_mul, smul_apply, smul_eq_mul,
      ← fderiv_eval_eq_eval_fderiv (fun Z => iteratedFDeriv ℝ k f Z) Y hdiff_f (Fin.tail m) (m 0),
      ← iteratedFDeriv_succ_apply_left]

private lemma part2_abstract (j : ℕ) (G : ℝ × Points 8 → ℝ) (hG : ContDiff ℝ ⊤ G)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hae_ε : ∀ᵐ s ∂μ, s ∈ Set.Ioc 0 ε)
    (c4 C0 : ℝ) (hc4_pos : 0 < c4) (hC0_pos : 0 < C0)
    (X : Points 8) (hC0_bound : ∀ s : ℝ, |s| ≤ 1 → ‖iteratedFDeriv ℝ j (fun Z => G (s, Z)) X‖ ≤ C0 * |s| ^ 5)
    (hmom4_eq : c4 * ∫ s, s ^ 4 ∂μ = 24) :
    ‖iteratedFDeriv ℝ j (fun Z => ∫ s, c4 * G (s, Z) ∂μ) X‖ ≤ (24 * C0) * ε := by
  have hae_1 : ∀ᵐ s ∂μ, s ∈ Set.Ioc 0 1 :=
    hae_ε.mono fun s hs => ⟨hs.1, hs.2.trans hε1⟩
  let Gs : ℝ × Points 8 → ℝ := fun p => c4 * G p
  have hGs : ContDiff ℝ ⊤ Gs := contDiff_const.mul hG
  have hint := iteratedFDeriv_integral_and_contDiff j Gs hGs
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
  have hchange : iteratedFDeriv ℝ j (fun Z => ∫ s, c4 * G (s, Z) ∂μ) X m =
      iteratedFDeriv ℝ j (fun Z => ∫ s, Gs (s, Z) ∂μ) X m := rfl
  rw [hchange, hint.2 μ hae_1 X m]
  have hint_m : Integrable (fun s => iteratedFDeriv ℝ j (fun Z => Gs (s, Z)) X m) μ :=
    integrable_of_continuous zero_lt_one hae_1
      ((hint.1 m).continuous.comp (continuous_id.prodMk continuous_const))
  have hscale (s : ℝ) :
      iteratedFDeriv ℝ j (fun Z => Gs (s, Z)) X m =
        c4 * iteratedFDeriv ℝ j (fun Z => G (s, Z)) X m := by
    have hcd_s : ContDiff ℝ ⊤ (fun Z => G (s, Z)) :=
      hG.comp ((contDiff_const (c := s)).prodMk contDiff_id)
    exact iteratedFDeriv_const_smul_scalar j (fun Z => G (s, Z)) hcd_s c4 X m
  have hbound_ae :
      ∀ᵐ s ∂μ, ‖iteratedFDeriv ℝ j (fun Z => Gs (s, Z)) X m‖ ≤
        (c4 * C0 * ε * ∏ i : Fin j, ‖m i‖) * s ^ 4 := by
    refine hae_ε.mono fun s hs => ?_
    have hs_abs : |s| ≤ 1 := by
      rw [abs_of_pos hs.1]
      exact hs.2.trans hε1
    have hM := hC0_bound s hs_abs
    have hpow : |s| ^ 5 ≤ ε * s ^ 4 := by
      rw [abs_of_pos hs.1, pow_succ']
      exact mul_le_mul_of_nonneg_right hs.2 (pow_nonneg hs.1.le 4)
    have hm_le :
        ‖iteratedFDeriv ℝ j (fun Z => G (s, Z)) X m‖ ≤
          ‖iteratedFDeriv ℝ j (fun Z => G (s, Z)) X‖ * ∏ i : Fin j, ‖m i‖ :=
      ContinuousMultilinearMap.le_opNorm _ m
    rw [hscale s, norm_mul, Real.norm_of_nonneg hc4_pos.le]
    calc
      c4 * ‖iteratedFDeriv ℝ j (fun Z => G (s, Z)) X m‖
          ≤ c4 * ((C0 * |s| ^ 5) * ∏ i : Fin j, ‖m i‖) := by
        refine mul_le_mul_of_nonneg_left ?_ hc4_pos.le
        exact hm_le.trans (mul_le_mul_of_nonneg_right hM (Finset.prod_nonneg fun _ _ => norm_nonneg _))
      _ ≤ c4 * ((C0 * (ε * s ^ 4)) * ∏ i : Fin j, ‖m i‖) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _)) hc4_pos.le
        exact mul_le_mul_of_nonneg_left hpow hC0_pos.le
      _ = (c4 * C0 * ε * ∏ i : Fin j, ‖m i‖) * s ^ 4 := by ring
  have hint_rhs : Integrable (fun s : ℝ => (c4 * C0 * ε * ∏ i : Fin j, ‖m i‖) * s ^ 4) μ :=
    integrable_of_continuous zero_lt_one hae_1 (continuous_const.mul (continuous_pow 4))
  calc
    ‖∫ s, iteratedFDeriv ℝ j (fun Z => Gs (s, Z)) X m ∂μ‖
        ≤ ∫ s, ‖iteratedFDeriv ℝ j (fun Z => Gs (s, Z)) X m‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ s, (c4 * C0 * ε * ∏ i : Fin j, ‖m i‖) * s ^ 4 ∂μ :=
      integral_mono_ae hint_m.norm hint_rhs hbound_ae
    _ = (c4 * C0 * ε * ∏ i : Fin j, ‖m i‖) * ∫ s, s ^ 4 ∂μ :=
      integral_const_mul _ (fun s : ℝ => s ^ 4)
    _ = (24 * C0) * ε * ∏ i : Fin j, ‖m i‖ := by
      calc
        (c4 * C0 * ε * ∏ i : Fin j, ‖m i‖) * ∫ s, s ^ 4 ∂μ
            = (c4 * ∫ s, s ^ 4 ∂μ) * C0 * ε * ∏ i : Fin j, ‖m i‖ := by ring
        _ = 24 * C0 * ε * ∏ i : Fin j, ‖m i‖ := by rw [hmom4_eq]

private lemma part2 (hM124 : M124) (hM202 : M202) :
    ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure ℝ) (ε : ℝ), 0 < ε → ε ≤ 1 →
      smallMeasure μ ε → ∀ X : Points 8, UnitPoints X →
        ‖iteratedFDeriv ℝ j (softRemainder μ) X‖ ≤ C * ε := by
  intro j
  obtain ⟨C0, hC0_pos, hC0⟩ := hM124 8 4 j
  refine ⟨24 * C0, by positivity, fun μ ε hε hε1 hsm X hX => ?_⟩
  have hpos := hsm.1
  have : IsFiniteMeasure μ := finite_of_posMeasure hpos
  have hae_ε : ∀ᵐ s ∂μ, s ∈ Set.Ioc 0 ε := ae_mem_Ioc hsm
  have hmom4_pos : 0 < atomMoment μ 4 := (part1 hM202 μ ε hε hsm 4).1
  let c4 : ℝ := (atomMoment μ 4)⁻¹
  have hc4_pos : 0 < c4 := inv_pos.mpr hmom4_pos
  have hcongr : softRemainder μ =
      fun Z => ∫ s, c4 * expTailEnergy (n := 8) 4 s Z ∂μ := by
    ext Z
    exact softRemainder_eq hε hsm Z
  have hmom4_eq : c4 * ∫ s, s ^ 4 ∂μ = 24 := by
    have h4 : atomMoment μ 4 = (∫ s, s ^ 4 ∂μ) / 24 := by
      unfold atomMoment
      norm_num
    have hne : atomMoment μ 4 ≠ 0 := hmom4_pos.ne'
    have hint4_ne : (∫ s, s ^ 4 ∂μ) ≠ 0 := by
      intro h0
      rw [h0, zero_div] at h4
      exact hne h4
    dsimp [c4]
    rw [h4]
    field_simp [hint4_ne]
  rw [hcongr]
  exact part2_abstract j (fun p => expTailEnergy (n := 8) 4 p.1 p.2) contDiff_expTailEnergy4
    μ ε hε hε1 hae_ε c4 C0 hc4_pos hC0_pos X (fun s hs => hC0 s hs X hX) hmom4_eq

end M561Aux

theorem verifiedM561 (hM124 : M124) (hM202 : M202) : M561 :=
  ⟨M561Aux.part1 hM202, M561Aux.part2 hM124 hM202⟩

end Sphere.Proofs
