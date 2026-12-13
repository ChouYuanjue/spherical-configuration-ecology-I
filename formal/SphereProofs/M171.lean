import SphereTasks.Part1TamAngles
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace Sphere.Proofs
open Sphere.Tasks Sphere.Tasks.Coding
open scoped Topology

namespace M171Work

private lemma adj_denom_pos (t x : ℝ) (hx : x ∈ Set.Ioo 0 Real.pi) :
    0 < Real.cos (x / 2) ^ 2 + t ^ 2 * Real.sin (x / 2) ^ 2 := by
  have hc : 0 < Real.cos (x / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩
  have hc2 : 0 < Real.cos (x / 2) ^ 2 := sq_pos_of_pos hc
  have hts : 0 ≤ t ^ 2 * Real.sin (x / 2) ^ 2 := by positivity
  linarith

private lemma hasDerivAt_sqrt_of_pos {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) (hx : 0 < f x) :
    HasDerivAt (fun z => Real.sqrt (f z)) (f' / (2 * Real.sqrt (f x))) x := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hf_slope : Filter.Tendsto (slope f x) (𝓝[≠] x) (𝓝 f') :=
    hasDerivAt_iff_tendsto_slope.mp hf
  have hcont_f : Filter.Tendsto f (𝓝[≠] x) (𝓝 (f x)) :=
    hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev_pos : ∀ᶠ z in 𝓝[≠] x, 0 < f z := hcont_f.eventually (lt_mem_nhds hx)
  have hev_ne : ∀ᶠ z in 𝓝[≠] x, z ≠ x := eventually_nhdsWithin_of_forall fun _ hz => hz
  have hden : Filter.Tendsto (fun z => Real.sqrt (f z) + Real.sqrt (f x)) (𝓝[≠] x)
      (𝓝 (2 * Real.sqrt (f x))) := by
    have hc1 : Filter.Tendsto (fun z => Real.sqrt (f z)) (𝓝[≠] x) (𝓝 (Real.sqrt (f x))) :=
      hf.continuousAt.sqrt.tendsto.mono_left nhdsWithin_le_nhds
    have hs : Filter.Tendsto (fun z => Real.sqrt (f z) + Real.sqrt (f x)) (𝓝[≠] x)
        (𝓝 (Real.sqrt (f x) + Real.sqrt (f x))) :=
      hc1.add tendsto_const_nhds
    simpa [two_mul] using hs
  have hdiv : Filter.Tendsto (fun z => slope f x z / (Real.sqrt (f z) + Real.sqrt (f x)))
      (𝓝[≠] x) (𝓝 (f' / (2 * Real.sqrt (f x)))) :=
    hf_slope.div hden (by positivity)
  refine hdiv.congr' ?_
  filter_upwards [hev_pos, hev_ne] with z hfz hzx
  rw [slope_def_field, slope_def_field]
  have hsqz : Real.sqrt (f z) ^ 2 = f z := Real.sq_sqrt hfz.le
  have hsqx : Real.sqrt (f x) ^ 2 = f x := Real.sq_sqrt hx.le
  have hsum_pos : 0 < Real.sqrt (f z) + Real.sqrt (f x) :=
    add_pos (Real.sqrt_pos.mpr hfz) (Real.sqrt_pos.mpr hx)
  have hzx_sub : z - x ≠ 0 := sub_ne_zero.mpr hzx
  field_simp [hsum_pos.ne', hzx_sub]
  linarith [hsqz, hsqx]

private lemma hasDerivAt_arccos_of_mem_Ioo {a : ℝ} (ha : a ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt Real.arccos (-(1 / Real.sqrt (1 - a ^ 2))) a := by
  rw [hasDerivAt_iff_tendsto_slope]
  set θ := Real.arccos a
  have hθ_pos : 0 < θ := by
    dsimp only [θ]
    rw [← Real.arccos_one]
    exact Real.strictAntiOn_arccos ⟨ha.1.le, ha.2.le⟩ ⟨by norm_num, by norm_num⟩ ha.2
  have hθ_lt : θ < Real.pi := by
    dsimp only [θ]
    rw [← Real.arccos_neg_one]
    exact Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ ⟨ha.1.le, ha.2.le⟩ ha.1
  have hcos_θ : Real.cos θ = a := Real.cos_arccos ha.1.le ha.2.le
  have hsin_θ : Real.sin θ = Real.sqrt (1 - a ^ 2) := by
    dsimp only [θ]
    exact Real.sin_arccos a
  have hsin_θ_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  let δ : ℝ → ℝ := fun b => (Real.arccos b - θ) / 2
  have hδ_tendsto : Filter.Tendsto δ (𝓝[≠] a) (𝓝[≠] 0) := by
    have hev : ∀ᶠ b in 𝓝[≠] a, δ b ∈ ({(0 : ℝ)}ᶜ : Set ℝ) := by
      have hIoo : ∀ᶠ b in 𝓝[≠] a, b ∈ Set.Ioo (-1 : ℝ) 1 :=
        nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ha)
      have hne : ∀ᶠ b in 𝓝[≠] a, b ≠ a :=
        eventually_nhdsWithin_of_forall fun _ hb => hb
      filter_upwards [hIoo, hne] with b hb hba
      intro h0
      rw [Set.mem_singleton_iff] at h0
      have hφθ : Real.arccos b = θ := by dsimp [δ] at h0; linarith
      have hba_eq : b = a := by
        rw [← Real.cos_arccos hb.1.le hb.2.le, ← hcos_θ, hφθ]
      exact hba hba_eq
    have hδ0 : Filter.Tendsto δ (𝓝[≠] a) (𝓝 0) := by
      have hc : Filter.Tendsto Real.arccos (𝓝[≠] a) (𝓝 θ) :=
        Real.continuous_arccos.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hsub : Filter.Tendsto (fun b => Real.arccos b - θ) (𝓝[≠] a) (𝓝 (θ - θ)) :=
        hc.sub tendsto_const_nhds
      simpa [δ, sub_self, zero_div] using hsub.div_const 2
    exact show Filter.map δ (𝓝[≠] a) ≤ 𝓝 0 ⊓ Filter.principal {(0 : ℝ)}ᶜ from
      le_inf hδ0 fun s hs => hev.mono fun _ hb => hs hb
  have hsin0 : HasDerivAt Real.sin 1 0 := by
    simpa [Real.cos_zero] using Real.hasDerivAt_sin 0
  have hslope_sin : Filter.Tendsto (slope Real.sin 0) (𝓝[≠] 0) (𝓝 1) :=
    hasDerivAt_iff_tendsto_slope.mp hsin0
  have hsin_div : Filter.Tendsto (fun y => y / Real.sin y) (𝓝[≠] 0) (𝓝 1) := by
    have hinv := hslope_sin.inv₀ one_ne_zero
    simpa [slope_def_field, Real.sin_zero, sub_zero, inv_one] using hinv
  have hδ_ratio : Filter.Tendsto (fun b => δ b / Real.sin (δ b)) (𝓝[≠] a) (𝓝 1) :=
    hsin_div.comp hδ_tendsto
  have hsum_sin : Filter.Tendsto (fun b => Real.sin ((Real.arccos b + θ) / 2)) (𝓝[≠] a)
      (𝓝 (Real.sin θ)) := by
    have hc : Filter.Tendsto Real.arccos (𝓝[≠] a) (𝓝 θ) :=
      Real.continuous_arccos.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have havg : Filter.Tendsto (fun b => (Real.arccos b + θ) / 2) (𝓝[≠] a) (𝓝 θ) := by
      have hadd : Filter.Tendsto (fun b => Real.arccos b + θ) (𝓝[≠] a) (𝓝 (θ + θ)) :=
        hc.add tendsto_const_nhds
      have hdiv := hadd.div_const 2
      rwa [show (θ + θ) / 2 = θ by ring] at hdiv
    exact Real.continuous_sin.continuousAt.tendsto.comp havg
  have hlim : Filter.Tendsto (fun b => -(δ b / Real.sin (δ b) / Real.sin ((Real.arccos b + θ) / 2)))
      (𝓝[≠] a) (𝓝 (-(1 / Real.sin θ))) :=
    (hδ_ratio.div hsum_sin hsin_θ_pos.ne').neg
  rw [← hsin_θ]
  refine hlim.congr' ?_
  have hIoo : ∀ᶠ b in 𝓝[≠] a, b ∈ Set.Ioo (-1 : ℝ) 1 :=
    nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ha)
  have hne : ∀ᶠ b in 𝓝[≠] a, b ≠ a :=
    eventually_nhdsWithin_of_forall fun _ hb => hb
  filter_upwards [hIoo, hne] with b hb hba
  set φ := Real.arccos b
  have hφ_pos : 0 < φ := by
    dsimp only [φ]
    rw [← Real.arccos_one]
    exact Real.strictAntiOn_arccos ⟨hb.1.le, hb.2.le⟩ ⟨by norm_num, by norm_num⟩ hb.2
  have hφ_lt : φ < Real.pi := by
    dsimp only [φ]
    rw [← Real.arccos_neg_one]
    exact Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ ⟨hb.1.le, hb.2.le⟩ hb.1
  have hcos_φ : Real.cos φ = b := Real.cos_arccos hb.1.le hb.2.le
  have havg_pos : 0 < (φ + θ) / 2 := by linarith
  have havg_lt : (φ + θ) / 2 < Real.pi := by linarith
  have hsin_avg_ne : Real.sin ((φ + θ) / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi havg_pos havg_lt).ne'
  have hδ_ne : δ b ≠ 0 := by
    intro h0
    have hφθ : φ = θ := by dsimp [δ, φ] at h0; linarith
    exact hba (by rw [← hcos_φ, hφθ, hcos_θ])
  have hδ_lt_pi : -(Real.pi / 2) < δ b ∧ δ b < Real.pi / 2 := by
    dsimp only [δ, φ]
    exact ⟨by linarith, by linarith⟩
  have hsin_δ_ne : Real.sin (δ b) ≠ 0 := by
    rcases lt_or_gt_of_ne hδ_ne with hneg | hpos
    · have hp : 0 < -δ b := by linarith
      have hlt : -δ b < Real.pi := by linarith [Real.pi_pos]
      have hs := Real.sin_pos_of_pos_of_lt_pi hp hlt
      rw [Real.sin_neg] at hs
      linarith
    · exact (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.pi_pos])).ne'
  have htrig : b - a = -2 * Real.sin ((φ + θ) / 2) * Real.sin (δ b) := by
    have hc1 : Real.cos ((φ + θ) / 2 + δ b) = b := by
      rw [show (φ + θ) / 2 + δ b = φ by dsimp only [δ, φ]; ring, hcos_φ]
    have hc2 : Real.cos ((φ + θ) / 2 - δ b) = a := by
      rw [show (φ + θ) / 2 - δ b = θ by dsimp only [δ, φ]; ring, hcos_θ]
    conv_lhs => rw [← hc1, ← hc2, Real.cos_add, Real.cos_sub]
    ring
  rw [slope_def_field, show Real.arccos b - Real.arccos a = 2 * δ b by dsimp only [δ, θ, φ]; ring,
    htrig]
  field_simp [hsin_avg_ne, hsin_δ_ne]

private lemma adj_mul_lt_sqrt {t c s sd : ℝ} (ht : 0 ≤ t) (hc : 0 < c) (hs : 0 ≤ s)
    (hsd : 0 < sd) (hsd_sq : sd ^ 2 = c ^ 2 + t ^ 2 * s ^ 2) :
    t * s < sd := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have hlt : (t * s) ^ 2 < sd ^ 2 := by
    rw [hsd_sq]
    have : (t * s) ^ 2 = t ^ 2 * s ^ 2 := by ring
    linarith
  have hmul_pos : 0 < (sd - t * s) * (sd + t * s) := by nlinarith [hlt]
  have hsum_pos : 0 < sd + t * s := by positivity
  have hdiff_pos : 0 < sd - t * s := pos_of_mul_pos_left hmul_pos hsum_pos.le
  linarith

private lemma adj_arg_deriv_alg {t c s sd : ℝ} (hsd : sd ≠ 0) (hD_ne : c ^ 2 + t ^ 2 * s ^ 2 ≠ 0)
    (hcs : c ^ 2 + s ^ 2 = 1) (hsd_sq : sd ^ 2 = c ^ 2 + t ^ 2 * s ^ 2) :
    (t * (c * (1 / 2)) * sd - t * s * ((t ^ 2 - 1) * s * c / (2 * sd))) / sd ^ 2 =
      t * c / (2 * (c ^ 2 + t ^ 2 * s ^ 2) * sd) := by
  have hid : sd ^ 2 - (t ^ 2 - 1) * s ^ 2 = 1 := by linarith [hsd_sq, hcs]
  have hcs' : c ^ 2 = 1 - s ^ 2 := by linarith [hcs]
  field_simp [hsd, hD_ne]
  rw [hsd_sq, hcs']
  ring

private lemma adj_chain_sq_alg {t c s sd : ℝ} (hsd : sd ≠ 0)
    (hsd_sq : sd ^ 2 = c ^ 2 + t ^ 2 * s ^ 2) :
    1 - (t * s / sd) ^ 2 = (c / sd) ^ 2 := by
  field_simp [hsd]
  rw [hsd_sq]
  ring

private lemma adj_chain_deriv_alg {t c D sd : ℝ} (hc : c ≠ 0) (hsd : sd ≠ 0) (hD : D ≠ 0) :
    2 * (-(1 / (c / sd)) * (t * c / (2 * D * sd))) = -t / D := by
  field_simp [hc, hsd, hD]

private lemma hasDerivAt_eq_deriv {f : ℝ → ℝ} {f' g' x : ℝ}
    (h : HasDerivAt f f' x) (heq : f' = g') : HasDerivAt f g' x := heq ▸ h

private lemma hasDerivAt_comp' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' (g x)) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun z => f (g z)) (f' * g') x :=
  hf.comp x hg

private lemma hasDerivAt_add' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun z => f z + g z) (f' + g') x :=
  hf.add hg

private lemma hasDerivAt_sq' {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun z => f z ^ 2) (2 * f x * f') x := by
  have h := hf.pow 2
  rw [show (2 - 1 : ℕ) = 1 by rfl, pow_one, show ((2 : ℕ) : ℝ) = 2 by norm_num] at h
  exact h

private lemma hasDerivAt_div' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) (hx : g x ≠ 0) :
    HasDerivAt (fun z => f z / g z) ((f' * g x - f x * g') / g x ^ 2) x :=
  hf.div hg hx

private lemma hasDerivAt_const_mul' {f : ℝ → ℝ} {f' x : ℝ} (c : ℝ) (hf : HasDerivAt f f' x) :
    HasDerivAt (fun z => c * f z) (c * f') x :=
  hf.const_mul c

private lemma adjacentAngle_fun_eq (t : ℝ) :
    adjacentAngle t = fun z =>
      2 * Real.arccos (t * Real.sin (z / 2) /
        Real.sqrt (Real.cos (z / 2) ^ 2 + t ^ 2 * Real.sin (z / 2) ^ 2)) :=
  funext fun _ => rfl

private lemma adj_denom_hasDerivAt (t x : ℝ) :
    HasDerivAt (fun z => Real.cos (z / 2) ^ 2 + t ^ 2 * Real.sin (z / 2) ^ 2)
      ((t ^ 2 - 1) * Real.sin (x / 2) * Real.cos (x / 2)) x := by
  have hx_half : HasDerivAt (fun z : ℝ => z / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
  have hs0 : HasDerivAt (fun z => Real.sin (z / 2)) (Real.cos (x / 2) * (1 / 2)) x :=
    hasDerivAt_comp' (Real.hasDerivAt_sin (x / 2)) hx_half
  have hc0 : HasDerivAt (fun z => Real.cos (z / 2)) (-Real.sin (x / 2) * (1 / 2)) x :=
    hasDerivAt_comp' (Real.hasDerivAt_cos (x / 2)) hx_half
  refine hasDerivAt_eq_deriv (hasDerivAt_add' (hasDerivAt_sq' hc0) ((hasDerivAt_sq' hs0).const_mul (t ^ 2))) ?_
  ring

private lemma adj_arg_hasDerivAt {t x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) :
    HasDerivAt
      (fun z => t * Real.sin (z / 2) / Real.sqrt (Real.cos (z / 2) ^ 2 + t ^ 2 * Real.sin (z / 2) ^ 2))
      (t * Real.cos (x / 2) /
        (2 * (Real.cos (x / 2) ^ 2 + t ^ 2 * Real.sin (x / 2) ^ 2) *
          Real.sqrt (Real.cos (x / 2) ^ 2 + t ^ 2 * Real.sin (x / 2) ^ 2))) x := by
  have hx_half : HasDerivAt (fun z : ℝ => z / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
  have hs0 : HasDerivAt (fun z => Real.sin (z / 2)) (Real.cos (x / 2) * (1 / 2)) x :=
    hasDerivAt_comp' (Real.hasDerivAt_sin (x / 2)) hx_half
  have hD : 0 < Real.cos (x / 2) ^ 2 + t ^ 2 * Real.sin (x / 2) ^ 2 := adj_denom_pos t x hx
  have hsqD : 0 < Real.sqrt (Real.cos (x / 2) ^ 2 + t ^ 2 * Real.sin (x / 2) ^ 2) := Real.sqrt_pos.mpr hD
  have hsqD0 := hasDerivAt_sqrt_of_pos (adj_denom_hasDerivAt t x) hD
  refine hasDerivAt_eq_deriv (hasDerivAt_div' (hs0.const_mul t) hsqD0 hsqD.ne') ?_
  exact adj_arg_deriv_alg hsqD.ne' hD.ne' (Real.cos_sq_add_sin_sq (x / 2)) (Real.sq_sqrt hD.le)

private lemma adj_chain_generic {g : ℝ → ℝ} {t x c s D sd g' : ℝ}
    (ht : 0 < t) (hc : 0 < c) (hs : 0 ≤ s) (hD_pos : 0 < D) (hD : D = c ^ 2 + t ^ 2 * s ^ 2)
    (hsd : 0 < sd) (hsd_sq : sd ^ 2 = D)
    (hgx : g x = t * s / sd)
    (hg' : g' = t * c / (2 * D * sd))
    (hg : HasDerivAt g g' x) :
    HasDerivAt (fun z => 2 * Real.arccos (g z)) (-t / D) x := by
  have harg_nonneg : 0 ≤ g x := by rw [hgx]; positivity
  have harg_lt_one : g x < 1 := by
    rw [hgx, div_lt_one hsd]
    exact adj_mul_lt_sqrt ht.le hc hs hsd (by rw [hsd_sq, hD])
  have harc_d := hasDerivAt_arccos_of_mem_Ioo ⟨by linarith, harg_lt_one⟩
  have hcomp := hasDerivAt_comp' harc_d hg
  refine hasDerivAt_eq_deriv (hasDerivAt_const_mul' 2 hcomp) ?_
  have hsq : Real.sqrt (1 - g x ^ 2) = c / sd := by
    rw [hgx, adj_chain_sq_alg (c := c) hsd.ne' (by rw [hsd_sq, hD]), Real.sqrt_sq (div_pos hc hsd).le]
  rw [hsq, hg']
  exact adj_chain_deriv_alg hc.ne' hsd.ne' hD_pos.ne'

private lemma adj_hasDerivAt {t x : ℝ} (ht : 0 < t) (hx : x ∈ Set.Ioo 0 Real.pi) :
    HasDerivAt (adjacentAngle t)
      (-t / (Real.cos (x / 2) ^ 2 + t ^ 2 * Real.sin (x / 2) ^ 2)) x := by
  have hD : 0 < Real.cos (x / 2) ^ 2 + t ^ 2 * Real.sin (x / 2) ^ 2 := adj_denom_pos t x hx
  have hsqD : 0 < Real.sqrt (Real.cos (x / 2) ^ 2 + t ^ 2 * Real.sin (x / 2) ^ 2) := Real.sqrt_pos.mpr hD
  have hc : 0 < Real.cos (x / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩
  have hs : 0 < Real.sin (x / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2, Real.pi_pos])
  rw [adjacentAngle_fun_eq t]
  exact adj_chain_generic ht hc hs.le hD rfl hsqD (Real.sq_sqrt hD.le) rfl rfl
    (adj_arg_hasDerivAt (t := t) hx)

private lemma adj_deriv_strictAnti {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    StrictAntiOn (fun x => -t / (Real.cos (x / 2) ^ 2 + t ^ 2 * Real.sin (x / 2) ^ 2))
      (Set.Ioo 0 Real.pi) := by
  intro x₁ hx₁ x₂ hx₂ hx12
  have hu₁0 : 0 < x₁ / 2 := by linarith [hx₁.1]
  have hu₁p : x₁ / 2 < Real.pi / 2 := by linarith [hx₁.2]
  have hu₂0 : 0 < x₂ / 2 := by linarith [hx₂.1]
  have hu₂p : x₂ / 2 < Real.pi / 2 := by linarith [hx₂.2]
  have hu12 : x₁ / 2 < x₂ / 2 := by linarith
  have hs₁ : 0 < Real.sin (x₁ / 2) := Real.sin_pos_of_pos_of_lt_pi hu₁0 (by linarith [Real.pi_pos])
  have hs₂ : 0 < Real.sin (x₂ / 2) := Real.sin_pos_of_pos_of_lt_pi hu₂0 (by linarith [Real.pi_pos])
  have hs_lt : Real.sin (x₁ / 2) < Real.sin (x₂ / 2) :=
    Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], hu₁p.le⟩
      ⟨by linarith [Real.pi_pos], hu₂p.le⟩
      hu12
  have hD₁ : 0 < Real.cos (x₁ / 2) ^ 2 + t ^ 2 * Real.sin (x₁ / 2) ^ 2 := adj_denom_pos t x₁ hx₁
  have hD₂ : 0 < Real.cos (x₂ / 2) ^ 2 + t ^ 2 * Real.sin (x₂ / 2) ^ 2 := adj_denom_pos t x₂ hx₂
  have hcs₁ : Real.cos (x₁ / 2) ^ 2 + Real.sin (x₁ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (x₁ / 2)
  have hcs₂ : Real.cos (x₂ / 2) ^ 2 + Real.sin (x₂ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (x₂ / 2)
  have hsq_lt : Real.sin (x₁ / 2) ^ 2 < Real.sin (x₂ / 2) ^ 2 := by nlinarith
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
  have hdiff : (Real.cos (x₁ / 2) ^ 2 + t ^ 2 * Real.sin (x₁ / 2) ^ 2) -
      (Real.cos (x₂ / 2) ^ 2 + t ^ 2 * Real.sin (x₂ / 2) ^ 2) =
      (1 - t ^ 2) * (Real.sin (x₂ / 2) ^ 2 - Real.sin (x₁ / 2) ^ 2) := by
    linarith [hcs₁, hcs₂]
  have hdiff_pos : 0 < (1 - t ^ 2) * (Real.sin (x₂ / 2) ^ 2 - Real.sin (x₁ / 2) ^ 2) :=
    mul_pos h1t2 (by linarith)
  have hD_lt : Real.cos (x₂ / 2) ^ 2 + t ^ 2 * Real.sin (x₂ / 2) ^ 2 <
      Real.cos (x₁ / 2) ^ 2 + t ^ 2 * Real.sin (x₁ / 2) ^ 2 := by linarith
  change -t / (Real.cos (x₂ / 2) ^ 2 + t ^ 2 * Real.sin (x₂ / 2) ^ 2) <
      -t / (Real.cos (x₁ / 2) ^ 2 + t ^ 2 * Real.sin (x₁ / 2) ^ 2)
  rw [neg_div, neg_div, neg_lt_neg_iff, div_lt_div_iff₀ hD₁ hD₂]
  nlinarith

private lemma strictConcave_of_deriv_anti {f f' : ℝ → ℝ} {S : Set ℝ}
    (hS : Convex ℝ S)
    (hderiv : ∀ x ∈ S, HasDerivAt f (f' x) x)
    (hanti : StrictAntiOn f' S) :
    StrictConcaveOn ℝ S f := by
  refine ⟨hS, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  wlog hlt : x < y generalizing x y a b
  · rcases lt_or_gt_of_ne hxy with h | h
    · exact absurd h hlt
    · simpa [add_comm] using this hy hx hxy.symm hb ha (by linarith) h
  let z := a • x + b • y
  have hz_eq : z = a * x + b * y := rfl
  have hzx_eq : z - x = b * (y - x) := by
    calc
      z - x = (a * x + b * y) - (a + b) * x := by rw [hz_eq, hab, one_mul]
      _ = b * (y - x) := by ring
  have hyz_eq : y - z = a * (y - x) := by
    calc
      y - z = (a + b) * y - (a * x + b * y) := by rw [hz_eq, hab, one_mul]
      _ = a * (y - x) := by ring
  have hxz : x < z := by
    have hbx : 0 < b * (y - x) := mul_pos hb (sub_pos.mpr hlt)
    linarith [hzx_eq]
  have hzy : z < y := by
    have hax : 0 < a * (y - x) := mul_pos ha (sub_pos.mpr hlt)
    linarith [hyz_eq]
  have hz_mem : z ∈ S := hS hx hy ha.le hb.le hab
  have hcont_xz : ContinuousOn f (Set.Icc x z) := fun u hu =>
    (hderiv u (hS.ordConnected.out hx hz_mem hu)).continuousAt.continuousWithinAt
  have hcont_zy : ContinuousOn f (Set.Icc z y) := fun u hu =>
    (hderiv u (hS.ordConnected.out hz_mem hy hu)).continuousAt.continuousWithinAt
  have hder_xz : ∀ u ∈ Set.Ioo x z, HasDerivAt f (f' u) u := fun u hu =>
    hderiv u (hS.ordConnected.out hx hz_mem (Set.Ioo_subset_Icc_self hu))
  have hder_zy : ∀ u ∈ Set.Ioo z y, HasDerivAt f (f' u) u := fun u hu =>
    hderiv u (hS.ordConnected.out hz_mem hy (Set.Ioo_subset_Icc_self hu))
  obtain ⟨ξ₁, hξ₁, hslope₁⟩ := exists_hasDerivAt_eq_slope f f' hxz hcont_xz hder_xz
  obtain ⟨ξ₂, hξ₂, hslope₂⟩ := exists_hasDerivAt_eq_slope f f' hzy hcont_zy hder_zy
  have hξ₁_S : ξ₁ ∈ S := hS.ordConnected.out hx hz_mem (Set.Ioo_subset_Icc_self hξ₁)
  have hξ₂_S : ξ₂ ∈ S := hS.ordConnected.out hz_mem hy (Set.Ioo_subset_Icc_self hξ₂)
  have hξ12 : ξ₁ < ξ₂ := hξ₁.2.trans hξ₂.1
  have hf' : f' ξ₂ < f' ξ₁ := hanti hξ₁_S hξ₂_S hξ12
  rw [hslope₁, hslope₂] at hf'
  have hzx_pos : 0 < z - x := by linarith
  have hyz_pos : 0 < y - z := by linarith
  have hmul : (f y - f z) * (z - x) < (f z - f x) * (y - z) := by
    rw [div_lt_div_iff₀ hyz_pos hzx_pos] at hf'
    exact hf'
  rw [hzx_eq, hyz_eq] at hmul
  have hyx_pos : 0 < y - x := by linarith
  have hmul' : (b * (f y - f z)) * (y - x) < (a * (f z - f x)) * (y - x) := by linarith
  have hcmp : b * (f y - f z) < a * (f z - f x) := lt_of_mul_lt_mul_right hmul' hyx_pos.le
  have hgap : 0 < a * (f z - f x) - b * (f y - f z) := sub_pos.mpr hcmp
  have hid : f z - (a * f x + b * f y) = a * (f z - f x) - b * (f y - f z) := by
    calc
      f z - (a * f x + b * f y) = (a + b) * f z - (a * f x + b * f y) := by rw [hab, one_mul]
      _ = a * (f z - f x) - b * (f y - f z) := by ring
  change a * f x + b * f y < f z
  linarith [hid, hgap]

end M171Work
open M171Work

theorem verifiedM171 (hM170 : M170) (hM178 : M178) : M171 := by
  intro t ht0 htq
  have hF : AngleFacts t := hM170 t ht0 htq
  have hC : AngleComparison t := hM178 t ht0 htq
  have ht1 : t < 1 := lt_trans hF.small (by norm_num)
  have hstrict : StrictConcaveOn ℝ (Set.Ioo 0 Real.pi) (adjacentAngle t) :=
    strictConcave_of_deriv_anti (convex_Ioo 0 Real.pi)
      (fun _ hx => adj_hasDerivAt ht0 hx) (adj_deriv_strictAnti ht0 ht1)
  refine ⟨hstrict, ?_⟩
  intro x hx
  have hfx : adjacentAngle t x ∈ Set.Ioo 0 Real.pi := hF.maps hx
  set m := (x + adjacentAngle t x) / 2
  have hm_eq : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • adjacentAngle t x = m := by
    dsimp only [m, smul_eq_mul]
    ring
  have hhalf_nonneg : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhalf_sum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hconc := hstrict.concaveOn.2 hx hfx hhalf_nonneg hhalf_nonneg hhalf_sum
  rw [hm_eq, smul_eq_mul, smul_eq_mul, hF.invol x hx] at hconc
  have hm_le : m ≤ adjacentAngle t m := by
    dsimp only [m]
    linarith
  have hm_mem : m ∈ Set.Ioo 0 Real.pi :=
    ⟨by dsimp [m]; linarith [hx.1, hfx.1], by dsimp [m]; linarith [hx.2, hfx.2]⟩
  have hm_le_rho : m ≤ rho t := by
    by_contra hgt
    rw [not_le] at hgt
    have hlt := hF.anti hC.rhoRange hm_mem hgt
    rw [hC.fixed] at hlt
    linarith
  dsimp only [m] at hm_le_rho
  linarith

end Sphere.Proofs
