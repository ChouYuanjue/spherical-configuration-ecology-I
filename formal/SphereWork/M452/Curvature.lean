import SphereTasks.Part4
import SphereWork.M452.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.Deriv.Pow

noncomputable section

open scoped BigOperators
open Sphere.Tasks Filter Topology

namespace Sphere.Proofs
namespace M452Curv

/-- Bernoulli comparison: `j * B^j ≤ (B/(A-B)) * A^j` for `0 < B < A`. -/
private lemma mul_pow_le_of_lt {A B : ℝ} (hB0 : 0 ≤ B) (hBA : B < A) (j : ℕ) :
    (j : ℝ) * B ^ j ≤ (B / (A - B)) * A ^ j := by
  rcases hB0.eq_or_lt with rfl | hBpos
  · cases j with
    | zero => simp
    | succ n => simp
  · have hAB : 0 < A - B := sub_pos.mpr hBA
    have hA : 0 < A := lt_trans hBpos hBA
    let δ : ℝ := (A - B) / B
    have hδ : 0 < δ := div_pos hAB hBpos
    have hratio : 1 + δ = A / B := by
      unfold δ
      field_simp [hBpos.ne']
      ring
    cases j with
    | zero => simp [div_nonneg hBpos.le hAB.le]
    | succ n =>
      have hbern : 1 + ((n + 1 : ℕ) : ℝ) * δ ≤ (1 + δ) ^ (n + 1) :=
        one_add_mul_le_pow (by linarith) (n + 1)
      have hpow : (1 + δ) ^ (n + 1) = A ^ (n + 1) / B ^ (n + 1) := by
        rw [hratio, div_pow]
      have hBpow : 0 < B ^ (n + 1) := pow_pos hBpos (n + 1)
      have hle : 1 + ((n + 1 : ℕ) : ℝ) * δ ≤ A ^ (n + 1) / B ^ (n + 1) := by
        rw [← hpow]; exact hbern
      rw [le_div_iff₀ hBpow] at hle
      have hδB : δ * B = A - B := by
        unfold δ
        field_simp [hBpos.ne']
      have h1 : ((n + 1 : ℕ) : ℝ) * δ * B ^ (n + 1) =
          ((n + 1 : ℕ) : ℝ) * (A - B) * B ^ n := by
        rw [pow_succ]
        calc ((n + 1 : ℕ) : ℝ) * δ * (B ^ n * B)
            = ((n + 1 : ℕ) : ℝ) * (δ * B) * B ^ n := by ring
          _ = ((n + 1 : ℕ) : ℝ) * (A - B) * B ^ n := by rw [hδB]
      have hBnonneg : 0 ≤ B ^ n := pow_nonneg hBpos.le n
      have hjn : ((n + 1 : ℕ) : ℝ) * (A - B) * B ^ n ≤ A ^ (n + 1) := by
        nlinarith [hle, h1, hBpow]
      have hmul := mul_le_mul_of_nonneg_right hjn hBpos.le
      have hBp : B ^ (n + 1) = B * B ^ n := by rw [pow_succ']
      rw [div_mul_eq_mul_div, le_div_iff₀ hAB]
      rw [hBp]
      nlinarith [hmul]

/-- If `c ≥ 0` and `∑ c j * A^j` converges, then `∑ j * c j * B^j` converges
for `0 ≤ B < A`. -/
lemma summable_mul_pow_deriv {c : ℕ → ℝ} (hc : ∀ j, 0 ≤ c j) {A B : ℝ}
    (hB0 : 0 ≤ B) (hBA : B < A) (hsum : Summable (fun (j : ℕ) => c j * A ^ j)) :
    Summable (fun (j : ℕ) => (j : ℝ) * c j * B ^ j) := by
  have hnonneg : ∀ j : ℕ, 0 ≤ (j : ℝ) * c j * B ^ j := by
    intro j; have := hc j; positivity
  have hbound : ∀ j : ℕ, (j : ℝ) * c j * B ^ j ≤
      (B / (A - B)) * (c j * A ^ j) := by
    intro j
    have h1 := mul_pow_le_of_lt hB0 hBA j
    have hc0 := hc j
    calc (j : ℝ) * c j * B ^ j = c j * ((j : ℝ) * B ^ j) := by ring
      _ ≤ c j * ((B / (A - B)) * A ^ j) :=
        mul_le_mul_of_nonneg_left h1 hc0
      _ = (B / (A - B)) * (c j * A ^ j) := by ring
  have hK : 0 ≤ B / (A - B) := div_nonneg hB0 (sub_pos.mpr hBA).le
  exact Summable.of_nonneg_of_le hnonneg hbound (hsum.mul_left (B / (A - B)))

/-- The derivative coefficients of a nonnegative power series are summable on a smaller
radius. -/
lemma summable_deriv_coeff {c : ℕ → ℝ} (hc : ∀ j : ℕ, 0 ≤ c j) {A B : ℝ}
    (hA : 0 < A) (hAB : A < B) (hsum : Summable (fun (j : ℕ) => c j * B ^ j)) :
    Summable (fun (j : ℕ) => ((j : ℝ) + 1) * c (j + 1) * A ^ j) := by
  have hAB' : 0 < B := lt_trans hA hAB
  have hshiftB : Summable (fun n : ℕ => c (n + 1) * B ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr hsum
  let K : ℝ := A / (B - A)
  have hK : 0 ≤ K := div_nonneg hA.le (sub_pos.mpr hAB).le
  have htail : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * c (n + 1) * A ^ (n + 1)) := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (hshiftB.mul_left K)
    · have := hc (n + 1); positivity
    · have h1 := mul_pow_le_of_lt hA.le hAB (n + 1)
      have hc0 := hc (n + 1)
      calc ((n + 1 : ℕ) : ℝ) * c (n + 1) * A ^ (n + 1)
          = c (n + 1) * (((n + 1 : ℕ) : ℝ) * A ^ (n + 1)) := by ring
        _ ≤ c (n + 1) * (K * B ^ (n + 1)) := by
          exact mul_le_mul_of_nonneg_left h1 hc0
        _ = K * (c (n + 1) * B ^ (n + 1)) := by ring
  have hscaled : Summable (fun n : ℕ => A⁻¹ * (((n + 1 : ℕ) : ℝ) * c (n + 1) * A ^ (n + 1))) :=
    htail.mul_left A⁻¹
  refine hscaled.congr (fun n => ?_)
  field_simp [hA.ne']
  push_cast
  ring

/-- Derivative of a power series with nonnegative coefficients at `x`, assuming
convergence at a larger radius `τ < 1` (so `1 + τ < 2`). -/
lemma hasDerivAt_powSeries {c : ℕ → ℝ} (hc : ∀ j, 0 ≤ c j) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hsum : Summable (fun (j : ℕ) => c j * (1 + τ) ^ j))
    {x : ℝ} (hx : |x| < τ) :
    HasDerivAt (fun y => ∑' (j : ℕ), c j * (1 + y) ^ j)
      (∑' (j : ℕ), ((j : ℝ) + 1) * c (j + 1) * (1 + x) ^ j) x := by
  let ρ : ℝ := (τ + |x|) / 2
  have hρ0 : 0 < ρ := by dsimp [ρ]; linarith [abs_nonneg x]
  have hxρ : |x| < ρ := by dsimp [ρ]; linarith
  have hρτ : ρ < τ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := lt_trans hρτ hτ1
  have honeρ : 0 < 1 + ρ := by linarith
  let A : ℝ := 1 + τ
  let B : ℝ := 1 + ρ
  have hA0 : 0 < A := by dsimp [A]; linarith
  have hB0 : 0 < B := by dsimp [B]; linarith
  have hB1 : 1 ≤ B := by dsimp [B]; linarith
  have hBA : B < A := by dsimp [A, B]; linarith
  -- summability of derivative bounds on [-ρ, ρ]
  have hder_sum : Summable (fun (j : ℕ) => (j : ℝ) * c j * B ^ j) :=
    summable_mul_pow_deriv hc hB0.le hBA hsum
  have hu_sum : Summable (fun (j : ℕ) => (j : ℝ) * c j * B ^ (j - 1)) := by
    refine Summable.of_nonneg_of_le (fun (j : ℕ) => ?_) (fun (j : ℕ) => ?_) hder_sum
    · have := hc j; positivity
    · by_cases hj : j = 0
      · simp [hj]
      · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
        have hpow : B ^ (j - 1) ≤ B ^ j := by
          exact pow_le_pow_right₀ hB1 (Nat.sub_le j 1)
        have hcj := hc j
        have hj0 : (0 : ℝ) ≤ j := by positivity
        have : (j : ℝ) * c j * B ^ (j - 1) ≤ (j : ℝ) * c j * B ^ j := by
          gcongr
        exact this
  -- summability at base point 0
  have hc_sum : Summable c := by
    refine Summable.of_nonneg_of_le (fun (j : ℕ) => hc j) (fun (j : ℕ) => ?_) hsum
    have hA1 : 1 ≤ A := by dsimp [A]; linarith
    have hpow : (1 : ℝ) ≤ A ^ j := one_le_pow₀ hA1
    have := hc j
    nlinarith
  -- derivative of each term
  have hg : ∀ (j : ℕ) (y : ℝ), HasDerivAt (fun z : ℝ => c j * (1 + z) ^ j)
      ((j : ℝ) * c j * (1 + y) ^ (j - 1)) y := by
    intro j y
    have hbase : HasDerivAt (fun z : ℝ => 1 + z) 1 y := by
      simpa using (hasDerivAt_id y).const_add (1 : ℝ)
    have hpow := (hasDerivAt_pow j (1 + y)).comp y hbase
    have hmul := hpow.const_mul (c j)
    convert hmul using 1
    · ext z; simp [Function.comp]
    · simp only [mul_one]
      ring
  have hbound : ∀ (j : ℕ) y, y ∈ Set.Ioo (-ρ) ρ →
      ‖(j : ℝ) * c j * (1 + y) ^ (j - 1)‖ ≤ (j : ℝ) * c j * B ^ (j - 1) := by
    intro j y hy
    have hy1 : -ρ < y := hy.1
    have hy2 : y < ρ := hy.2
    have hpos : 0 ≤ 1 + y := by linarith
    have hle : 1 + y ≤ B := by dsimp [B]; linarith
    have hn : 0 ≤ (j : ℝ) * c j := by have := hc j; positivity
    rw [Real.norm_of_nonneg (by positivity)]
    have hpow : (1 + y) ^ (j - 1) ≤ B ^ (j - 1) :=
      pow_le_pow_left₀ hpos hle (j - 1)
    exact mul_le_mul_of_nonneg_left hpow hn
  have h0mem : (0 : ℝ) ∈ Set.Ioo (-ρ) ρ := ⟨by linarith, hρ0⟩
  have hxmem : x ∈ Set.Ioo (-ρ) ρ := abs_lt.mp hxρ
  have hmain := hasDerivAt_tsum_of_isPreconnected (u := fun (j : ℕ) => (j : ℝ) * c j * B ^ (j - 1))
    hu_sum isOpen_Ioo isPreconnected_Ioo (fun j y _ => hg j y) hbound h0mem (by simpa using hc_sum) hxmem
  -- reindex the derivative series: j c_j y^(j-1) -> (n+1) c_(n+1) y^n
  let y : ℝ := 1 + x
  have hy0 : 0 < y := by
    dsimp [y]
    have : -1 < x := by linarith [abs_lt.mp hxρ |>.1]
    linarith
  have hyB : y ≤ B := by
    have hxlt : x < ρ := (abs_lt.mp hxρ).2
    dsimp [y, B]; linarith
  let u : ℕ → ℝ := fun j => (j : ℝ) * c j * y ^ (j - 1)
  have hu_summ : Summable u := by
    refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hu_sum
    · have := hc j; positivity
    · dsimp [u]
      by_cases hj : j = 0
      · simp [hj]
      · have hj0 : (0 : ℝ) ≤ j := by positivity
        have hcj := hc j
        have hpow : y ^ (j - 1) ≤ B ^ (j - 1) :=
          pow_le_pow_left₀ hy0.le hyB (j - 1)
        have : (j : ℝ) * c j * y ^ (j - 1) ≤ (j : ℝ) * c j * B ^ (j - 1) := by
          gcongr
        exact this
  have hu_has : HasSum u (∑' j, u j) := hu_summ.hasSum
  have hv_has : HasSum (fun (j : ℕ) => ((j : ℝ) + 1) * c (j + 1) * y ^ j) (∑' j, u j) := by
    have hshift := (hasSum_nat_add_iff' 1 (f := u) (g := ∑' j, u j)).mpr hu_has
    have hu0 : u 0 = 0 := by simp [u]
    have hsum0 : (∑ i ∈ Finset.range 1, u i) = 0 := by simp [hu0]
    rw [hsum0, sub_zero] at hshift
    convert hshift using 1
    ext n
    simp [u]
  have htsum_eq : (∑' (j : ℕ), (j : ℝ) * c j * y ^ (j - 1)) =
      ∑' (j : ℕ), ((j : ℝ) + 1) * c (j + 1) * y ^ j := by
    rw [← hu_has.tsum_eq]
    exact hv_has.tsum_eq.symm
  rw [htsum_eq] at hmain
  exact hmain

/-- Normalize the M401 series by removing the arbitrary constant term, and derive
pointwise values of `f`, `deriv f` and `iteratedDeriv 2 f` on `(-1,1)`. -/
lemma spectrum_series_data (hM401 : M401) {f : ℝ → ℝ} (hf : Spectrum f) :
    ∃ (c : ℕ → ℝ) (K : ℝ), (∀ j : ℕ, 0 ≤ c j) ∧ (c 0 = 0) ∧
      (∀ j : ℕ, 0 < j → 0 < c j) ∧
      (∀ t ∈ Set.Ico (-1 : ℝ) 1,
        HasSum (fun (j : ℕ) => c j * (1 + t) ^ j) (f t - K) ∧
        HasSum (fun (j : ℕ) => ((j : ℝ) + 1) * c (j + 1) * (1 + t) ^ j) (deriv f t)) ∧
      ∀ x : ℝ, |x| < 1 →
        HasDerivAt f (deriv f x) x ∧
        HasDerivAt (deriv f) (iteratedDeriv 2 f x) x ∧
        HasSum (fun (j : ℕ) => ((j : ℝ) + 1) * ((j : ℝ) + 2) * c (j + 2) * (1 + x) ^ j)
          (iteratedDeriv 2 f x) := by
  obtain ⟨c₀, hc₀pos, hsum₀⟩ := hM401 f hf
  let K : ℝ := c₀ 0
  let c : ℕ → ℝ := fun j => if j = 0 then 0 else c₀ j
  have hc0 : c 0 = 0 := by simp [c]
  have hc_nonneg : ∀ j : ℕ, 0 ≤ c j := by
    intro j
    dsimp [c]
    split_ifs with hj
    · simp
    · exact le_of_lt (hc₀pos j (by omega))
  have hc_pos : ∀ j : ℕ, 0 < j → 0 < c j := by
    intro j hj
    dsimp [c]
    simp only [show j ≠ 0 by omega, ↓reduceIte]
    exact hc₀pos j hj
  have hsum : ∀ t ∈ Set.Ico (-1 : ℝ) 1,
      HasSum (fun (j : ℕ) => c j * (1 + t) ^ j) (f t - K) ∧
      HasSum (fun (j : ℕ) => ((j : ℝ) + 1) * c (j + 1) * (1 + t) ^ j) (deriv f t) := by
    intro t ht
    constructor
    · have hsub := (hsum₀ t ht).1.sub (hasSum_ite_eq (0 : ℕ) (c₀ 0))
      convert hsub using 1
      · ext j
        dsimp [c]
        split_ifs with hj <;> simp [hj]
    · have hd := (hsum₀ t ht).2
      convert hd using 1
      ext j
      simp [c]
  refine ⟨c, K, hc_nonneg, hc0, hc_pos, hsum, ?_⟩
  intro x hx
  have hxI : x ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp hx
  have hxIco : x ∈ Set.Ico (-1 : ℝ) 1 := ⟨le_of_lt hxI.1, hxI.2⟩
  let τ : ℝ := (|x| + 1) / 2
  have hτ0 : 0 < τ := by dsimp [τ]; linarith [abs_nonneg x]
  have hτ1 : τ < 1 := by dsimp [τ]; linarith [abs_lt.mp hx |>.2]
  have hxτ : |x| < τ := by dsimp [τ]; linarith [abs_lt.mp hx |>.2]
  have hτIco : τ ∈ Set.Ico (-1 : ℝ) 1 := ⟨by linarith, hτ1⟩
  have hsum_c_τ : Summable (fun j : ℕ => c j * (1 + τ) ^ j) :=
    (hsum τ hτIco).1.summable
  have hder_tsum := hasDerivAt_powSeries hc_nonneg hτ0 hτ1 hsum_c_τ hxτ
  have htsum_deriv : (∑' (j : ℕ), ((j : ℝ) + 1) * c (j + 1) * (1 + x) ^ j) =
      deriv f x := (hsum x hxIco).2.tsum_eq
  have hder_f : HasDerivAt f (deriv f x) x := by
    rw [htsum_deriv] at hder_tsum
    have hfun : HasDerivAt (fun y => K + ∑' (j : ℕ), c j * (1 + y) ^ j)
        (deriv f x) x := hder_tsum.const_add K
    refine hfun.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hxI.1 hxI.2] with y hy
    have hyIco : y ∈ Set.Ico (-1 : ℝ) 1 := ⟨le_of_lt hy.1, hy.2⟩
    have hy_eq := (hsum y hyIco).1.tsum_eq
    linarith
  let d : ℕ → ℝ := fun j => ((j : ℝ) + 1) * c (j + 1)
  have hd_nonneg : ∀ j : ℕ, 0 ≤ d j := by
    intro j
    dsimp [d]
    have h1 : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
    exact mul_nonneg h1 (hc_nonneg (j + 1))
  have hd_series : ∀ t ∈ Set.Ico (-1 : ℝ) 1,
      HasSum (fun (j : ℕ) => d j * (1 + t) ^ j) (deriv f t) := by
    intro t ht
    simpa [d] using (hsum t ht).2
  let τ2 : ℝ := (τ + 1) / 2
  have hττ2 : τ < τ2 := by dsimp [τ2]; linarith
  have hτ2_1 : τ2 < 1 := by dsimp [τ2]; linarith
  have hτ2Ico : τ2 ∈ Set.Ico (-1 : ℝ) 1 := ⟨by linarith, hτ2_1⟩
  have hsum_c_τ2 : Summable (fun j : ℕ => c j * (1 + τ2) ^ j) :=
    (hsum τ2 hτ2Ico).1.summable
  have hsum_d_τ : Summable (fun j : ℕ => d j * (1 + τ) ^ j) := by
    have h := summable_deriv_coeff hc_nonneg (A := 1 + τ) (B := 1 + τ2)
      (by linarith) (by linarith) hsum_c_τ2
    simpa [d] using h
  have hder2_tsum := hasDerivAt_powSeries hd_nonneg hτ0 hτ1 hsum_d_τ hxτ
  have hderiv_eq : HasDerivAt (deriv f)
      (∑' (j : ℕ), ((j : ℝ) + 1) * d (j + 1) * (1 + x) ^ j) x := by
    refine hder2_tsum.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hxI.1 hxI.2] with y hy
    have hyIco : y ∈ Set.Ico (-1 : ℝ) 1 := ⟨le_of_lt hy.1, hy.2⟩
    exact (hd_series y hyIco).tsum_eq.symm
  have hiter : iteratedDeriv 2 f = deriv (deriv f) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hval : (∑' (j : ℕ), ((j : ℝ) + 1) * d (j + 1) * (1 + x) ^ j) =
      iteratedDeriv 2 f x := by
    rw [hiter, hderiv_eq.deriv]
  have hsum_d2 : Summable (fun j : ℕ => ((j : ℝ) + 1) * d (j + 1) * (1 + x) ^ j) := by
    have h := summable_deriv_coeff hd_nonneg (A := 1 + |x|) (B := 1 + τ)
      (by linarith [abs_nonneg x]) (by linarith) hsum_d_τ
    refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) h
    · have hd0 := hd_nonneg (j + 1)
      have hj : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
      have hp : 0 ≤ (1 + x) ^ j := pow_nonneg (by linarith [hxI.1]) j
      positivity
    · have hd0 := hd_nonneg (j + 1)
      have hj : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
      have hpos : 0 ≤ 1 + x := by linarith [hxI.1]
      have hle : 1 + x ≤ 1 + |x| := by linarith [le_abs_self x]
      have hpow : (1 + x) ^ j ≤ (1 + |x|) ^ j := pow_le_pow_left₀ hpos hle j
      have hfac : 0 ≤ ((j : ℝ) + 1) * d (j + 1) := mul_nonneg hj hd0
      exact mul_le_mul_of_nonneg_left hpow hfac
  refine ⟨hder_f, by rwa [← hval], ?_⟩
  have h2sum := hsum_d2.hasSum
  rw [hval] at h2sum
  convert h2sum using 1
  ext j
  dsimp [d]
  push_cast
  ring

end M452Curv
end Sphere.Proofs
