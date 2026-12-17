import SphereTasks.Part2
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace Sphere.Proofs
open Sphere.Tasks

namespace M202Aux

lemma ae_pos_of_posMeasure {μ : Measure ℝ} (hμ : PosMeasure μ) :
    ∀ᵐ s ∂μ, 0 < s := by
  rw [ae_iff]
  have hset : {s : ℝ | ¬ 0 < s} = Set.Iic 0 := by
    ext s
    simp [not_lt]
  rw [hset]
  exact hμ.2.1

lemma pow_mul_expPot_le (n : ℕ) {b c s x : ℝ} (hbc : b < c) (hs : 0 < s) (hx : x ≤ b) :
    s ^ n * expPot s x ≤ ((n.factorial : ℝ) / (c - b) ^ n) * expPot s c := by
  have hδ : 0 < c - b := sub_pos.mpr hbc
  have hfacpos : 0 < (n.factorial : ℝ) := by positivity
  have hδkpos : 0 < (c - b) ^ n := pow_pos hδ n
  have hexp := Real.pow_div_factorial_le_exp ((c - b) * s)
    (mul_nonneg (le_of_lt hδ) (le_of_lt hs)) n
  have h1 : (c - b) ^ n * s ^ n ≤ (n.factorial : ℝ) * Real.exp ((c - b) * s) := by
    have := (div_le_iff₀ hfacpos).mp hexp
    rw [mul_pow] at this
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  have hpow : s ^ n ≤ ((n.factorial : ℝ) / (c - b) ^ n) * Real.exp ((c - b) * s) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδkpos]
    simpa [mul_comm, mul_left_comm, mul_assoc] using h1
  have hC : 0 ≤ (n.factorial : ℝ) / (c - b) ^ n := by positivity
  have h_exp_nonneg : 0 ≤ expPot s x := by
    unfold expPot
    exact (Real.exp_pos _).le
  calc
    s ^ n * expPot s x ≤
        (((n.factorial : ℝ) / (c - b) ^ n) * Real.exp ((c - b) * s)) * expPot s x :=
      mul_le_mul_of_nonneg_right hpow h_exp_nonneg
    _ = ((n.factorial : ℝ) / (c - b) ^ n) * (Real.exp ((c - b) * s) * expPot s x) := by
      ring
    _ ≤ ((n.factorial : ℝ) / (c - b) ^ n) * expPot s c := by
      apply mul_le_mul_of_nonneg_left _ hC
      unfold expPot
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hxb : c - b + x ≤ c := by linarith
      have hm := mul_le_mul_of_nonneg_left hxb (le_of_lt hs)
      nlinarith

lemma integrable_mul_expPot {μ : Measure ℝ} (hμ : PosMeasure μ) (k : ℕ)
    {t : ℝ} (ht : t < 1) :
    Integrable (fun s : ℝ => s ^ k * expPot s t) μ := by
  let c : ℝ := (t + 1) / 2
  have htc : t < c := by dsimp [c]; linarith
  have hc1 : c < 1 := by dsimp [c]; linarith
  let C : ℝ := (k.factorial : ℝ) / (c - t) ^ k
  refine Integrable.mono' (g := fun s => C * expPot s c)
    ((hμ.2.2 c hc1).const_mul C) ?_ ?_
  · exact (by unfold expPot; fun_prop : Continuous (fun s : ℝ => s ^ k * expPot s t)).aestronglyMeasurable
  · filter_upwards [ae_pos_of_posMeasure hμ] with s hs
    have hs0 : 0 ≤ s := le_of_lt hs
    have hb := pow_mul_expPot_le k htc hs le_rfl
    have h_exp_nonneg : 0 ≤ expPot s t := by
      unfold expPot
      exact (Real.exp_pos _).le
    have hnonneg : 0 ≤ s ^ k * expPot s t := mul_nonneg (pow_nonneg hs0 k) h_exp_nonneg
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact hb

lemma positive_Ioi {μ : Measure ℝ} (hμ : PosMeasure μ) :
    0 < μ (Set.Ioi (0 : ℝ)) := by
  have huniv_ne : μ Set.univ ≠ 0 := by
    intro h0
    apply hμ.1
    apply Measure.ext
    intro A _
    have hle0 : μ A ≤ μ Set.univ := measure_mono (Set.subset_univ A)
    have hle : μ A ≤ 0 := by simpa [h0] using hle0
    exact le_antisymm hle zero_le
  have hunion : (Set.Iic (0 : ℝ)) ∪ Set.Ioi (0 : ℝ) = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioi, Set.mem_univ, iff_true]
    by_cases hx : x ≤ 0
    · exact Or.inl hx
    · exact Or.inr (lt_of_not_ge hx)
  have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioi (0 : ℝ)) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [Set.mem_Iic, Set.mem_Ioi] at hx1 hx2
    linarith
  have heq : μ (Set.Ioi (0 : ℝ)) = μ Set.univ := by
    calc
      μ (Set.Ioi (0 : ℝ)) = μ (Set.Iic 0) + μ (Set.Ioi (0 : ℝ)) := by rw [hμ.2.1, zero_add]
      _ = μ (Set.Iic (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) := by
        rw [measure_union hdisj measurableSet_Ioi]
      _ = μ Set.univ := by rw [hunion]
  rw [heq]
  exact pos_iff_ne_zero.mpr huniv_ne

lemma integral_mul_expPot_pos {μ : Measure ℝ} (hμ : PosMeasure μ) (k : ℕ)
    {t : ℝ} (ht : t < 1) :
    0 < ∫ s, s ^ k * expPot s t ∂μ := by
  have hint := integrable_mul_expPot hμ k ht
  have hnonneg : 0 ≤ᵐ[μ] fun s : ℝ => s ^ k * expPot s t := by
    filter_upwards [ae_pos_of_posMeasure hμ] with s hs
    exact mul_nonneg (pow_nonneg (le_of_lt hs) k)
      (by unfold expPot; exact (Real.exp_pos _).le)
  rw [integral_pos_iff_support_of_nonneg_ae hnonneg hint]
  apply lt_of_lt_of_le (positive_Ioi hμ)
  apply measure_mono
  intro s hs
  simp only [Function.mem_support]
  have hspos : 0 < s ^ k := pow_pos hs k
  have hexp : 0 < expPot s t := by unfold expPot; exact Real.exp_pos _
  exact ne_of_gt (mul_pos hspos hexp)

lemma hasDerivAt_A {μ : Measure ℝ} (hμ : PosMeasure μ) (k : ℕ)
    {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun x : ℝ => ∫ s, s ^ k * expPot s x ∂μ)
      (∫ s, s ^ (k + 1) * expPot s t ∂μ) t := by
  let b : ℝ := (t + 1) / 2
  let c : ℝ := (b + 1) / 2
  have htb : t < b := by dsimp [b]; linarith
  have hb1 : b < 1 := by dsimp [b]; linarith
  have hbc : b < c := by dsimp [c]; linarith
  have hc1 : c < 1 := by dsimp [c]; linarith
  let C : ℝ := ((k + 1).factorial : ℝ) / (c - b) ^ (k + 1)
  have hmain : Integrable (fun s : ℝ => s ^ (k + 1) * expPot s t) μ ∧
      HasDerivAt (fun x : ℝ => ∫ s, s ^ k * expPot s x ∂μ)
        (∫ s, s ^ (k + 1) * expPot s t ∂μ) t := by
    refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := μ) (𝕜 := ℝ) (s := Set.Iio b) (bound := fun s : ℝ => C * expPot s c)
      (F := fun x s : ℝ => s ^ k * expPot s x)
      (F' := fun x s : ℝ => s ^ (k + 1) * expPot s x)
      (x₀ := t) (Iio_mem_nhds htb) ?_ ?_ ?_ ?_ ?_ ?_
    · filter_upwards with x
      exact (by unfold expPot; fun_prop : Continuous (fun s : ℝ => s ^ k * expPot s x)).aestronglyMeasurable
    · exact integrable_mul_expPot hμ k ht
    · exact (by unfold expPot; fun_prop : Continuous (fun s : ℝ => s ^ (k + 1) * expPot s t)).aestronglyMeasurable
    · filter_upwards [ae_pos_of_posMeasure hμ] with s hs x hx
      have hs0 : 0 ≤ s := le_of_lt hs
      have h_exp_nonneg : 0 ≤ expPot s x := by unfold expPot; exact (Real.exp_pos _).le
      have hnonneg : 0 ≤ s ^ (k + 1) * expPot s x := mul_nonneg (pow_nonneg hs0 (k + 1)) h_exp_nonneg
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      exact pow_mul_expPot_le (k + 1) hbc hs (le_of_lt hx)
    · simpa [C] using (hμ.2.2 c hc1).const_mul C
    · filter_upwards with s x _
      have hlin : HasDerivAt (fun y : ℝ => s * y) s x := by
        simpa using ((hasDerivAt_id x).const_mul s)
      have hexp : HasDerivAt (fun y : ℝ => Real.exp (s * y)) (Real.exp (s * x) * s) x := hlin.exp
      have hmul : HasDerivAt (fun y : ℝ => s ^ k * Real.exp (s * y))
          (s ^ k * (Real.exp (s * x) * s)) x := hexp.const_mul (s ^ k)
      have hfun : (fun y : ℝ => s ^ k * expPot s y) = fun y : ℝ => s ^ k * Real.exp (s * y) := by
        rfl
      rw [hfun, show s ^ (k + 1) * expPot s x = s ^ k * (Real.exp (s * x) * s) by
        unfold expPot
        rw [pow_succ]
        ring]
      exact hmul
  exact hmain.2

end M202Aux

open M202Aux

theorem verifiedM202 : M202 := by
  intro μ hμ k t ht
  let A : ℕ → ℝ → ℝ := fun j x => ∫ s, s ^ j * expPot s x ∂μ
  have hiter : ∀ (j : ℕ) {x : ℝ}, x < 1 → iteratedDeriv j (Laplace μ) x = A j x := by
    intro j
    induction j with
    | zero =>
        intro x _
        simp [A, Laplace]
    | succ j ih =>
        intro x hx
        rw [iteratedDeriv_succ]
        have heq : iteratedDeriv j (Laplace μ) =ᶠ[𝓝 x] A j := by
          filter_upwards [Iio_mem_nhds hx] with y hy
          exact ih hy
        rw [heq.deriv_eq, (hasDerivAt_A hμ j hx).deriv]
  have heq_nhds : iteratedDeriv k (Laplace μ) =ᶠ[𝓝 t] A k := by
    filter_upwards [Iio_mem_nhds ht] with y hy
    exact hiter k hy
  refine ⟨?_, ?_, ?_⟩
  · exact (hasDerivAt_A hμ k ht).differentiableAt.congr_of_eventuallyEq heq_nhds
  · exact hiter k ht
  · rw [hiter k ht]
    exact integral_mul_expPot_pos hμ k ht

end Sphere.Proofs
