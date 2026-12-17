import SphereTasks.Part1B
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter Set
namespace Sphere.Proofs
open Sphere.Tasks

namespace M126Aux
variable {n : ℕ}

/-! ### One-variable necessary conditions at an interior local minimum -/

/-- First-order condition: a local minimum at `0` forces the derivative to vanish. -/
private lemma localMin_deriv_eq_zero {e : ℝ → ℝ} {a : ℝ}
    (hmin : IsLocalMin e 0) (hd : HasDerivAt e a 0) : a = 0 :=
  IsLocalMin.hasDerivAt_eq_zero hmin hd

/-- Second-order condition at an interior local minimum: `e''(0) ≥ 0`. -/
private lemma localMin_second_deriv_nonneg {e : ℝ → ℝ} {a b : ℝ}
    (hmin : IsLocalMin e 0) (hd : HasDerivAt e a 0)
    (hdd : HasDerivAt (deriv e) b 0) : 0 ≤ b := by
  by_contra hb
  push Not at hb
  have ha0 : deriv e 0 = 0 := by
    rw [hd.deriv]; exact IsLocalMin.hasDerivAt_eq_zero hmin hd
  -- the slope of `deriv e` at `0` tends to `b < 0`
  have hslope : Tendsto (fun t : ℝ => t⁻¹ * (deriv e (0 + t) - deriv e 0))
      (𝓝[>] (0:ℝ)) (𝓝 b) := by
    simpa [smul_eq_mul] using hdd.tendsto_slope_zero_right
  have hlt : ∀ᶠ t in 𝓝[>] (0:ℝ), t⁻¹ * (deriv e (0 + t) - deriv e 0) < b/2 :=
    hslope.eventually_lt tendsto_const_nhds (by linarith)
  have hneg : ∀ᶠ t in 𝓝[>] (0:ℝ), deriv e t < 0 := by
    filter_upwards [hlt, self_mem_nhdsWithin] with t ht htpos
    have ht0 : (0:ℝ) < t := htpos
    rw [zero_add, ha0, sub_zero] at ht
    have h1 : t * (t⁻¹ * deriv e t) < t * (b/2) := mul_lt_mul_of_pos_left ht ht0
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt ht0), one_mul] at h1
    nlinarith
  rw [eventually_nhdsWithin_iff] at hneg
  obtain ⟨ε, hεpos, hε⟩ := Metric.eventually_nhds_iff.mp hneg
  obtain ⟨ε₂, hε₂pos, hε₂⟩ := Metric.eventually_nhds_iff.mp hmin
  set D : ℝ := min ε ε₂ / 2 with hD
  have hDpos : 0 < D := by
    rw [hD]; positivity
  have hDlt : D < ε := by
    rw [hD]; have := min_le_left ε ε₂; linarith
  have hDlt2 : D < ε₂ := by
    rw [hD]; have := min_le_right ε ε₂; linarith
  have hcont : ContinuousOn e (Icc 0 D) := by
    intro x hx
    have hx' := hx
    rw [mem_Icc] at hx'
    rcases eq_or_lt_of_le hx'.1 with h0 | hpos
    · rw [← h0]
      exact hd.differentiableAt.continuousAt.continuousWithinAt
    · have hdx : dist x 0 < ε := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hpos]; linarith [hx'.2]
      have hge : deriv e x < 0 := hε hdx (by show (0:ℝ) < x; exact hpos)
      exact (differentiableAt_of_deriv_ne_zero (ne_of_lt hge)).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn e (Icc 0 D) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont
    intro x hx
    rw [interior_Icc] at hx
    have hdx : dist x 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; linarith [hx.2]
    exact hε hdx hx.1
  have hltD : e D < e 0 := hanti (mem_Icc.mpr ⟨le_rfl, hDpos.le⟩)
    (mem_Icc.mpr ⟨hDpos.le, le_rfl⟩) hDpos
  have hle : e 0 ≤ e D := hε₂ (by rw [Real.dist_eq, sub_zero, abs_of_pos hDpos]; exact hDlt2)
  linarith

/-! ### Reindexing unordered edge sums -/

/-- Swapping the two orientations of an unordered pair sum. -/
private lemma sum_lt_swap {m : ℕ} (g : Fin m → Fin m → ℝ) :
    (∑ a : Fin m, ∑ b ∈ Finset.univ.filter (fun b => b < a), g a b) =
    (∑ a : Fin m, ∑ b ∈ Finset.univ.filter (fun b => a < b), g b a) := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]

/-- Splitting a sum over the complement of a point into the two strict halves. -/
private lemma sum_erase_split {m : ℕ} (a : Fin m) (h : Fin m → ℝ) :
    ∑ b ∈ Finset.univ.erase a, h b =
      (∑ b ∈ Finset.univ.filter (fun b => a < b), h b) +
      (∑ b ∈ Finset.univ.filter (fun b => b < a), h b) := by
  rw [← Finset.sum_union]
  · congr 1
    ext b
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨hb, _⟩
      rcases lt_or_gt_of_ne hb with h1 | h1
      · exact Or.inr h1
      · exact Or.inl h1
    · rintro (h1 | h1)
      · exact ⟨ne_of_gt h1, trivial⟩
      · exact ⟨ne_of_lt h1, trivial⟩
  · rw [Finset.disjoint_left]
    intro b hb1 hb2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb1 hb2
    exact absurd hb1 (not_lt.mpr hb2.le)

/-- The first variation written as a sum over all ordered pairs of distinct vertices. -/
private lemma firstVar_eq_erase {m : ℕ} (f : ℝ → ℝ) (X v : Points m) :
    firstVar f X v =
      ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, deriv f ⟪X a, X b⟫ * ⟪v a, X b⟫ := by
  have hterm : ∀ a b : Fin m, edgeD X v a b = ⟪v a, X b⟫ + ⟪v b, X a⟫ := by
    intro a b
    simp only [edgeD, real_inner_comm (X a) (v b)]
  have hstep : firstVar f X v = ∑ a : Fin m,
      ∑ b ∈ Finset.univ.filter (fun b => a < b),
        ((deriv f ⟪X a, X b⟫ * ⟪v a, X b⟫) +
          (deriv f ⟪X b, X a⟫ * ⟪v b, X a⟫)) := by
    rw [firstVar]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [hterm, mul_add, real_inner_comm (X b) (X a)]
  rw [hstep]
  have hsplit : (∑ a : Fin m, ∑ b ∈ Finset.univ.filter (fun b => a < b),
        ((deriv f ⟪X a, X b⟫ * ⟪v a, X b⟫) +
          (deriv f ⟪X b, X a⟫ * ⟪v b, X a⟫))) =
      (∑ a : Fin m, ∑ b ∈ Finset.univ.filter (fun b => a < b),
          deriv f ⟪X a, X b⟫ * ⟪v a, X b⟫) +
      (∑ a : Fin m, ∑ b ∈ Finset.univ.filter (fun b => a < b),
          deriv f ⟪X b, X a⟫ * ⟪v b, X a⟫) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_add_distrib]
  rw [hsplit, ← sum_lt_swap (fun a b => deriv f ⟪X a, X b⟫ * ⟪v a, X b⟫)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [sum_erase_split a (fun b => deriv f ⟪X a, X b⟫ * ⟪v a, X b⟫)]

/-- A velocity supported at a single vertex. -/
private lemma firstVar_single {m : ℕ} (f : ℝ → ℝ) (X : Points m) (i : Fin m) (w : E) :
    firstVar f X (fun l => if l = i then w else 0) =
      ∑ b ∈ Finset.univ.erase i, deriv f ⟪X i, X b⟫ * ⟪w, X b⟫ := by
  rw [firstVar_eq_erase]
  rw [Finset.sum_eq_single i]
  · apply Finset.sum_congr rfl
    intro b _
    simp
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    simp [ha]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- The projected force at a vertex is tangent to the sphere. -/
private lemma inner_X_projected {m : ℕ} {f : ℝ → ℝ} {X : Points m}
    (hX : ∀ i, ‖X i‖ = 1) (i : Fin m) :
    ⟪X i, ∑ j ∈ Finset.univ.erase i, deriv f ⟪X i, X j⟫ • (X j - ⟪X i, X j⟫ • X i)⟫ = 0 := by
  rw [inner_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hX i]
  ring

/-- The squared projected force is the pairing of the force with itself. -/
private lemma norm_sq_projected {m : ℕ} {f : ℝ → ℝ} {X : Points m}
    (hX : ∀ i, ‖X i‖ = 1) (i : Fin m) :
    ‖∑ j ∈ Finset.univ.erase i, deriv f ⟪X i, X j⟫ • (X j - ⟪X i, X j⟫ • X i)‖ ^ 2 =
    ∑ b ∈ Finset.univ.erase i, deriv f ⟪X i, X b⟫ *
      ⟪∑ j ∈ Finset.univ.erase i,
        deriv f ⟪X i, X j⟫ • (X j - ⟪X i, X j⟫ • X i), X b⟫ := by
  set u : E := ∑ j ∈ Finset.univ.erase i,
    deriv f ⟪X i, X j⟫ • (X j - ⟪X i, X j⟫ • X i) with hu
  have horth : ⟪u, X i⟫ = 0 := by
    rw [real_inner_comm]; exact inner_X_projected hX i
  set W : E := ∑ j ∈ Finset.univ.erase i, deriv f ⟪X i, X j⟫ • X j with hW
  set c : ℝ := ∑ j ∈ Finset.univ.erase i, deriv f ⟪X i, X j⟫ * ⟪X i, X j⟫ with hc
  have huW : u = W - c • X i := by
    rw [hu, hW, hc, Finset.sum_smul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_sub, smul_smul]
  have h1 : (∑ b ∈ Finset.univ.erase i, deriv f ⟪X i, X b⟫ * ⟪u, X b⟫) = ⟪u, W⟫ := by
    rw [hW, inner_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [real_inner_smul_right]
  have h2 : ⟪u, W⟫ = ‖u‖ ^ 2 := by
    have : W = u + c • X i := by rw [huW]; abel
    rw [this, inner_add_right, real_inner_smul_right, horth, mul_zero, add_zero,
      real_inner_self_eq_norm_sq]
  exact (h1.trans h2).symm

/-- The first variation in the direction of the projected force equals its squared norm. -/
private lemma firstVar_single_projected {m : ℕ} {f : ℝ → ℝ} {X : Points m}
    (hX : ∀ i, ‖X i‖ = 1) (i : Fin m) :
    firstVar f X (fun l => if l = i then
        (∑ j ∈ Finset.univ.erase i, deriv f ⟪X i, X j⟫ • (X j - ⟪X i, X j⟫ • X i))
      else 0) =
      ‖∑ j ∈ Finset.univ.erase i, deriv f ⟪X i, X j⟫ • (X j - ⟪X i, X j⟫ • X i)‖ ^ 2 := by
  rw [firstVar_single]
  exact (norm_sq_projected hX i).symm

end M126Aux

theorem verifiedM126 (hM125 : M125) : M126 := by
  intro n f X hf hmin
  obtain ⟨hConfig, hglob⟩ := hmin
  -- the one-variable energy along a great-circle path
  have hminE : ∀ v, Tangent X v →
      IsLocalMin (fun s => Energy (dot f) (sphericalPath X v s)) 0 := by
    intro v hv
    have hconf := (hM125 n f X v hf hConfig hv).1
    have h0 : Energy (dot f) (sphericalPath X v 0) = Energy (dot f) X := by
      congr 1
      funext i
      simp [sphericalPath]
    filter_upwards [hconf] with s hs
    rw [h0]
    exact hglob _ hs
  have hd1 : ∀ v, Tangent X v →
      HasDerivAt (fun s => Energy (dot f) (sphericalPath X v s)) (firstVar f X v) 0 :=
    fun v hv => (hM125 n f X v hf hConfig hv).2.1
  have hd2 : ∀ v, Tangent X v →
      HasDerivAt (deriv (fun s => Energy (dot f) (sphericalPath X v s)))
        (secondVar f X v) 0 :=
    fun v hv => (hM125 n f X v hf hConfig hv).2.2
  have hstat : Stationary f X := fun v hv =>
    M126Aux.localMin_deriv_eq_zero (hminE v hv) (hd1 v hv)
  refine ⟨hstat, fun v hv =>
    M126Aux.localMin_second_deriv_nonneg (hminE v hv) (hd1 v hv) (hd2 v hv), ?_⟩
  intro i
  have htan : Tangent X (fun l => if l = i then
      (∑ j ∈ Finset.univ.erase i,
        deriv f ⟪X i, X j⟫ • (X j - ⟪X i, X j⟫ • X i)) else 0) := by
    intro l
    by_cases hl : l = i
    · rw [hl]
      simpa using M126Aux.inner_X_projected (f := f) hConfig.2 i
    · simp [hl]
  have hzero := hstat _ htan
  rw [M126Aux.firstVar_single_projected (f := f) hConfig.2 i] at hzero
  exact norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hzero)

end Sphere.Proofs
