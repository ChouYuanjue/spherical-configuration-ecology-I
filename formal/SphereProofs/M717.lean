import SphereTasks.Part3
import SphereTasks.Part7
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

namespace Sphere.Proofs
open Sphere.Tasks

open scoped RealInnerProductSpace Topology
open Real Filter Classical
namespace M717Work
noncomputable section

private abbrev valid (x : ℝ) := -1 ≤ x ∧ x < 1
private abbrev positiveTail (c : ℕ → ℝ) := ∀ n, 0 < n → 0 ≤ c n
private abbrev expands (c : ℕ → ℝ) (f : ℝ → ℝ) :=
  ∀ x : ℝ, -1 ≤ x → x < 1 → HasSum (fun n => c n * (1+x)^n) (f x)

private noncomputable def term (c : ℕ → ℝ) (n : ℕ) (x : ℝ) :=
  (c n * n) * (1+x)^(n-1)

private lemma coefficient {c : ℕ → ℝ} (hc : positiveTail c) (n : ℕ) :
    0 ≤ c n * n := by
  by_cases h : n = 0
  · simp [h]
  · exact mul_nonneg (hc n (Nat.pos_of_ne_zero h)) (Nat.cast_nonneg _)

private lemma term_pos {c : ℕ → ℝ} (hc : positiveTail c) (n : ℕ) {x : ℝ} (hx : -1 ≤ x) :
    0 ≤ term c n x := mul_nonneg (coefficient hc _) (pow_nonneg (by linarith) _)

private lemma monomial_slope {c : ℕ → ℝ} (hc : positiveTail c) (n : ℕ)
    {x y : ℝ} (hx : -1 ≤ x) (hxy : x < y) :
    term c n x * (y-x) ≤ c n * (1+y)^n - c n * (1+x)^n ∧
    c n * (1+y)^n - c n * (1+x)^n ≤ term c n y * (y-x) := by
  by_cases hn : n = 0
  · simp [term, hn]
  have hcn := hc n (Nat.pos_of_ne_zero hn)
  have hx' : 1+x ∈ Set.Ici (0 : ℝ) := by change 0 ≤ 1+x; linarith
  have hy' : 1+y ∈ Set.Ici (0 : ℝ) := by change 0 ≤ 1+y; linarith
  have hl := (convexOn_pow n).le_slope_of_hasDerivAt hx' hy' (by linarith)
    (hasDerivAt_pow _ _)
  have hr := (convexOn_pow n).slope_le_of_hasDerivAt hx' hy' (by linarith)
    (hasDerivAt_pow _ _)
  rw [slope_def_field, add_sub_add_left_eq_sub] at hl hr
  have hl' := mul_le_mul_of_nonneg_left ((le_div_iff₀ (sub_pos.mpr hxy)).mp hl) hcn
  have hr' := mul_le_mul_of_nonneg_left ((div_le_iff₀ (sub_pos.mpr hxy)).mp hr) hcn
  unfold term
  constructor <;> linarith only [hl',hr']

-- A secant ending at R bounds the differentiated series uniformly below r < R.
private lemma uniform_bound {c : ℕ → ℝ} {f : ℝ → ℝ} (hc : positiveTail c) (hs : expands c f)
    {r : ℝ} (hr : valid r) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n x, x ∈ Set.Icc (-1 : ℝ) r → ‖term c n x‖ ≤ u n := by
  obtain ⟨R,hR,hR'⟩ := exists_between hr.2
  have hsR := hs R (hr.1.trans hR.le) hR'
  refine ⟨_, hsR.summable.abs.div_const (R-r), ?_⟩
  intro n x hx
  rw [Real.norm_of_nonneg (term_pos hc n hx.1)]
  apply (le_div_iff₀ (sub_pos.mpr hR)).2
  by_cases hn : n = 0
  · simp [hn, term]
  · have hp := hc n (Nat.pos_of_ne_zero hn)
    calc
      _ ≤ term c n x * (R-x) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left hx.2 _) (term_pos hc _ hx.1)
      _ ≤ c n * (1+R)^n - c n * (1+x)^n := (monomial_slope hc n hx.1 (hx.2.trans_lt hR)).1
      _ ≤ c n * (1+R)^n := sub_le_self _ (mul_nonneg hp (pow_nonneg (by linarith [hx.1]) _))
      _ ≤ _ := le_abs_self _

private noncomputable def series (c : ℕ → ℝ) (x : ℝ) := ∑' n, term c n x

private lemma series_sum {c : ℕ → ℝ} {f : ℝ → ℝ} (hc : positiveTail c) (hs : expands c f)
    {x : ℝ} (hx : valid x) : HasSum (fun n => term c n x) (series c x) := by
  obtain ⟨_,hu,hb⟩ := uniform_bound hc hs hx
  exact (Summable.of_norm_bounded hu fun n => hb n x ⟨hx.1,le_rfl⟩).hasSum

private lemma series_slope {c : ℕ → ℝ} {f : ℝ → ℝ} (hc : positiveTail c) (hs : expands c f)
    {x y : ℝ} (hx : valid x) (hy : valid y) (hxy : x < y) :
    series c x ≤ slope f x y ∧ slope f x y ≤ series c y := by
  rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxy), div_le_iff₀ (sub_pos.mpr hxy)]
  have hsub := (hs y hy.1 hy.2).sub (hs x hx.1 hx.2)
  exact ⟨hasSum_le (fun n => (monomial_slope hc n hx.1 hxy).1)
      ((series_sum hc hs hx).mul_right (y-x)) hsub,
    hasSum_le (fun n => (monomial_slope hc n hx.1 hxy).2)
      hsub ((series_sum hc hs hy).mul_right (y-x))⟩

private lemma right_derivative {c : ℕ → ℝ} {f : ℝ → ℝ}
    (hc : positiveTail c) (hs : expands c f) {x : ℝ} (hx : valid x) :
    HasDerivWithinAt f (series c x) (Set.Ici (-1)) x := by
  obtain ⟨r,hxr,hr⟩ := exists_between hx.2
  obtain ⟨_,hu,hb⟩ := uniform_bound hc hs ⟨hx.1.trans hxr.le,hr⟩
  have hcont : ContinuousOn (series c) (Set.Icc (-1) r) := by
    apply continuousOn_tsum _ hu hb
    intro n
    exact (continuous_const.mul ((continuous_const.add continuous_id).pow _)).continuousOn
  let L := 𝓝[Set.Ici (-1) \ {x}] x
  have hint : ∀ᶠ y in L, y ∈ Set.Icc (-1 : ℝ) r ∧ y ≠ x := by
    unfold L
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hxr)] with y hy hy'
    exact ⟨⟨hy.1, le_of_lt hy'⟩,hy.2⟩
  have ht : Tendsto (series c) L (𝓝 (series c x)) :=
    (hcont x ⟨hx.1,hxr.le⟩).mono_left (nhdsWithin_le_of_mem (hint.mono fun _ h => h.1))
  have hslope : ∀ᶠ y in L, min (series c y) (series c x) ≤ slope f x y ∧
      slope f x y ≤ max (series c y) (series c x) := by
    filter_upwards [hint] with y h
    have hy : valid y := ⟨h.1.1,h.1.2.trans_lt hr⟩
    rcases h.2.lt_or_gt with hl | hg
    · have hh := series_slope hc hs hy hx hl
      rw [slope_comm]
      exact ⟨min_le_of_left_le hh.1, le_max_of_le_right hh.2⟩
    · have hh := series_slope hc hs hx hy hg
      exact ⟨min_le_of_right_le hh.1, le_max_of_le_left hh.2⟩
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  have hmin := ht.min (tendsto_const_nhds (x := series c x))
  have hmax := ht.max (tendsto_const_nhds (x := series c x))
  rw [min_self] at hmin
  rw [max_self] at hmax
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hmax
    (hslope.mono fun _ h => h.1) (hslope.mono fun _ h => h.2)
private lemma paired {X : Points 7} {u : E} (hx : Configuration X) (h : Mirror X u) :
    ∃ σ, Paired X u σ := by
  have he (i : Fin 7) : reflection u (X i) ∈ Set.range X := by
    rw [←h.2]
    exact Set.mem_image_of_mem _ (Set.mem_range_self i)
  choose σ hσ using he
  have hs : Function.Surjective σ := by
    intro i
    have hi : X i ∈ reflection u '' Set.range X := h.2.symm ▸ Set.mem_range_self i
    obtain ⟨_,⟨j,rfl⟩,hj⟩ := hi
    exact ⟨j,hx.1 ((hσ j).trans hj)⟩
  exact ⟨Equiv.ofBijective σ (Finite.surjective_iff_bijective.mp hs),fun i => (hσ i).symm⟩

private lemma range_edge {X : Points 7} (hx : Configuration X) {i j : Fin 7} (h : i < j) :
    valid ⟪X i,X j⟫ := by
  have h₁ := abs_real_inner_le_norm (X i) (X j)
  rw [hx.2,hx.2,one_mul] at h₁
  have h₂ := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hx.1.ne h.ne)))
  rw [norm_sub_sq_real,hx.2,hx.2] at h₂
  exact ⟨(abs_le.mp h₁).1,by linarith⟩

private lemma stationary {X : Points 7} {f : ℝ → ℝ} (hf : ShiftSeries f)
    (hm : Minimum (dot f) X) (u : E) (σ : Equiv.Perm (Fin 7)) :
    PairedStationary f X u σ := by
  obtain ⟨c,h₁,h₂,h₃,h₄,hs⟩ := hf
  have hc : positiveTail c := by
    intro n hn
    by_cases h : 4 ≤ n
    · exact h₄ _ h
    · interval_cases n
      · exact h₁.le
      · exact h₂.le
      · exact h₃.le
  intro γ hγ hd hgood
  have he (i j : Fin 7) (h : i < j) :
      DifferentiableAt ℝ (fun t => f ⟪γ t i,γ t j⟫) 0 := by
    let g := fun t => ⟪γ t i,γ t j⟫
    have dg : DifferentiableAt ℝ g 0 :=
      (differentiableAt_pi.mp hd i).inner ℝ (differentiableAt_pi.mp hd j)
    have dom : ∀ᶠ t in 𝓝 (0:ℝ), g t ∈ Set.Ici (-1) := by
      filter_upwards [hgood] with t ht
      exact (range_edge ht.1 h).1
    have hg : valid (g 0) := by simpa only [g,hγ] using range_edge hm.1 h
    exact ((right_derivative hc hs hg).comp_hasDerivAt 0 dg.hasDerivAt dom).differentiableAt
  let F := fun t => Energy (dot f) (γ t)
  have dF : DifferentiableAt ℝ F 0 := by
    unfold F Energy dot
    apply DifferentiableAt.fun_sum
    intro i _
    exact DifferentiableAt.fun_sum fun j hj => he i j (Finset.mem_filter.mp hj).2
  have hmin : IsLocalMin F 0 := by
    filter_upwards [hgood] with t ht
    change Energy _ (γ 0) ≤ _
    rw [hγ]
    exact hm.2 _ ht.1
  exact dF.hasDerivAt.congr_deriv hmin.deriv_eq_zero

end
end M717Work
open M717Work

theorem verifiedM717 (hM716 : M716) (hM320 : M320) : M717 := by
  intro f X u hf hm hu hn
  obtain ⟨σ,hσ⟩ := paired hm.1 hu
  exact hM716 f X u σ hf hm.1 hu hn hσ (stationary hf hm u σ) (hm.2 _ hM320.1)

end Sphere.Proofs
