import SphereTasks.Part7
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace Sphere.Proofs
open Sphere.Tasks
open Filter
open scoped RealInnerProductSpace BigOperators Topology

namespace M711Work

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

private noncomputable def force (f : ℝ → ℝ) := derivWithin f (Set.Ici (-1))

private lemma force_data {f : ℝ → ℝ} (hf : ShiftSeries f) :
    (∀ x, valid x → HasDerivWithinAt f (force f x) (Set.Ici (-1)) x) ∧
    (∀ x, valid x → 0 < force f x) ∧
    (∀ x y, valid x → valid y → x < y → force f x < force f y) ∧
    ∀ x y z, valid x → valid y → valid z → x ≤ y → y < z →
      (force f y - force f x)*(z-y) ≤ (force f z - force f y)*(y-x) := by
  obtain ⟨c,h1,h2,h3,h4,hs⟩ := hf
  have hc : positiveTail c := by
    intro n hn
    by_cases h : 4 ≤ n
    · exact h4 _ h
    · interval_cases n
      · exact h1.le
      · exact h2.le
      · exact h3.le
  have he (x : ℝ) (hx : valid x) : force f x = series c x :=
    (right_derivative hc hs hx).derivWithin (uniqueDiffOn_Ici _ _ hx.1)
  have hsum (x : ℝ) (hx : valid x) : HasSum (fun n => term c n x) (force f x) := by
    rw [he x hx]
    exact series_sum hc hs hx
  refine ⟨fun x hx => by rw [he x hx]; exact right_derivative hc hs hx, ?_, ?_, ?_⟩
  · intro x hx
    rw [he x hx]
    exact (series_sum hc hs hx).summable.tsum_pos (fun n => term_pos hc n hx.1) 1
      (by simpa [term] using h1)
  · intro x y hx hy hxy
    refine hasSum_lt (i := 2) ?_ ?_ (hsum x hx) (hsum y hy)
    · intro n
      unfold term
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith [hx.1]) (by linarith) _) (coefficient hc _)
    · norm_num [term]
      exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  · intro x y z hx hy hz hxy hyz
    rcases hxy.eq_or_lt with heq | hlt
    · subst y
      simp
    apply hasSum_le _ (((hsum y hy).sub (hsum x hx)).mul_right (z-y))
      (((hsum z hz).sub (hsum y hy)).mul_right (y-x))
    intro n
    have hs' := (convexOn_pow (n-1)).slope_mono_adjacent
      (show 1+x ∈ Set.Ici (0:ℝ) from by change 0 ≤ 1+x; linarith [hx.1])
      (show 1+z ∈ Set.Ici (0:ℝ) from by change 0 ≤ 1+z; linarith [hz.1])
      (show 1+x < 1+y by linarith) (by linarith)
    rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub] at hs'
    have hh := mul_le_mul_of_nonneg_left
      ((div_le_div_iff₀ (sub_pos.mpr hlt) (sub_pos.mpr hyz)).mp hs') (coefficient hc n)
    unfold term
    linarith only [hh]

private lemma secant_bound {f : ℝ → ℝ} (hf : ShiftSeries f)
    {a b m h k d : ℝ} (hx : valid (-a)) (hy : valid (b-d)) (hz : valid (b+d))
    (he : h*force f (-a) + (m-k)*force f (b+d) - (m+k)*force f (b-d) = 0)
    (hd : 0 < d) (hk : 0 ≤ k) (hh : 2*k ≤ h) (ha : -a ≤ b-d) :
    m*d ≤ k*(a+b) := by
  obtain ⟨_,hp,hm,hc⟩ := force_data hf
  have h1 := hc _ _ _ hx hy hz ha (by linarith)
  have h2 := hm _ _ hy hz (by linarith)
  have h3 := mul_le_mul_of_nonneg_right hh (hp _ hx).le
  have h4 : m * (force f (b+d) - force f (b-d)) ≤
      k * (force f (b+d) + force f (b-d) - 2*force f (-a)) := by linarith
  apply le_of_mul_le_mul_right _ (sub_pos.mpr h2)
  linarith only [mul_le_mul_of_nonneg_right h4 hd.le, mul_le_mul_of_nonneg_left h1 hk]

private lemma flat_bound {f : ℝ → ℝ} (hf : ShiftSeries f)
    {a b m h k d : ℝ} (hy : valid (b-d)) (hz : valid (b+d))
    (he : h*force f (-a) + (m-k)*force f (b+d) - (m+k)*force f (b-d) = 0)
    (hh : h = 0) (hk : k = 0) (hm : 0 < m) : d = 0 := by
  have hstrict := (force_data hf).2.2.1
  subst h k
  have h1 : m * (force f (b+d) - force f (b-d)) = 0 := by linarith
  have h2 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hm.ne')
  rcases lt_trichotomy d 0 with hd | hd | hd
  · exact ((hstrict _ _ hz hy (by linarith)).ne h2).elim
  · exact hd
  · exact ((hstrict _ _ hy hz (by linarith)).ne h2.symm).elim

private noncomputable def equator (t : ℝ) := xyz (Real.cos t) (Real.sin t) 0
private noncomputable def turn (X : Points 7) (t : ℝ) : Points 7 :=
  fun i => if i = 0 then equator t else X i

private lemma equator_inner (x : E) (t : ℝ) :
    ⟪equator t,x⟫ = Real.cos t * x 0 + Real.sin t * x 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [RCLike.inner_apply, equator, xyz]
  ring

private lemma equator_unit (t : ℝ) : ‖equator t‖ = 1 := by
  have hs := equator_inner (equator t) t
  rw [real_inner_self_eq_norm_sq] at hs
  change ‖equator t‖^2 = Real.cos t * Real.cos t + Real.sin t * Real.sin t at hs
  nlinarith [Real.sin_sq_add_cos_sq t, norm_nonneg (equator t)]

private lemma equator_fixed (t : ℝ) : reflection mirrorNormal (equator t) = equator t := by
  rw [reflection, equator_inner]
  simp [mirrorNormal, xyz]

private lemma turn_zero {X : Points 7} (hx : X 0 = xyz 1 0 0) : turn X 0 = X := by
  funext i
  by_cases hi : i = 0 <;> simp [turn, equator, hi, hx]

private lemma turn_diff (X : Points 7) : DifferentiableAt ℝ (turn X) 0 := by
  apply differentiableAt_pi.mpr
  intro i
  by_cases hi : i = 0
  · simp only [turn, hi, ite_true]
    apply (differentiableAt_piLp 2).2
    intro a
    fin_cases a <;> simp [equator, xyz]
  · simp only [turn, hi, ite_false]
    exact differentiableAt_const _

private lemma turn_valid {X : Points 7} (hc : Configuration X) (hx : X 0 = xyz 1 0 0)
    {σ : Equiv.Perm (Fin 7)} (hp : Paired X mirrorNormal σ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Configuration (turn X t) ∧ Paired (turn X t) mirrorNormal σ := by
  have hs : σ 0 = 0 := by
    apply hc.1
    rw [← hp, hx]
    simpa [equator] using equator_fixed 0
  have hsep : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j : Fin 7, i ≠ j → turn X t i ≠ turn X t j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    · have ht := (turn_diff X).continuousAt.tendsto
      have hd := ((continuous_apply i).tendsto _ |>.comp ht).sub
        ((continuous_apply j).tendsto _ |>.comp ht)
      have hn : turn X 0 i - turn X 0 j ≠ 0 := by
        rw [turn_zero hx]
        exact sub_ne_zero.mpr (hc.1.ne hij)
      exact (hd.eventually_ne hn).mono fun t h _ => sub_ne_zero.mp h
  filter_upwards [hsep] with t h
  refine ⟨⟨fun i j e => by_contra fun hne => h i j hne e, ?_⟩, ?_⟩
  · intro i
    by_cases hi : i = 0 <;> simp [turn, hi, equator_unit, hc.2]
  · intro i
    by_cases hi : i = 0
    · simp [turn, hi, hs, equator_fixed]
    · have hne : σ i ≠ 0 := by rw [← hs]; exact σ.injective.ne hi
      simp only [turn, hi, hne, ite_false]
      exact hp i

private lemma valid_proj {X : Points 7} (hc : Configuration X) (hx : X 0 = xyz 1 0 0)
    {i : Fin 7} (hi : i ≠ 0) : valid (X i 0) := by
  have he : ⟪X 0, X i⟫ = X i 0 := by
    rw [hx]
    simpa [equator] using equator_inner (X i) 0
  have h := abs_real_inner_le_norm (X 0) (X i)
  rw [hc.2, hc.2, one_mul, he] at h
  have hn : X i 0 ≠ 1 := by
    rw [← he]
    exact fun hh => hi (hc.1 ((inner_eq_one_iff_of_norm_eq_one (hc.2 0) (hc.2 i)).mp hh)).symm
  exact ⟨(abs_le.mp h).1, lt_of_le_of_ne (abs_le.mp h).2 hn⟩

private lemma edge_deriv {f : ℝ → ℝ} (hf : ShiftSeries f) {x : E}
    (hu : ‖x‖ = 1) (hx : valid (x 0)) :
    HasDerivAt (fun t => f ⟪equator t,x⟫) (force f (x 0) * x 1) 0 := by
  let u := fun t => ⟪equator t,x⟫
  have h0 : u 0 = x 0 := by simp [u, equator_inner]
  have hd : HasDerivAt u (x 1) 0 := by
    have he : u = fun t => Real.cos t * x 0 + Real.sin t * x 1 := funext (equator_inner x)
    rw [he]
    simpa [Pi.add_def] using ((Real.hasDerivAt_cos 0).mul_const (x 0)).add
      ((Real.hasDerivAt_sin 0).mul_const (x 1))
  have hdom : ∀ᶠ t in 𝓝 (0 : ℝ), u t ∈ Set.Ici (-1) := by
    apply Eventually.of_forall
    intro t
    have h := abs_real_inner_le_norm (equator t) x
    rw [hu, equator_unit, one_mul] at h
    exact (abs_le.mp h).1
  have hg : HasDerivWithinAt f (force f (x 0)) (Set.Ici (-1)) (u 0) := by
    rw [h0]
    exact (force_data hf).1 _ hx
  exact hg.comp_hasDerivAt 0 hd hdom

private lemma angular_balance {f : ℝ → ℝ} (hf : ShiftSeries f) {X : Points 7}
    (hc : Configuration X) (hx : X 0 = xyz 1 0 0) (hp : pairedCritical f X) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => 0 < j), force f (X j 0) * X j 1 = 0 := by
  obtain ⟨σ,hσ,hs⟩ := hp
  have he := hs (turn X) (turn_zero hx) (turn_diff X) (turn_valid hc hx hσ)
  let J := Finset.univ.filter (fun j : Fin 7 => 0 < j)
  let F := fun t : ℝ => ∑ j ∈ J, f ⟪equator t,X j⟫
  have hd : HasDerivAt F (∑ j ∈ J, force f (X j 0) * X j 1) 0 := by
    apply HasDerivAt.fun_sum (A := fun j t => f ⟪equator t,X j⟫)
    intro j hj
    exact edge_deriv hf (hc.2 j) (valid_proj hc hx (Finset.mem_filter.mp hj).2.ne')
  let C := ∑ i ∈ (Finset.univ : Finset (Fin 7)).erase 0,
    ∑ j ∈ Finset.univ.filter (fun j => i < j), f ⟪X i,X j⟫
  have hE (t) : Energy (dot f) (turn X t) = F t + C := by
    unfold Energy dot
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 7))]
    congr 1
  exact ((hd.add_const C).congr_of_eventuallyEq (Eventually.of_forall hE)).unique he

end M711Work
open M711Work

theorem verifiedM711 : M711 := by
  intro f a b m h k d hf hc hp
  let X := oneFixed a b m h k d
  have hx : X 0 = xyz 1 0 0 := rfl
  have ha : valid (-a) := valid_proj hc hx (by decide : (1 : Fin 7) ≠ 0)
  have hb : valid (b+d) := valid_proj hc hx (by decide : (3 : Fin 7) ≠ 0)
  have hd : valid (b-d) := valid_proj hc hx (by decide : (5 : Fin 7) ≠ 0)
  have he : h*force f (-a) + (m-k)*force f (b+d) - (m+k)*force f (b-d) = 0 := by
    have ht := angular_balance hf hc hx hp
    norm_num [Finset.sum_filter, Fin.sum_univ_seven, oneFixed, pairPoint, pairBack, xyz] at ht
    linarith
  exact ⟨he, secant_bound hf ha hd hb he, flat_bound hf hd hb he⟩

end Sphere.Proofs
