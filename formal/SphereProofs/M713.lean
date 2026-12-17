import SphereTasks.Part7
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace Sphere.Proofs
open Sphere.Tasks
open Filter
open scoped RealInnerProductSpace Topology

set_option maxHeartbeats 1600000

namespace M713Work

private lemma inner3 (x y : E) : ⟪x,y⟫ = x 0*y 0+x 1*y 1+x 2*y 2 := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp [RCLike.inner_apply,conj_trivial,mul_comm]

private lemma xyz_eta (p : E) : xyz (p 0) (p 1) (p 2) = p := by
  ext i
  fin_cases i <;> rfl

private lemma dotN (p : E) : ⟪p,mirrorNormal⟫ = p 2 := by
  rw [inner3]
  change p 0*0+p 1*0+p 2*1=p 2
  ring

private lemma normN : ‖mirrorNormal‖ = 1 := by
  have h := dotN mirrorNormal
  rw [real_inner_self_eq_norm_sq] at h
  change ‖mirrorNormal‖^2=1 at h
  nlinarith [norm_nonneg mirrorNormal]

private lemma normalize (u : E) (hu : ‖u‖=1) : ∃ Q : O, Q u = mirrorNormal :=
  ⟨(ℝ ∙ (u-mirrorNormal))ᗮ.reflection, Submodule.reflection_sub (hu.trans normN.symm)⟩

private noncomputable def flipZ := reflection mirrorNormal

private lemma flipXYZ (x y z : ℝ) : flipZ (xyz x y z) = xyz x y (-z) := by
  unfold flipZ reflection
  rw [dotN]
  ext i
  fin_cases i <;> simp [mirrorNormal,xyz]; ring

private lemma flipTwice (x : E) : flipZ (flipZ x) = x := by
  rw [← xyz_eta x,flipXYZ,flipXYZ,neg_neg]

private lemma flip3 (x : E) : flipZ x 2 = -x 2 := by
  rw [← xyz_eta x,flipXYZ]
  rfl

private lemma flipFix (x : E) : flipZ x = x ↔ x 2 = 0 := by
  constructor
  · intro h
    have he := flip3 x
    rw [h] at he
    linarith
  · intro h
    rw [← xyz_eta x,flipXYZ,h,neg_zero]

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

private noncomputable def chord (X W : Points 7) (t : ℝ) (i : Fin 7) :=
  X i + t • W i
private noncomputable def path (X W : Points 7) (t : ℝ) (i : Fin 7) :=
  ‖chord X W t i‖⁻¹ • chord X W t i
private noncomputable def speed (X W : Points 7) (i : Fin 7) :=
  W i - ⟪X i,W i⟫ • X i

private lemma startPath {X : Points 7} (hc : Configuration X) (W : Points 7) :
    path X W 0 = X := by
  funext i
  simp [path,chord,hc.2]

private lemma chordDeriv (X W : Points 7) (i : Fin 7) :
    HasDerivAt (fun t => chord X W t i) (W i) 0 := by
  simpa [chord,Pi.smul_def] using
    (((hasDerivAt_id' (0:ℝ)).fun_smul (hasDerivAt_const _ (W i))).const_add (X i))

private lemma pathDeriv {X : Points 7} (hc : Configuration X) (W : Points 7) (i : Fin 7) :
    HasDerivAt (fun t => path X W t i) (speed X W i) 0 := by
  have hd := chordDeriv X W i
  have hnorm : HasDerivAt (fun t => ‖chord X W t i‖) ⟪X i,W i⟫ 0 := by
    have hs := hd.norm_sq.sqrt (by simp [chord,hc.2])
    simpa [Real.sqrt_sq (norm_nonneg _),chord, hc.2] using hs
  have hi : HasDerivAt (fun t => ‖chord X W t i‖⁻¹) (-⟪X i,W i⟫) 0 := by
    apply (hnorm.inv (by simp [chord,hc.2])).congr_deriv
    simp [chord,hc.2]
  simpa [chord,path,speed,sub_eq_add_neg,hc.2] using hi.fun_smul hd

private lemma flipNorm (p : E) : ‖flipZ p‖=‖p‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  unfold flipZ reflection
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,normN,mul_one,Real.norm_eq_abs,sq_abs]
  ring

private lemma admissible {X W : Points 7} {σ : Equiv.Perm (Fin 7)}
    (hc : Configuration X) (hp : Paired X mirrorNormal σ) (hw : Paired W mirrorNormal σ) :
    ∀ᶠ t in 𝓝 (0:ℝ), Configuration (path X W t) ∧ Paired (path X W t) mirrorNormal σ := by
  have hsep : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i j : Fin 7, i ≠ j → path X W t i ≠ path X W t j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i=j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    have hd := (pathDeriv hc W i).continuousAt.sub (pathDeriv hc W j).continuousAt
    have hn : path X W 0 i - path X W 0 j ≠ 0 := by
      rw [startPath hc]
      exact sub_ne_zero.mpr (hc.1.ne hij)
    exact (hd.eventually_ne hn).mono fun t h _ => sub_ne_zero.mp h
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, chord X W t i ≠ 0 := by
    apply eventually_all.mpr
    intro i
    apply (chordDeriv X W i).continuousAt.eventually_ne
    simpa [chord] using (norm_pos_iff.mp (show 0 < ‖X i‖ by rw [hc.2]; norm_num))
  filter_upwards [hsep,hn] with t hs hn
  refine ⟨⟨fun i j e => by_contra fun hne => hs i j hne e,?_⟩,?_⟩
  · intro i
    unfold path
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hn i))]
  · intro i
    have he : flipZ (chord X W t i) = chord X W t (σ i) := by
      unfold chord flipZ
      rw [← hp, ← hw]
      unfold reflection
      rw [inner_add_left,real_inner_smul_left]
      module
    unfold path
    rw [← he,flipNorm]
    unfold flipZ reflection
    rw [real_inner_smul_left]
    module

private lemma edgeValid {X : Points 7} (hc : Configuration X)
    {i j : Fin 7} (h : i < j) : valid ⟪X i,X j⟫ := by
  have he := abs_real_inner_le_norm (X i) (X j)
  rw [hc.2 i,hc.2 j,one_mul] at he
  have hn : ⟪X i,X j⟫ ≠ 1 := fun e =>
    h.ne (hc.1 ((inner_eq_one_iff_of_norm_eq_one (hc.2 i) (hc.2 j)).mp e))
  exact ⟨(abs_le.mp he).1,lt_of_le_of_ne (abs_le.mp he).2 hn⟩

private noncomputable def rowForce (f : ℝ → ℝ) (X W : Points 7) (i j : Fin 7) :=
  force f ⟪X i,X j⟫ * edgeD X (speed X W) i j

private lemma pathEnergy {X W : Points 7} {σ : Equiv.Perm (Fin 7)}
    {f : ℝ → ℝ} (hf : ShiftSeries f)
    (hc : Configuration X) (hp : Paired X mirrorNormal σ) (hw : Paired W mirrorNormal σ) :
    HasDerivAt (fun t => Energy (dot f) (path X W t))
      (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), rowForce f X W i j) 0 := by
  apply HasDerivAt.fun_sum (A := fun i t =>
    ∑ j ∈ Finset.univ.filter (fun j => i < j), f ⟪path X W t i, path X W t j⟫)
  intro i _
  apply HasDerivAt.fun_sum (A := fun j t => f ⟪path X W t i, path X W t j⟫)
  intro j hj
  let g (t : ℝ) := ⟪path X W t i,path X W t j⟫
  have hg : HasDerivAt g (edgeD X (speed X W) i j) 0 := by
    apply ((pathDeriv hc W i).inner ℝ (pathDeriv hc W j)).congr_deriv
    rw [startPath hc]
    exact add_comm _ _
  have h0 : g 0 = ⟪X i,X j⟫ := by unfold g; rw [startPath hc]
  have hd : HasDerivWithinAt f (force f ⟪X i,X j⟫) (Set.Ici (-1)) (g 0) := by
    rw [h0]
    exact (force_data hf).1 _ (edgeValid hc (Finset.mem_filter.mp hj).2)
  have hr : ∀ᶠ t in 𝓝 (0:ℝ), g t ∈ Set.Ici (-1) := by
    filter_upwards [admissible hc hp hw] with t ht
    have h := abs_real_inner_le_norm (path X W t i) (path X W t j)
    rw [ht.1.2 i,ht.1.2 j,one_mul] at h
    exact (abs_le.mp h).1
  exact hd.comp_hasDerivAt 0 hg hr

private lemma criticalVariation {f : ℝ → ℝ} {X W : Points 7}
    (hf : ShiftSeries f) (hc : Configuration X) (hp : pairedCritical f X)
    (hw : ∀ σ, Paired X mirrorNormal σ → Paired W mirrorNormal σ) :
    (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), rowForce f X W i j) = 0 := by
  obtain ⟨σ,he,hs⟩ := hp
  have hd : DifferentiableAt ℝ (path X W) 0 :=
    differentiableAt_pi.mpr fun i => (pathDeriv hc W i).differentiableAt
  exact (pathEnergy hf hc he (hw σ he)).unique
    (hs (path X W) (startPath hc W) hd (admissible hc he (hw σ he)))

-- Upper representatives of the three pairs are (-a,h,r), (x,y,u), (w,-z,v).
private structure Frame where
  a : ℝ
  h : ℝ
  x : ℝ
  y : ℝ
  w : ℝ
  z : ℝ
  r : ℝ
  u : ℝ
  v : ℝ

private noncomputable def Frame.pts (s : Frame) : Points 7 :=
  ![xyz 1 0 0, xyz (-s.a) s.h s.r,xyz (-s.a) s.h (-s.r),
    xyz s.x s.y s.u,xyz s.x s.y (-s.u), xyz s.w (-s.z) s.v,xyz s.w (-s.z) (-s.v)]

private noncomputable def Frame.Ym (s : Frame) := 1-2*s.u^2
private noncomputable def Frame.Yp (s : Frame) := 1-2*s.v^2
private noncomputable def Frame.Z (s : Frame) := s.x*s.w-s.y*s.z+s.u*s.v
private noncomputable def Frame.D (s : Frame) := s.x*s.w-s.y*s.z-s.u*s.v
private noncomputable def Frame.Pp (s : Frame) := -s.a*s.x+s.h*s.y+s.r*s.u
private noncomputable def Frame.Np (s : Frame) := -s.a*s.x+s.h*s.y-s.r*s.u
private noncomputable def Frame.Pm (s : Frame) := -s.a*s.w-s.h*s.z+s.r*s.v
private noncomputable def Frame.Nm (s : Frame) := -s.a*s.w-s.h*s.z-s.r*s.v

private noncomputable def Frame.Up (s : Frame) (g : ℝ → ℝ) := g s.Pp + g s.Np
private noncomputable def Frame.Um (s : Frame) (g : ℝ → ℝ) := g s.Pm + g s.Nm
private noncomputable def Frame.U0 (s : Frame) (g : ℝ → ℝ) := g s.Z + g s.D
private noncomputable def Frame.Vp (s : Frame) (g : ℝ → ℝ) := g s.Pp - g s.Np
private noncomputable def Frame.Vm (s : Frame) (g : ℝ → ℝ) := g s.Pm - g s.Nm
private noncomputable def Frame.V0 (s : Frame) (g : ℝ → ℝ) := g s.Z - g s.D

private structure Unit (s : Frame) : Prop where
  r2 : s.a^2+s.h^2+s.r^2=1
  u2 : s.x^2+s.y^2+s.u^2=1
  v2 : s.w^2+s.z^2+s.v^2=1

private structure Law (g : ℝ → ℝ) : Prop where
  pos : ∀ x, valid x → 0 < g x
  mono : ∀ x y, valid x → valid y → x < y → g x < g y
  sec : ∀ x y z, valid x → valid y → valid z → x ≤ y → y < z →
      (g y - g x)*(z-y) ≤ (g z - g y)*(y-x)

private structure Valid (s : Frame) : Prop where
  a : valid (-s.a)
  x : valid s.x
  w : valid s.w
  Ym : valid s.Ym
  Yp : valid s.Yp
  Z : valid s.Z
  D : valid s.D
  Pp : valid s.Pp
  Np : valid s.Np
  Pm : valid s.Pm
  Nm : valid s.Nm

private noncomputable def raw (dx dy du dw dz dv : ℝ) : Points 7 :=
  ![xyz 0 0 0,xyz 0 0 0,xyz 0 0 0,
    xyz dx dy du,xyz dx dy (-du),xyz dw (-dz) dv,xyz dw (-dz) (-dv)]

private noncomputable def Frame.total (s : Frame) (g : ℝ → ℝ) (dx dy du dw dz dv : ℝ) :=
  g s.x * dx + g s.w * dw + (-s.a*dx+s.h*dy)*s.Up g + s.r*du*s.Vp g +
    (-s.a*dw-s.h*dz)*s.Um g + s.r*dv*s.Vm g +
    (s.w*dx+s.x*dw-s.z*dy-s.y*dz)*s.U0 g + (s.v*du+s.u*dv)*s.V0 g -
    2*(s.u*du*g s.Ym + s.v*dv*g s.Yp)

private def Stationary (s : Frame) (g : ℝ → ℝ) : Prop :=
  ∀ dx dy du dw dz dv : ℝ, s.x*dx+s.y*dy+s.u*du=0 → s.w*dw+s.z*dz+s.v*dv=0 →
    s.total g dx dy du dw dz dv = 0

private lemma xyzDot (a b c x y z : ℝ) :
    ⟪xyz a b c,xyz x y z⟫ = a*x+b*y+c*z := inner3 _ _

private lemma unitOf {s : Frame} (hc : Configuration s.pts) : Unit s := by
  have h (i : Fin 7) : ⟪s.pts i,s.pts i⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq,hc.2 i,one_pow]
  have hr := h 1
  have hu := h 3
  have hv := h 5
  change ⟪xyz (-s.a) s.h s.r,xyz (-s.a) s.h s.r⟫ = 1 at hr
  change ⟪xyz s.x s.y s.u,xyz s.x s.y s.u⟫ = 1 at hu
  change ⟪xyz s.w (-s.z) s.v,xyz s.w (-s.z) s.v⟫ = 1 at hv
  rw [xyzDot] at hr hu hv
  constructor <;> linarith

private lemma pairedRaw {s : Frame} (hc : Configuration s.pts)
    {σ : Equiv.Perm (Fin 7)} (hp : Paired s.pts mirrorNormal σ)
    (dx dy du dw dz dv : ℝ) : Paired (raw dx dy du dw dz dv) mirrorNormal σ := by
  let e : Fin 7 → Fin 7 := ![0,2,1,4,3,6,5]
  have he (i : Fin 7) : σ i = e i := by
    apply hc.1
    rw [← hp]
    change flipZ (s.pts i) = _
    fin_cases i <;> simp [e,Frame.pts,flipXYZ]
  intro i
  rw [he]
  change flipZ _=_
  fin_cases i <;> simp [e,raw,flipXYZ]

private lemma rawSpeed {s : Frame} {dx dy du dw dz dv : ℝ}
    (h1 : s.x*dx+s.y*dy+s.u*du=0) (h2 : s.w*dw+s.z*dz+s.v*dv=0) :
    speed s.pts (raw dx dy du dw dz dv) = raw dx dy du dw dz dv := by
  funext i
  have hz : ⟪s.pts i,raw dx dy du dw dz dv i⟫=0 := by
    fin_cases i <;> simp [Frame.pts,raw,xyzDot] <;> linarith
  rw [speed,hz,zero_smul,sub_zero]

private structure Table (s : Frame) : Prop where
  h01 : ⟪s.pts 0,s.pts 1⟫=-s.a
  h02 : ⟪s.pts 0,s.pts 2⟫=-s.a
  h03 : ⟪s.pts 0,s.pts 3⟫=s.x
  h04 : ⟪s.pts 0,s.pts 4⟫=s.x
  h05 : ⟪s.pts 0,s.pts 5⟫=s.w
  h06 : ⟪s.pts 0,s.pts 6⟫=s.w
  h12 : ⟪s.pts 1,s.pts 2⟫=1-2*s.r^2
  h34 : ⟪s.pts 3,s.pts 4⟫=s.Ym
  h56 : ⟪s.pts 5,s.pts 6⟫=s.Yp
  h13 : ⟪s.pts 1,s.pts 3⟫=s.Pp
  h24 : ⟪s.pts 2,s.pts 4⟫=s.Pp
  h14 : ⟪s.pts 1,s.pts 4⟫=s.Np
  h23 : ⟪s.pts 2,s.pts 3⟫=s.Np
  h15 : ⟪s.pts 1,s.pts 5⟫=s.Pm
  h26 : ⟪s.pts 2,s.pts 6⟫=s.Pm
  h16 : ⟪s.pts 1,s.pts 6⟫=s.Nm
  h25 : ⟪s.pts 2,s.pts 5⟫=s.Nm
  h35 : ⟪s.pts 3,s.pts 5⟫=s.Z
  h46 : ⟪s.pts 4,s.pts 6⟫=s.Z
  h36 : ⟪s.pts 3,s.pts 6⟫=s.D
  h45 : ⟪s.pts 4,s.pts 5⟫=s.D

private lemma makeTable {s : Frame} (h : Unit s) : Table s := by
  obtain ⟨hr,hu,hv⟩ := h
  constructor <;> simp [Frame.pts,xyzDot,Frame.Pp,Frame.Pm,Frame.Np,Frame.Nm,
    Frame.Ym,Frame.Yp,Frame.Z,Frame.D] <;> linarith

private lemma makeValid {s : Frame} (hc : Configuration s.pts) (T : Table s) : Valid s := by
  constructor
  · rw [← T.h01]; exact edgeValid hc (by decide)
  · rw [← T.h03]; exact edgeValid hc (by decide)
  · rw [← T.h05]; exact edgeValid hc (by decide)
  · rw [← T.h34]; exact edgeValid hc (by decide)
  · rw [← T.h56]; exact edgeValid hc (by decide)
  · rw [← T.h35]; exact edgeValid hc (by decide)
  · rw [← T.h36]; exact edgeValid hc (by decide)
  · rw [← T.h13]; exact edgeValid hc (by decide)
  · rw [← T.h14]; exact edgeValid hc (by decide)
  · rw [← T.h15]; exact edgeValid hc (by decide)
  · rw [← T.h16]; exact edgeValid hc (by decide)

private lemma pairedSum {s : Frame} {f : ℝ → ℝ} {dx dy du dw dz dv : ℝ}
    (T : Table s) (h1 : s.x*dx+s.y*dy+s.u*du=0) (h2 : s.w*dw+s.z*dz+s.v*dv=0) :
    (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
      rowForce f s.pts (raw dx dy du dw dz dv) i j) =
      2 * s.total (force f) dx dy du dw dz dv := by
  norm_num [Finset.sum_filter, Fin.sum_univ_succ, Fin.succ]
  simp only [rowForce,rawSpeed h1 h2,
    T.h01, T.h02, T.h03, T.h04, T.h05, T.h06, T.h12,
    T.h34, T.h56, T.h13, T.h24, T.h14, T.h23, T.h15,
    T.h26, T.h16, T.h25, T.h35, T.h46, T.h36, T.h45]
  simp [edgeD,raw,Frame.pts,xyzDot,Frame.total,Frame.Up,Frame.Um,Frame.U0,Frame.Vp,
    Frame.Vm,Frame.V0]
  linear_combination 2 * force f s.Ym * h1 + 2 * force f s.Yp * h2

private lemma stationary {s : Frame} {f : ℝ → ℝ} (hf : ShiftSeries f)
    (hc : Configuration s.pts) (hp : pairedCritical f s.pts) :
    Stationary s (force f) := by
  intro dx dy du dw dz dv h1 h2
  have t := makeTable (unitOf hc)
  have he := criticalVariation hf hc hp (W := raw dx dy du dw dz dv)
    (fun _ h => pairedRaw hc h _ _ _ _ _ _)
  rw [pairedSum t h1 h2] at he
  exact (mul_eq_zero.mp he).resolve_left (by norm_num)

private lemma Law.weak {g : ℝ → ℝ} (L : Law g) {x y : ℝ}
    (hx : valid x) (hy : valid y) (h : x ≤ y) : g x ≤ g y := by
  rcases h.eq_or_lt with rfl|h'
  · exact le_rfl
  · exact (L.mono _ _ hx hy h').le

-- Comparing the maximum and the sum suffices for two-point convex order.
private lemma Law.pair {g : ℝ → ℝ} (L : Law g) {s t a b : ℝ}
    (hs : valid s) (ht : valid t) (ha : valid a) (hb : valid b)
    (hba : b ≤ a) (has : a ≤ s) (h : a+b < s+t) :
    g a + g b < g s + g t := by
  rcases lt_or_ge t b with htb|htb
  · have has' : a < s := by linarith
    have k : (g b-g t)*(s-a) ≤ (g s-g a)*(b-t) := by
      rcases hba.eq_or_lt with rfl|hba'
      · exact L.sec _ _ _ ht hb hs htb.le has'
      apply le_of_mul_le_mul_right _ (sub_pos.mpr hba')
      have h₁ := L.sec _ _ _ ht hb ha htb.le hba'
      have h₂ := L.sec _ _ _ hb ha hs hba has'
      linarith only [mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr has),
        mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr htb.le)]
    have hlt := mul_lt_mul_of_pos_left (show b-t < s-a by linarith)
      (sub_pos.mpr (L.mono _ _ ht hb htb))
    have hk := lt_of_mul_lt_mul_right (hlt.trans_le k) (sub_nonneg.mpr htb.le)
    linarith
  · rcases has.eq_or_lt with rfl|has'
    · exact add_lt_add_right (L.mono _ _ hb ht (by linarith)) _
    · exact add_lt_add_of_lt_of_le (L.mono _ _ ha hs has') (L.weak hb ht htb)

private structure RegA (s : Frame) (b m k p : ℝ) : Prop where
  a : s.a ≤ 0.807
  b : b ≤ 0.30
  m : m ≤ 0.807
  r : 0.35 ≤ s.r^2
  u : 0.35 ≤ s.u^2
  v : 0.35 ≤ s.v^2
  P : s.Pp ≤ 0.30
  Z : s.Z ≤ 0.30

private structure RegB (s : Frame) (b m k p : ℝ) : Prop where
  a : 0.70 ≤ s.a
  bl : 0.07 ≤ b
  bu : b ≤ 0.28
  ml : 0.62 ≤ m
  mu : m ≤ 0.80
  h : s.h ≤ 0.16
  p : p ≤ 0.12

private structure Box (s : Frame) (b m k p : ℝ) : Prop extends Unit s where
  x : s.x = b-p
  w : s.w = b+p
  y : s.y = m-k
  z : s.z = m+k
  a : 0.62 ≤ s.a
  au : s.a ≤ 0.87
  bl : 0 ≤ b
  bu : b ≤ 0.30
  ml : 0.55 ≤ m
  mu : m ≤ 0.807
  h : 0 ≤ s.h
  hu : s.h ≤ 0.26
  pl : 0 < p
  pu : p ≤ 0.20
  y0 : 0 < s.y
  z0 : 0 < s.z
  r : 0 < s.r
  u : 0 < s.u
  v : 0 < s.v
  rl : 0.24 ≤ s.r^2
  ul : 0.29 ≤ s.u^2
  vl : 0.29 ≤ s.v^2
  reg : RegA s b m k p ∨ RegB s b m k p

private structure Balance (s : Frame) (g : ℝ → ℝ) : Prop where
  root : s.h*g (-s.a)+s.y*g s.x-s.z*g s.w=0
  var : Stationary s g

private lemma Balance.ang {s : Frame} {g : ℝ → ℝ} (H : Balance s g) :
    s.y * g s.x = (s.a*s.y+s.h*s.x)*s.Up g-(s.y*s.w+s.z*s.x)*s.U0 g ∧
    s.z * g s.w = (s.a*s.z-s.h*s.w)*s.Um g-(s.y*s.w+s.z*s.x)*s.U0 g := by
  have h := H.var (-s.y) s.x 0 0 0 0 (by ring) (by ring)
  have k := H.var 0 0 0 s.z (-s.w) 0 (by ring) (by ring)
  unfold Frame.total at h k
  constructor <;> linarith

private lemma Box.uv {s : Frame} {b m k p : ℝ} (B : Box s b m k p) :
    s.u^2-s.v^2=4*(m*k+b*p) := by
  have h := B.u2
  have h' := B.v2
  rw [B.x,B.y] at h
  rw [B.w,B.z] at h'
  linarith

private lemma Box.center {s : Frame} {b m k p : ℝ} (B : Box s b m k p) :
    s.Pm+s.Nm < s.Pp+s.Np := by
  unfold Frame.Pm Frame.Nm Frame.Pp Frame.Np
  rw [B.x,B.y,B.z,B.w]
  linarith only [mul_pos (by linarith [B.a] : 0 < s.a) B.pl,
    mul_nonneg (by linarith [B.ml] : 0 ≤ m) B.h]

private lemma Box.upper {s : Frame} {b m k p : ℝ} (B : Box s b m k p) :
    s.Np < s.Pp ∧ s.Nm < s.Pm ∧ s.D < s.Z := by
  unfold Frame.Pm Frame.Nm Frame.Pp Frame.Np Frame.D Frame.Z
  exact ⟨by linarith only [mul_pos B.r B.u], by linarith only [mul_pos B.r B.v],
    by linarith only [mul_pos B.u B.v]⟩

private lemma negOrder {s : Frame} {g : ℝ → ℝ} {b m k p : ℝ}
    (B : Box s b m k p) (V : Valid s) (L : Law g) (H : Balance s g) (hk : k < 0) :
    s.Pp < s.Pm ∧ s.Nm < s.Np ∧ s.u < s.v := by
  have h1 : 0 < s.a*s.y+s.h*s.x := by
    rw [B.y,B.x]
    linarith only [mul_le_mul B.a B.ml (by norm_num) (by linarith [B.a]),
      mul_le_mul B.hu B.pu B.pl.le (by norm_num), mul_nonneg B.h B.bl,
      mul_neg_of_pos_of_neg (by linarith [B.a] : 0 < s.a) hk]
  have h2 : s.a*s.z-s.h*s.w < s.a*s.y+s.h*s.x := by
    rw [B.y,B.x,B.z,B.w]
    linarith only [mul_nonneg B.h B.bl, mul_neg_of_pos_of_neg
      (by linarith [B.a] : 0 < s.a) hk]
  have h3 : 0 < s.Um g := add_pos (L.pos _ V.Pm) (L.pos _ V.Nm)
  have h4 : s.Up g < s.Um g := by
    by_contra! h
    have ht := (mul_lt_mul_of_pos_right h2 h3).trans_le (mul_le_mul_of_nonneg_left h h1.le)
    linarith only [ht, H.ang.1, H.ang.2, H.root, mul_nonneg B.h (L.pos _ V.a).le]
  have h5 : s.Pp < s.Pm := by
    by_contra! h
    exact (L.pair V.Pp V.Np V.Pm V.Nm B.upper.2.1.le h B.center).not_gt h4
  have h6 : s.Nm < s.Np := by linarith only [B.center,h5]
  refine ⟨h5,h6,?_⟩
  apply lt_of_mul_lt_mul_left _ B.r.le
  unfold Frame.Pm Frame.Pp at h5
  unfold Frame.Nm Frame.Np at h6
  linarith only [h5,h6]

-- A secant supporting bound. Values above the anchoring point need only monotonicity.
private lemma Law.support {g : ℝ → ℝ} (L : Law g) {t u v c : ℝ}
    (ht : valid t) (hu : valid u) (hv : valid v) (huv : u < v)
    (hc : 0 ≤ c) (hct : u-t ≤ c) :
    g u - g t ≤ ((g v-g u)/(v-u))*c := by
  have hp := sub_pos.mpr huv
  have hd := sub_pos.mpr (L.mono _ _ hu hv huv)
  rcases le_total t u with h|h
  · rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    exact (L.sec _ _ _ ht hu hv h huv).trans (mul_le_mul_of_nonneg_left hct hd.le)
  · exact (sub_nonpos.mpr (L.weak hu ht h)).trans (mul_nonneg (div_pos hd hp).le hc)

private noncomputable def Frame.W (s : Frame) :=
  (s.y-s.z)*(s.v/s.z+s.u/s.y)

private lemma negSpeed {s : Frame} {b m k p : ℝ} (B : Box s b m k p)
    (hk : k < 0) (huv : s.u < s.v) (C : RegB s b m k p) :
    2*(s.v-s.u)*0.45 ≤ s.W := by
  have hm : 0 < m := by linarith [B.ml]
  have hy : 0 < s.y-s.z := by linarith [B.y,B.z]
  have huv' := add_pos B.u B.v
  have hxy : s.u/s.y < s.v/s.z :=
    (div_lt_div_of_pos_right huv B.y0).trans
      (div_lt_div_of_pos_left B.v B.z0 (by linarith))
  have hsum : s.u+s.v ≤ m*(s.v/s.z+s.u/s.y) := by
    have ht := mul_pos (neg_pos.mpr hk) (sub_pos.mpr hxy)
    have hz := mul_div_cancel₀ s.v B.z0.ne'
    have hy' := mul_div_cancel₀ s.u B.y0.ne'
    rw [B.z,B.y] at ht ⊢
    rw [B.z] at hz
    rw [B.y] at hy'
    linarith only [ht,hz,hy']
  have hid : (s.u+s.v)*(s.v-s.u) ≤ 2*m*(s.y-s.z) := by
    rw [B.y,B.z]
    linarith only [B.uv,mul_nonneg B.bl B.pl.le]
  have hl : 2*0.45*m^2 ≤ (s.u+s.v)^2/2 := by
    have ht := mul_le_mul_of_nonneg_left huv.le B.u.le
    nlinarith only [ht, B.ul,B.vl,mul_self_le_mul_self hm.le C.mu]
  have h₁ := mul_le_mul_of_nonneg_right hid huv'.le
  have h₂ := mul_le_mul_of_nonneg_left hsum (mul_nonneg (by linarith : 0 ≤ 2*m) hy.le)
  have h₃ := mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr huv.le)
  unfold Frame.W
  apply le_of_mul_le_mul_left _ (show 0 < m^2 by positivity)
  linarith only [h₁,h₂,h₃]

private lemma negAux {s : Frame} {g : ℝ → ℝ} {b m k p : ℝ}
    (B : Box s b m k p) (V : Valid s) (L : Law g) (hk : k < 0) (huv : s.u < s.v) :
    0 ≤ 2*s.u*g s.Ym - 2*s.v*g s.Yp + s.W*g s.Z + (s.W+2*(s.v-s.u))*g s.D := by
  have hU := mul_lt_mul_of_pos_left huv B.u
  have hY : s.Yp < s.Ym := by
    unfold Frame.Yp Frame.Ym
    linarith only [hU,mul_lt_mul_of_pos_right huv B.v]
  let l := (g s.Ym-g s.Yp)/(s.Ym-s.Yp)
  have hl : 0 < l := div_pos (sub_pos.mpr (L.mono _ _ V.Yp V.Ym hY)) (sub_pos.mpr hY)
  have hd : g s.Ym - g s.Yp = l*(2*s.v^2-2*s.u^2) := by
    have e : 2*s.v^2-2*s.u^2=s.Ym-s.Yp := by unfold Frame.Ym Frame.Yp; ring
    rw [e,show l=(g s.Ym-g s.Yp)/(s.Ym-s.Yp) by rfl,div_mul_cancel₀ _ (sub_pos.mpr hY).ne']
  have hD : g s.Yp - g s.D ≤ l*(s.Yp+1) :=
    L.support V.D V.Yp V.Ym hY (by linarith [V.Yp.1]) (by linarith [V.D.1])
  have hW : 0 < s.W := mul_pos (by linarith [B.y,B.z] : 0 < s.y-s.z)
    (add_pos (div_pos B.v B.z0) (div_pos B.u B.y0))
  suffices h : 2*(s.v-s.u)*(g s.Yp-g s.D-l*(2*s.u*(s.u+s.v))) ≤ s.W*g s.Z by
    linarith only [h, mul_pos hW (L.pos _ V.D), congrArg (fun x => 2*s.u*x) hd]
  rcases B.reg with A|C
  · have hA : s.Yp+1 ≤ 2*s.u*(s.u+s.v) := by
      unfold Frame.Yp
      linarith only [A.u,A.v,hU]
    have hq := hD.trans (mul_le_mul_of_nonneg_left hA hl.le)
    exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hq)).trans
      (mul_pos hW (L.pos _ V.Z)).le
  have hZ : -0.3644 ≤ s.Z := by
    unfold Frame.Z
    rw [B.x,B.y,B.z,B.w]
    linarith only [sq_nonneg b,sq_nonneg k,mul_self_le_mul_self
      (show 0 ≤ m by linarith [C.ml]) C.mu,mul_self_le_mul_self B.pl.le C.p,B.ul,hU]
  have hq : g s.Yp - g s.D - 0.45*g s.Z ≤ l*(2*s.u*(s.u+s.v)) := by
    rcases le_total s.Yp s.Z with h|h
    · have hA : 0.55*(s.Yp+1) ≤ 2*s.u*(s.u+s.v) := by
        unfold Frame.Yp
        linarith only [B.ul,B.vl,hU]
      linarith only [L.weak V.Yp V.Z h,L.pos _ V.D,hD,mul_le_mul_of_nonneg_left hA hl.le]
    · have hA : 0.55*(s.Yp+1)+0.45*(s.Yp-s.Z) ≤ 2*s.u*(s.u+s.v) := by
        unfold Frame.Yp
        linarith only [B.ul,B.vl,hU,hZ]
      have hZ' : g s.Yp-g s.Z ≤ l*(s.Yp-s.Z) :=
        L.support V.Z V.Yp V.Ym hY (sub_nonneg.mpr h) le_rfl
      linarith only [hD,hZ',L.pos _ V.D,mul_le_mul_of_nonneg_left hA hl.le]
  have hq' := mul_le_mul_of_nonneg_left hq (by linarith : 0 ≤ 2*(s.v-s.u))
  linarith only [hq',mul_le_mul_of_nonneg_right (negSpeed B hk huv C) (L.pos _ V.Z).le]

private lemma negElim {s : Frame} {g : ℝ → ℝ} {b m k p : ℝ}
    (B : Box s b m k p) (V : Valid s) (L : Law g) (H : Balance s g) : 0 ≤ k := by
  by_contra! hk
  obtain ⟨hp,hn,huv⟩ := negOrder B V L H hk
  have h₁ := mul_nonneg B.h (add_pos
    (mul_pos (div_pos B.u B.y0) (add_pos (L.pos _ V.Pp) (L.pos _ V.Np)))
    (mul_pos (div_pos B.v B.z0) (add_pos (L.pos _ V.Pm) (L.pos _ V.Nm)))).le
  have h₂ := mul_pos B.r (add_pos (sub_pos.mpr (L.mono _ _ V.Pp V.Pm hp))
    (sub_pos.mpr (L.mono _ _ V.Nm V.Np hn)))
  have h₃ := negAux B V L hk huv
  have hy := mul_div_cancel₀ s.u B.y0.ne'
  have hz := mul_div_cancel₀ s.v B.z0.ne'
  have hv := H.var 0 (s.u/s.y) (-1) 0 (-(s.v/s.z)) 1 (by linarith) (by linarith)
  unfold Frame.total Frame.Up Frame.Um Frame.Vp Frame.Vm Frame.U0 Frame.V0 at hv
  unfold Frame.W at h₃
  linarith only [h₁,h₂,h₃,hv, congrArg (fun t => t*g s.Z) hy, congrArg (fun t => t*g s.D) hy,
    congrArg (fun t => t*g s.Z) hz, congrArg (fun t => t*g s.D) hz]

private structure PosBox (s : Frame) (b m k p : ℝ) : Prop extends Box s b m k p where
  kl : 0 ≤ k
  ku : k ≤ 0.13
  h2 : 2*k < s.h
  yl : 0.42 ≤ s.y
  bp : 0 < b
  R : 0 < s.y*s.w+s.z*s.x
  vu : s.v < s.u

private lemma posData {s : Frame} {g : ℝ → ℝ} {b m k p : ℝ}
    (B : Box s b m k p) (V : Valid s) (L : Law g) (H : Balance s g) :
    PosBox s b m k p := by
  have hk := negElim B V L H
  have h₂ : 2*k < s.h := by
    have h₁ := mul_lt_mul_of_pos_left (L.mono _ _ V.x V.w (by linarith [B.x,B.w,B.pl])) B.y0
    have h₂ := mul_le_mul_of_nonneg_left
      (L.weak V.a V.w (by linarith [B.a,B.w,B.bl,B.pl])) hk
    have h₃ := congrArg (fun t => t*g s.w) (show s.z-s.y=2*k by linarith [B.y,B.z])
    apply lt_of_mul_lt_mul_right _ (L.pos _ V.a).le
    linarith only [h₁,h₂,h₃,H.root]
  have h₃ : k ≤ 0.13 := by linarith [B.hu]
  have h₄ : 0.42 ≤ s.y := by linarith [B.ml,B.y]
  have h₅ : 0 < b ∧ 0 < s.y*s.w+s.z*s.x := by
    rcases B.reg with A|C
    · have hru : 0.35 ≤ s.r*s.u := by
        rcases le_total s.u s.r with h|h
        · linarith only [A.u,mul_le_mul_of_nonneg_right h B.u.le]
        · linarith only [A.r,mul_le_mul_of_nonneg_left h B.r.le]
      have hx : 0 < s.x := by
        have hP := A.P
        unfold Frame.Pp at hP
        apply pos_of_mul_pos_right _ (by linarith [B.a] : 0 ≤ s.a)
        linarith only [hP,hru,mul_nonneg B.h B.y0.le]
      exact ⟨by linarith [B.x,B.pl],add_pos (mul_pos B.y0 (by linarith [B.w,B.bl,B.pl]))
        (mul_pos B.z0 hx)⟩
    · refine ⟨by linarith [C.bl],?_⟩
      rw [B.x,B.y,B.z,B.w]
      linarith only [mul_le_mul C.ml C.bl (by norm_num) (by linarith [C.ml]),
        mul_le_mul h₃ C.p B.pl.le (by norm_num)]
  have h₆ : s.v < s.u := by
    have hh : s.v^2 < s.u^2 := by
      linarith only [B.uv, mul_nonneg (by linarith [B.ml] : 0 ≤ m) hk,mul_pos h₅.1 B.pl]
    exact lt_of_not_ge (fun h => hh.not_ge (sq_le_sq₀ B.u.le B.v.le |>.mpr h))
  exact ⟨B,hk,h₃,h₂,h₄,h₅.1,h₅.2,h₆⟩

private lemma posOrder {s : Frame} {g : ℝ → ℝ} {b m k p : ℝ}
    (B : PosBox s b m k p) (V : Valid s) (L : Law g) (H : Balance s g) :
    s.Up g < s.U0 g := by
  have hP : s.Pm < s.Pp := by
    have hc := B.center
    unfold Frame.Pp Frame.Pm Frame.Np Frame.Nm at hc
    unfold Frame.Pp Frame.Pm
    linarith only [hc,mul_lt_mul_of_pos_left B.vu B.r]
  have hU : s.Um g < s.Up g := L.pair V.Pp V.Np V.Pm V.Nm B.upper.2.1.le hP.le B.center
  have hX := L.mono _ _ V.x V.w (by linarith [B.x,B.w,B.pl])
  have h7 : s.y*s.w+s.z*s.x ≤ 2*b*s.z := by
    rw [B.y,B.w,B.z,B.x]
    linarith only [mul_nonneg B.kl B.bl,mul_nonneg B.kl B.pl.le]
  have h8 : 4*k*b < s.a*s.y+s.h*s.x := by
    have hs : -0.20 ≤ s.x := by linarith [B.x,B.bl,B.pu]
    linarith only [mul_le_mul B.ku B.bu B.bl (by norm_num),
      mul_le_mul B.a B.yl (by norm_num) (by linarith [B.a]),
      mul_le_mul_of_nonneg_left hs B.h,B.hu]
  have h9 : (s.y*s.w+s.z*s.x)*2*k < (s.a*s.y+s.h*s.x)*s.z := by
    linarith only [mul_le_mul_of_nonneg_right h7 B.kl,mul_lt_mul_of_pos_right h8 B.z0]
  by_contra! h
  have hg : 0 < s.Um g := add_pos (L.pos _ V.Pm) (L.pos _ V.Nm)
  have ht := mul_pos B.R (mul_pos (sub_pos.mpr B.h2) hg)
  have hu := mul_lt_mul_of_pos_right h9 (sub_pos.mpr hU)
  have hi := mul_le_mul_of_nonneg_left h (mul_nonneg B.R.le B.kl)
  have hw := mul_lt_mul_of_pos_left hX (mul_pos B.y0 B.z0)
  have ha := congrArg (fun x => s.z*x) H.ang.1
  have hb := congrArg (fun x => s.y*x) H.ang.2
  have hc := congrArg (fun x => (s.y*s.w+s.z*s.x)*x*s.U0 g)
    (show s.z-s.y=2*k by linarith [B.y,B.z])
  linarith only [ha,hb,hc,ht,hu,hi,hw]

private lemma Box.Zeq {s : Frame} {b m k p : ℝ} (B : Box s b m k p) :
    s.Z = 1-2*(m^2+p^2+((s.u-s.v)/2)^2) := by
  have hu := B.u2
  have hv := B.v2
  unfold Frame.Z
  rw [B.x,B.y] at hu ⊢
  rw [B.w,B.z] at hv ⊢
  linarith only [hu,hv]

private lemma PosBox.mean {s : Frame} {b m k p : ℝ} (B : PosBox s b m k p) :
    s.Z+s.D < s.Pp+s.Np := by
  have hid : (s.Pp+s.Np-s.Z-s.D)/2 =
      m^2+p^2+s.h*s.y+s.a*p-k^2-b*(s.a+b) := by
    unfold Frame.Pp Frame.Np Frame.Z Frame.D
    rw [B.x,B.y,B.w,B.z]
    ring
  have hk := mul_le_mul_of_nonneg_right B.ku B.kl
  have hy := mul_le_mul_of_nonneg_right B.h2.le B.y0.le
  have ha := mul_le_mul_of_nonneg_right B.a B.pl.le
  rcases B.reg with A|C
  · have hl : ((s.u-s.v)/2)^2 ≤ 0.40*k+0.15*p := by
      have h₁ : m*k+b*p ≤ 0.807*k+0.30*p := by
        linarith only [mul_le_mul_of_nonneg_right B.mu B.kl,
          mul_le_mul_of_nonneg_right B.bu B.pl.le]
      have h₂ : m*k+b*p ≤ 0.165 := by linarith only [h₁,B.ku,B.pu]
      have h₃ : 0 ≤ m*k+b*p := by
        linarith only [mul_nonneg (by linarith [B.ml] : 0 ≤ m) B.kl,mul_pos B.bp B.pl]
      have h₄ : 0.35 ≤ ((s.u+s.v)/2)^2 := by
        linarith only [A.u,A.v,mul_le_mul_of_nonneg_right B.vu.le B.v.le]
      have h₅ : ((s.u-s.v)/2)^2*((s.u+s.v)/2)^2=(m*k+b*p)^2 := by
        rw [← mul_pow]
        congr 1
        linarith only [B.uv]
      linarith only [mul_le_mul_of_nonneg_left h₄ (sq_nonneg ((s.u-s.v)/2)),h₅,
        mul_le_mul_of_nonneg_right h₂ h₃,h₁,B.kl,B.pl]
    have hab := mul_le_mul B.bu (add_le_add A.a B.bu)
      (add_nonneg (by linarith [B.a]) B.bl) (by norm_num)
    linarith only [hid,hk,hy,ha,hl,B.Zeq,A.Z,hab,mul_le_mul_of_nonneg_left B.yl B.kl,
      B.kl,B.pl]
  · have hab := mul_le_mul C.bu (add_le_add B.au C.bu)
      (add_nonneg (by linarith [B.a]) B.bl) (by norm_num)
    linarith only [hid,hab,mul_self_le_mul_self (by norm_num) C.ml,sq_nonneg p,
      mul_nonneg B.h B.y0.le,mul_pos (by linarith [B.a] : 0 < s.a) B.pl,
      mul_self_le_mul_self B.kl B.ku]

private lemma PosBox.largeZ {s : Frame} {g : ℝ → ℝ} {b m k p : ℝ}
    (B : PosBox s b m k p) (V : Valid s) (L : Law g) (H : Balance s g) : s.Pp < s.Z := by
  by_contra! h
  exact (posOrder B V L H).not_gt (L.pair V.Pp V.Np V.Z V.D B.upper.2.2.le h B.mean)

private lemma PosBox.ux {s : Frame} {b m k p : ℝ} (B : PosBox s b m k p)
    {c : ℝ} (hc : b ≤ c) (hp : p ≤ c) :
    1-c^2-m^2+(2*m-k)*k ≤ s.u^2 := by
  have hx : s.x^2 ≤ c^2 := by
    rw [sq_le_sq]
    exact (abs_le.mpr ⟨by linarith [B.x,B.bl],by linarith [B.x,B.pl]⟩).trans (le_abs_self _)
  have h := B.u2
  rw [B.y] at h
  linarith only [h,hx]

private lemma PosBox.zbound {s : Frame} {b m k p : ℝ} (B : PosBox s b m k p)
    (hZ : s.Pp < s.Z) : s.r*s.u+2*m^2 < 1+s.a*b := by
  unfold Frame.Pp at hZ
  rw [B.x] at hZ
  linarith only [hZ,B.Zeq, mul_nonneg B.h B.y0.le,
    mul_pos (by linarith [B.a] : 0 < s.a) B.pl, sq_nonneg p,sq_nonneg ((s.u-s.v)/2)]

private lemma posA {s : Frame} {b m k p : ℝ} (B : PosBox s b m k p)
    (A : RegA s b m k p) (hZ : s.Pp < s.Z) : 0.412 < s.r*s.u := by
  have hab := mul_le_mul A.a B.bu B.bl (by norm_num)
  have hr : s.r*s.u+2*m^2 < 1.2421 := by linarith only [B.zbound hZ,hab]
  have hu : 0.35*(0.91-m^2) ≤ (s.r*s.u)^2 := by
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_right A.r (sq_nonneg s.u),
      B.ux B.bu (by linarith [B.pu]),mul_nonneg (by linarith [B.ml,B.ku] : 0 ≤ 2*m-k) B.kl]
  have hm : m^2 < 0.65^2 := by
    by_contra! hf
    have hh : s.r*s.u ≤ 0.3971 := by linarith only [hr,hf]
    linarith only [hr,hu,hf,mul_le_mul_of_nonneg_right hh (mul_pos B.r B.u).le]
  by_contra! h
  linarith only [hu,hm,mul_self_le_mul_self (mul_pos B.r B.u).le h]

private lemma posB {s : Frame} {b m k p : ℝ} (B : PosBox s b m k p)
    (C : RegB s b m k p) (hZ : s.Pp < s.Z) : 0.334+3*k^2 < s.r*s.u := by
  have hk : k ≤ 0.08 := by linarith [B.h2,C.h]
  have hab := mul_le_mul B.au C.bu B.bl (by norm_num)
  have hr : s.r*s.u+2*m^2 < 1.2436 := by linarith only [B.zbound hZ,hab]
  have hu : 0.24*(0.9216-m^2+1.16*k) ≤ (s.r*s.u)^2 := by
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_right B.rl (sq_nonneg s.u),
      B.ux C.bu (by linarith [C.p]),mul_le_mul_of_nonneg_right
        (by linarith [C.ml] : 1.16 ≤ 2*m-k) B.kl]
  have hm : m^2 < 0.675^2 := by
    by_contra! hf
    have hh : s.r*s.u ≤ 0.33235 := by linarith only [hr,hf]
    linarith only [hr,hu,hf,B.kl,mul_le_mul_of_nonneg_right hh (mul_pos B.r B.u).le]
  by_contra! h
  have hh : s.r*s.u ≤ 0.334+0.24*k := by
    linarith only [h,mul_le_mul_of_nonneg_right hk B.kl]
  linarith only [hu,hm,mul_self_le_mul_self (mul_pos B.r B.u).le hh,
    mul_le_mul_of_nonneg_right hk B.kl,B.kl]

private lemma posBound {s : Frame} {b m k p : ℝ} (B : PosBox s b m k p)
    (hZ : s.Pp < s.Z) :
    b*(s.a+b)+3*k^2 < s.r*s.u ∧ 2*(m*s.h+s.a*p)<s.r*s.u ∧ s.h*s.u<s.r*s.y := by
  have hid : m*s.h+s.a*p=s.Pp+s.a*b-s.r*s.u+s.h*k := by
    unfold Frame.Pp
    rw [B.y,B.x]
    ring
  rcases B.reg with A|C
  · have hr := posA B A hZ
    have hab := mul_le_mul A.a B.bu B.bl (by norm_num)
    have hbb := mul_self_le_mul_self B.bl B.bu
    have hr' : 0.59 < s.r := by nlinarith only [B.r,A.r]
    have hu : s.u ≤ 0.908 := by
      nlinarith only [B.u2,mul_self_le_mul_self (by norm_num) B.yl,sq_nonneg s.x]
    refine ⟨?_,?_,?_⟩
    · linarith only [hr,hab,hbb,mul_self_le_mul_self B.kl B.ku]
    · linarith only [hid,hr,hab,A.P,mul_le_mul B.hu B.ku B.kl (by norm_num)]
    · linarith only [mul_le_mul B.hu hu B.u.le (by norm_num),
        mul_le_mul hr'.le B.yl (by norm_num) B.r.le]
  · have hr := posB B C hZ
    have hk : k ≤ 0.08 := by linarith [B.h2,C.h]
    have hab := mul_le_mul B.au C.bu B.bl (by norm_num)
    have hbb := mul_self_le_mul_self B.bl C.bu
    have hr' : 0.489 < s.r := by nlinarith only [B.r,B.rl]
    have hu : s.u ≤ 1 := by nlinarith only [B.u2,sq_nonneg s.x,sq_nonneg s.y]
    have hy : 0.54 ≤ s.y := by linarith [B.y,C.ml]
    refine ⟨?_,?_,?_⟩
    · linarith only [hr,hab,hbb]
    · linarith only [hid,hr,hab,hZ,B.Zeq,sq_nonneg p,sq_nonneg ((s.u-s.v)/2),
        mul_self_le_mul_self (by norm_num) C.ml,sq_nonneg k,mul_le_mul C.h hk B.kl (by norm_num)]
    · linarith only [mul_le_mul C.h hu B.u.le (by norm_num),
        mul_le_mul hr'.le hy (by norm_num) B.r.le]

private lemma posZZ {s : Frame} {b m k p : ℝ} (B : PosBox s b m k p)
    (hZ : s.Pp < s.Z) (hr : b*(s.a+b)+3*k^2 < s.r*s.u) :
    s.Ym < s.Yp ∧ s.Yp < s.Z := by
  constructor
  · unfold Frame.Ym Frame.Yp
    linarith only [mul_lt_mul_of_pos_left B.vu B.v,mul_lt_mul_of_pos_right B.vu B.u]
  have hv := B.v2
  rw [B.w,B.z] at hv
  have hhy := mul_le_mul_of_nonneg_right B.h2.le B.y0.le
  have hp : (s.Z+s.Yp)/2 < s.Pp := by
    unfold Frame.Pp Frame.Yp
    rw [B.x,B.y]
    rw [B.y] at hhy
    linarith only [hv,B.Zeq,hhy,hr,sq_nonneg ((s.u-s.v)/2),
      mul_pos (by linarith [B.a,B.bu] : 0 < s.a-2*b) B.pl]
  linarith only [hp,hZ]

private lemma posElim {s : Frame} {g : ℝ → ℝ} {b m k p : ℝ}
    (B : PosBox s b m k p) (V : Valid s) (L : Law g) (H : Balance s g) : False := by
  have hZ := B.largeZ V L H
  obtain ⟨hr,hm,hy⟩ := posBound B hZ
  obtain ⟨hy₁,hy₂⟩ := posZZ B hZ hr
  have hN : s.Np+s.Np < s.Pm+s.Nm := by
    unfold Frame.Np Frame.Pm Frame.Nm
    rw [B.x,B.w,B.y,B.z]
    linarith only [hm]
  have hn := L.pair V.Pm V.Nm V.Np V.Np le_rfl (by linarith [B.upper.2.1]) hN
  have hp : s.h < s.r*(s.y/s.u) := by
    rw [← mul_div_assoc, lt_div_iff₀ B.u]
    exact hy
  have h₁ := mul_lt_mul_of_pos_right hp (sub_pos.mpr (L.mono _ _ V.Np V.Pp B.upper.1))
  have h₂ := mul_pos (mul_pos B.r (div_pos B.z0 B.v))
    (sub_pos.mpr (L.mono _ _ V.Nm V.Pm B.upper.2.1))
  have h₃ := mul_le_mul_of_nonneg_left hn.le B.h
  have h₄ := mul_pos B.y0 (sub_pos.mpr (L.mono _ _ V.Ym V.Z (hy₁.trans hy₂)))
  have h₅ := mul_pos B.z0 (sub_pos.mpr (L.mono _ _ V.Yp V.Z hy₂))
  have h₆ : s.y/s.u < s.z/s.v :=
    (div_lt_div_of_pos_left B.y0 B.v B.vu).trans_le
      (div_le_div_of_nonneg_right (by linarith [B.y,B.z,B.kl]) B.v.le)
  have h₇ := mul_pos (mul_pos (sub_pos.mpr B.vu) (sub_pos.mpr h₆))
    (sub_pos.mpr (L.mono _ _ V.D V.Z B.upper.2.2))
  have hu := mul_div_cancel₀ s.y B.u.ne'
  have hv := mul_div_cancel₀ s.z B.v.ne'
  have ht := H.var 0 (-1) (s.y/s.u) 0 (-1) (s.z/s.v) (by linarith) (by linarith)
  unfold Frame.total Frame.Up Frame.Um Frame.Vp Frame.Vm Frame.U0 Frame.V0 at ht
  linarith only [h₁,h₂,h₃,h₄,h₅,h₇,ht,congrArg (fun x => x*g s.Z) hu,
    congrArg (fun x => x*g s.Z) hv,congrArg (fun x => x*g s.D) hu,
    congrArg (fun x => x*g s.D) hv,congrArg (fun x => x*g s.Ym) hu,
    congrArg (fun x => x*g s.Yp) hv]

private noncomputable def chart713 (a b m h k d : ℝ) : Frame :=
  ⟨a,h,b+d,m-k,b-d,m+k,Real.sqrt (1-(-a)^2-h^2),
    Real.sqrt (1-(b+d)^2-(m-k)^2),Real.sqrt (1-(b-d)^2-(-m-k)^2)⟩

private lemma shapePts (a b m h k d : ℝ) :
    (chart713 a b m h k d).pts = oneFixed a b m h k d := by
  unfold Frame.pts chart713 oneFixed pairPoint pairBack
  dsimp only
  rw [show -(m+k) = -m-k by ring]

private lemma boxOf {a b m h k d : ℝ} (H : sevenRegion a b m h k d 0.28)
    (hd : d < 0) : Box (chart713 a b m h k d) b m k (-d) := by
  let s := chart713 a b m h k d
  have he : oneFixed a b m h k d = s.pts := (shapePts _ _ _ _ _ _).symm
  have hc : Configuration s.pts := he ▸ H.1
  have U := unitOf hc
  have T := makeTable U
  have hr : 0 ≤ s.r := Real.sqrt_nonneg _
  have hu : 0 ≤ s.u := Real.sqrt_nonneg _
  have hv : 0 ≤ s.v := Real.sqrt_nonneg _
  have hx : s.x=b-(-d) := by change b+d=_; ring
  have hw : s.w=b+(-d) := by change b-d=_; ring
  have hy : s.y=m-k := rfl
  have hz : s.z=m+k := rfl
  have e := H.2
  rw [he,T.h12] at e
  change Box s b m k (-d)
  rcases e with ⟨h₁,h₂,ha,hb,hm,hh,hk,hp⟩|⟨h₁,h₂,ha,hb,hm,hh,hk,hp⟩
  · change 0.62 ≤ s.a at ha
    change s.h ∈ Set.Icc _ _ at hh
    obtain ⟨hl,ht⟩ := hh
    obtain ⟨hkl,hku⟩ := abs_le.mp hk
    have hpu := (abs_le.mp hp).1
    have h₃ := h₂ 3 4 (by decide) (by decide)
    have h₄ := h₂ 5 6 (by decide) (by decide)
    have h₅ := h₂ 0 5 (by decide) (by decide)
    rw [T.h34,Frame.Ym] at h₃
    rw [T.h56,Frame.Yp] at h₄
    rw [T.h05] at h₅
    have hy' : s.y ≤ 0.807 := by nlinarith only [U.u2,sq_nonneg s.x,h₃]
    have hz' : s.z ≤ 0.807 := by nlinarith only [U.v2,sq_nonneg s.w,h₄]
    have ha' : s.a ≤ 0.807 := by nlinarith only [U.r2,sq_nonneg s.h,h₁]
    have hm' : m ≤ 0.807 := by linarith only [hy,hz,hy',hz']
    have hb' : b ≤ 0.30 := by linarith only [hd,hw,h₅]
    have hP := h₂ 1 3 (by decide) (by decide)
    have hZ := h₂ 3 5 (by decide) (by decide)
    rw [T.h13] at hP
    rw [T.h35] at hZ
    refine ⟨U,hx,hw,hy,hz,ha,by linarith,hb,hb',hm,hm',hl,ht,neg_pos.mpr hd,
      by linarith,by linarith,by linarith,?_,?_,?_,by linarith,by linarith,by linarith,
      Or.inl ⟨ha',hb',hm',by linarith,by linarith,by linarith,hP,hZ⟩⟩
    · nlinarith only [hr,h₁]
    · nlinarith only [hu,h₃]
    · nlinarith only [hv,h₄]
  · change s.a ∈ Set.Icc _ _ at ha
    change s.h ∈ Set.Icc _ _ at hh
    obtain ⟨hl,ht⟩ := hh
    obtain ⟨hal,hau⟩ := ha
    obtain ⟨hbl,hbu⟩ := hb
    obtain ⟨hml,hmu⟩ := hm
    obtain ⟨hkl,hku⟩ := abs_le.mp hk
    have hpu := (abs_le.mp hp).1
    have h₃ := h₂ 3 4 (by decide) (by decide)
    have h₄ := h₂ 5 6 (by decide) (by decide)
    rw [T.h34,Frame.Ym] at h₃
    rw [T.h56,Frame.Yp] at h₄
    refine ⟨U,hx,hw,hy,hz,by linarith,hau,by linarith,by linarith,by linarith,
      by linarith,hl,by linarith,neg_pos.mpr hd,by linarith,by linarith,by linarith,
      ?_,?_,?_,by linarith,by linarith,by linarith,
      Or.inr ⟨hal,hbl,hbu,hml,hmu,ht,by linarith⟩⟩
    · nlinarith only [hr,h₁]
    · nlinarith only [hu,h₃]
    · nlinarith only [hv,h₄]

end M713Work
open M713Work

theorem verifiedM713 (hM711 : M711) : M713 := by
  intro f a b m h k d hf H hp
  let s := chart713 a b m h k d
  have he : oneFixed a b m h k d = s.pts := (shapePts _ _ _ _ _ _).symm
  have hc : Configuration s.pts := he ▸ H.1
  have hs : pairedCritical f s.pts := he ▸ hp
  have V := makeValid hc (makeTable (unitOf hc))
  obtain ⟨_,hg,hm,hc'⟩ := force_data hf
  have L : Law (force f) := ⟨hg,hm,hc'⟩
  have A : Balance s (force f) :=
    ⟨(hM711 f a b m h k d hf H.1 hp).1,stationary hf hc hs⟩
  have hd : 0 ≤ d := by
    by_contra! hn
    exact posElim (posData (boxOf H hn) V L A) V L A
  refine ⟨hd,?_⟩
  have ht : 0 ≤ s.h ∧ 0 < s.y := by
    change 0 ≤ h ∧ 0 < m-k
    rcases H.2 with ⟨_,_,_,_,h₁,h₂,h₃,_⟩|⟨_,_,_,_,h₁,h₂,h₃,_⟩
    · exact ⟨h₂.1,by linarith [(abs_le.mp h₃).2]⟩
    · exact ⟨h₂.1,by linarith [h₁.1,(abs_le.mp h₃).2]⟩
  have hw : s.w ≤ s.x := by change b-d ≤ b+d; linarith
  have hg' := mul_le_mul_of_nonneg_left (L.weak V.w V.x hw) ht.2.le
  have hy : s.y ≤ s.z := by
    apply le_of_mul_le_mul_right _ (L.pos _ V.w)
    linarith only [hg',A.root,mul_nonneg ht.1 (L.pos _ V.a).le]
  change m-k ≤ m+k at hy
  linarith

end Sphere.Proofs
