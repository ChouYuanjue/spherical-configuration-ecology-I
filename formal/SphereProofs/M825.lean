import SphereTasks.Part2
import SphereTasks.Part4
import SphereTasks.Part7
import SphereTasks.Part8AB
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

namespace Sphere.Proofs
open Sphere.Tasks
open MeasureTheory
open scoped RealInnerProductSpace

namespace M825
open Filter Topology
open scoped RealInnerProductSpace
noncomputable section
private lemma rimRadius_neg (h : ℝ) : rimRadius (-h) = rimRadius h := by
  simp only [rimRadius, neg_sq]

private lemma rimRadius_sq {h : ℝ} (hh : h ^ 2 ≤ 1) : rimRadius h ^ 2 = 1 - h ^ 2 :=
  Real.sq_sqrt (sub_nonneg.mpr hh)

private lemma inner_xyz (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    inner ℝ (xyz x₁ y₁ z₁) (xyz x₂ y₂ z₂) = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [xyz, mul_comm]

private lemma fourHeights_eq (h₀ h₁ h₂ h₃ : ℝ) (i : Fin 8) :
    fourHeights h₀ h₁ h₂ h₃ i =
      if i.val = 0 then xyz (rimRadius h₀) 0 h₀
      else if i.val = 1 then xyz (-rimRadius h₀) 0 h₀
      else if i.val = 2 then xyz (rimRadius h₁) 0 h₁
      else if i.val = 3 then xyz (-rimRadius h₁) 0 h₁
      else if i.val = 4 then xyz 0 (rimRadius h₂) h₂
      else if i.val = 5 then xyz 0 (-rimRadius h₂) h₂
      else if i.val = 6 then xyz 0 (rimRadius h₃) h₃
      else xyz 0 (-rimRadius h₃) h₃ := by
  fin_cases i <;> rfl

private lemma energy_signedHeights (f : ℝ → ℝ) {h₀ h₁ h₂ h₃ : ℝ}
    (hh₀ : h₀ ^ 2 ≤ 1) (hh₁ : h₁ ^ 2 ≤ 1) (hh₂ : h₂ ^ 2 ≤ 1) (hh₃ : h₃ ^ 2 ≤ 1) :
    Energy (dot f) (signedHeights h₀ h₁ h₂ h₃) =
      f (2 * h₀ ^ 2 - 1) + f (2 * h₁ ^ 2 - 1) + f (2 * h₂ ^ 2 - 1) + f (2 * h₃ ^ 2 - 1) +
      2 * f (rimRadius h₀ * rimRadius h₁ - h₀ * h₁) +
      2 * f (-(rimRadius h₀ * rimRadius h₁) - h₀ * h₁) +
      2 * f (rimRadius h₂ * rimRadius h₃ - h₂ * h₃) +
      2 * f (-(rimRadius h₂ * rimRadius h₃) - h₂ * h₃) +
      4 * f (h₀ * h₂) + 4 * f (-(h₀ * h₃)) + 4 * f (-(h₁ * h₂)) + 4 * f (h₁ * h₃) := by
  have hr₀ : rimRadius h₀ ^ 2 = 1 - h₀ ^ 2 := rimRadius_sq hh₀
  have hr₁ : rimRadius h₁ ^ 2 = 1 - h₁ ^ 2 := rimRadius_sq hh₁
  have hr₂ : rimRadius h₂ ^ 2 = 1 - h₂ ^ 2 := rimRadius_sq hh₂
  have hr₃ : rimRadius h₃ ^ 2 = 1 - h₃ ^ 2 := rimRadius_sq hh₃
  have h01 : -(rimRadius h₀ * rimRadius h₀) + h₀ * h₀ = 2 * h₀ ^ 2 - 1 := by
    linear_combination -hr₀
  have h23 : -(rimRadius h₁ * rimRadius h₁) + h₁ * h₁ = 2 * h₁ ^ 2 - 1 := by
    linear_combination -hr₁
  have h45 : -(rimRadius h₂ * rimRadius h₂) + h₂ * h₂ = 2 * h₂ ^ 2 - 1 := by
    linear_combination -hr₂
  have h67 : -(rimRadius h₃ * rimRadius h₃) + h₃ * h₃ = 2 * h₃ ^ 2 - 1 := by
    linear_combination -hr₃
  dsimp [Energy, dot, signedHeights]
  simp only [Fin.sum_univ_eight, Finset.sum_filter, Fin.lt_def, Fin.isValue, fourHeights_eq]
  norm_num [inner_xyz, rimRadius_neg]
  rw [h01, h23, h45, h67,
    show rimRadius h₀ * rimRadius h₁ + -(h₀ * h₁) = rimRadius h₀ * rimRadius h₁ - h₀ * h₁ by ring,
    show -(rimRadius h₀ * rimRadius h₁) + -(h₀ * h₁) = -(rimRadius h₀ * rimRadius h₁) - h₀ * h₁ by ring,
    show rimRadius h₂ * rimRadius h₃ + -(h₂ * h₃) = rimRadius h₂ * rimRadius h₃ - h₂ * h₃ by ring,
    show -(rimRadius h₂ * rimRadius h₃) + -(h₂ * h₃) = -(rimRadius h₂ * rimRadius h₃) - h₂ * h₃ by ring]
  ring
private theorem hinge (t : ℝ) (n : ℕ) :
    HasDerivAt (fun u => max 0 u ^ (n+2)) (((n:ℝ)+2) * max 0 t ^ (n+1)) t := by
  rcases lt_trichotomy t 0 with ht|rfl|ht
  · rw [max_eq_left ht.le,zero_pow (by omega : n+1 ≠ 0),mul_zero]
    refine (hasDerivAt_const t 0).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds ht] with x hx
    simp [max_eq_left hx.le]
  · rw [max_self,zero_pow (by omega : n+1 ≠ 0),mul_zero]
    rw [hasDerivAt_iff_tendsto_slope,slope_fun_def_field]
    have hc : ContinuousAt (fun u : ℝ => max 0 u ^ (n+1)) 0 := by fun_prop
    have hm : Tendsto (fun u : ℝ => max 0 u ^ (n+1)) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (hc.tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ)))
    refine hm.congr' (Eventually.of_forall fun u => ?_)
    simp only [sub_zero,max_self,zero_pow (by omega : n+2 ≠ 0)]
    rcases le_or_gt u 0 with hu|hu
    · simp [max_eq_left hu]
    · rw [max_eq_right hu.le,pow_succ _ (n+1),mul_div_cancel_right₀ _ hu.ne']
  · rw [max_eq_right ht.le]
    have hd : HasDerivAt (fun u : ℝ => u ^ (n+2)) (((n:ℝ)+2)*t^(n+1)) t := by
      simpa [Pi.pow_def] using (hasDerivAt_id' t).pow (n+2)
    apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with x hx
    rw [max_eq_right hx.le]

private theorem cubic (z t : ℝ) :
    HasDerivAt (fun u => max 0 (u-z) ^ 3 / 3) (max 0 (t-z) ^ 2) t := by
  have hd := ((hinge (t-z) 1).comp t ((hasDerivAt_id' t).sub_const z)).div_const 3
  convert hd using 1 <;> try rfl
  push_cast
  ring


private theorem hinge_smooth (n : ℕ) :
    ContDiff ℝ (n : ℕ) (fun t : ℝ => max 0 t ^ (n+1)) := by
  induction n with
  | zero => rw [Nat.cast_zero, contDiff_zero]; fun_prop
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun t => (hinge t n).differentiableAt,by simp,?_⟩
    rw [show deriv (fun t : ℝ => max 0 t ^ (n+1+1)) =
        fun t : ℝ => ((n:ℝ)+2) * max 0 t ^ (n+1) from funext fun t => (hinge t n).deriv]
    exact contDiff_const.mul ih

private def retract (t : ℝ) := t - max 0 (2*t-1) ^ 4

private theorem retract_lt (t) : retract t < 1 := by
  unfold retract
  rcases lt_or_ge t 1 with h|h
  · linarith [show 0 ≤ max 0 (2*t-1)^4 by positivity]
  rw [max_eq_right (by linarith : 0 ≤ 2*t-1)]
  have hh : 1 ≤ 2*t-1 := by linarith
  linarith [show 2*t-1 ≤ (2*t-1)^4 by
    simpa using pow_le_pow_right₀ hh (show 1 ≤ 4 by decide)]

private theorem spectrum (hM201 : M201) (hM202 : M202) {f} (hs : Spectrum f) :
    (∀ t, t < 1 → DifferentiableAt ℝ f t) ∧
    ∃ g, ContDiff ℝ 3 g ∧ (∀ t : ℝ, t < 1/2 → HasDerivAt f (g t) t) ∧
      (∀ n t, t < 1/2 → 0 < iteratedDeriv n g t) ∧
      deriv g (-1) = iteratedDeriv 2 f (-1) := by
  obtain ⟨μ,c,hμ,hf⟩ := (hM201 _).mp hs
  have hd (t : ℝ) (ht : t < 1) : HasDerivAt f (deriv (Laplace μ) t) t := by
    have hp : DifferentiableAt ℝ (Laplace μ) t := by
      simpa using (hM202 μ hμ 0 t ht).1
    exact (hp.hasDerivAt.const_add c).congr_of_eventuallyEq
      (by filter_upwards [gt_mem_nhds ht] with u hu using hf u hu)
  have hc (n m : ℕ) : ContDiffOn ℝ (n : ℕ) (iteratedDeriv m (Laplace μ)) (Set.Iio 1) := by
    induction n generalizing m with
    | zero =>
      rw [Nat.cast_zero,contDiffOn_zero]
      exact fun t ht => (hM202 μ hμ m t ht).1.continuousAt.continuousWithinAt
    | succ n ih =>
      rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Iio]
      refine ⟨fun t ht => (hM202 μ hμ m t ht).1.differentiableWithinAt,by simp,?_⟩
      rw [← iteratedDeriv_succ]
      exact ih (m+1)
  let g := deriv (Laplace μ) ∘ retract
  have heq {t : ℝ} (ht : t < 1/2) : g =ᶠ[𝓝 t] deriv (Laplace μ) := by
    filter_upwards [gt_mem_nhds ht] with u hu
    simp [g,retract,max_eq_left (show 2*u-1 ≤ 0 by linarith)]
  refine ⟨fun t ht => (hd t ht).differentiableAt,g,?_,?_,?_,?_⟩
  · have hr : ContDiff ℝ 3 retract := by
      have hp : ContDiff ℝ 3 (fun t : ℝ => max 0 t ^ 4) := by simpa using hinge_smooth 3
      exact contDiff_id.sub (hp.comp (show ContDiff ℝ 3 (fun t : ℝ => 2*t-1) by fun_prop))
    rw [contDiff_iff_contDiffAt]
    intro t
    have h : ContDiffOn ℝ 3 (deriv (Laplace μ)) (Set.Iio 1) := by simpa using hc 3 1
    exact (h.contDiffAt (gt_mem_nhds (retract_lt t))).comp t hr.contDiffAt
  · intro t ht
    rw [(heq ht).eq_of_nhds]
    exact hd t (by linarith)
  · intro n t ht
    rw [(heq ht).iteratedDeriv_eq n,← iteratedDeriv_succ']
    exact (hM202 μ hμ (n+1) t (by linarith)).2.2
  · have he : deriv f =ᶠ[𝓝 (-1:ℝ)] deriv (Laplace μ) := by
      filter_upwards [gt_mem_nhds (by norm_num : (-1:ℝ) < 1)] with t ht using (hd t ht).deriv
    rw [(heq (by norm_num : (-1:ℝ) < 1/2)).deriv_eq,iteratedDeriv_succ,iteratedDeriv_one,
      he.deriv_eq]

private theorem peano (hM403 : M403) {m} (b t : Fin m → ℝ)
    (ht : ∀ i, t i ∈ Set.Icc (-1) (1/3))
    (hzero : ∑ i,b i = 0) (htail : ∀ z, 0 ≤ truncPower b t 2 z)
    (g : ℝ → ℝ) (hg : ContDiff ℝ 3 g)
    (hp : ∀ n x, x < 1/2 → 0 < iteratedDeriv n g x) :
    deriv g (-1) * (∑ i, b i * t i) ≤ ∑ i, b i * g (t i) := by
  have ht' := hM403 m 2 b t (-1) (1/3) g (by decide) (by norm_num) ht (by simpa using hg)
  have hi : 0 ≤ (∫ z in Set.Icc (-1:ℝ) (1/3), iteratedDeriv (2+1) g z * truncPower b t 2 z) :=
    setIntegral_nonneg measurableSet_Icc
      (fun z hz => mul_nonneg (hp _ _ (by linarith [hz.2])).le (htail z))
  have h₁ : (∑ i, b i * (t i - -1)) = ∑ i, b i * t i := by
    simp [mul_add,Finset.sum_add_distrib,hzero]
  have h₂ : 0 ≤ ∑ i, b i * (t i - -1)^2 := by
    simpa only [truncPower,max_eq_right (sub_nonneg.mpr (ht _).1)] using htail (-1)
  rw [ht']
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,
    pow_zero,mul_one,hzero,mul_zero,pow_one,h₁,iteratedDeriv_one,Nat.factorial_zero,
    Nat.factorial_one,Nat.cast_one,div_one]
  exact le_add_of_le_of_nonneg
    (le_add_of_le_of_nonneg le_rfl (mul_nonneg (div_nonneg (hp _ _ (by norm_num)).le
      (by positivity)) h₂)) (div_nonneg hi (by positivity))

variable {n : ℕ}

/-- The local ordered edge type avoids importing a later appendix. -/
private abbrev PairIdx (m : ℕ) := {e : Fin m × Fin m // e.1 < e.2}

private theorem edge_sum (g : Fin n → Fin n → ℝ) :
    (∑ e : PairIdx n, g e.val.1 e.val.2) =
      ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), g i j := by
  let p := fun e : Fin n × Fin n => e.1 < e.2
  have h := Finset.sum_subtype (p:=p) (F:=inferInstanceAs (Fintype (PairIdx n)))
    (Finset.univ.filter p) (by intro e; simp) (fun e => g e.1 e.2)
  rw [← h,Finset.sum_filter,Fintype.sum_prod_type]
  simp only [Finset.sum_filter]



private def path (A B t : ℝ) := movingFour A B t t
private def valid (A B t : ℝ) := heightBox (A+t) (B+t) (B-t) (A-t)

private theorem valid_near {A B x} (h : valid A B x) : ∀ᶠ u in 𝓝 x, valid A B u := by
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩
  filter_upwards [lt_mem_nhds (by linarith : -A < x),
    lt_mem_nhds (by linarith : -B < x),gt_mem_nhds (by linarith : x < B),
    gt_mem_nhds (by linarith : x < A),gt_mem_nhds (by linarith : x < 1-A),
    gt_mem_nhds (by linarith : x < 1-B),lt_mem_nhds (by linarith : B-1 < x),
    lt_mem_nhds (by linarith : A-1 < x)] with u h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  unfold valid heightBox
  exact ⟨by linarith,by linarith,by linarith,by linarith,
    by linarith,by linarith,by linarith,by linarith⟩

private theorem sq_lt {a : ℝ} (h : 0 < a) (h' : a < 1) : a^2 < 1 := by nlinarith

private theorem path_smooth {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p : V} {A B x : V → ℝ} (hA : ContDiffAt ℝ 2 A p)
    (hB : ContDiffAt ℝ 2 B p) (hx : ContDiffAt ℝ 2 x p)
    (h : valid (A p) (B p) (x p)) : ContDiffAt ℝ 2 (fun v => path (A v) (B v) (x v)) p := by
  have rad {u : V → ℝ} (hu : ContDiffAt ℝ 2 u p) (hs : u p ^ 2 < 1) :
      ContDiffAt ℝ 2 (fun v => rimRadius (u v)) p :=
    (contDiffAt_const.sub (hu.pow 2)).sqrt (sub_pos.mpr hs).ne'
  rcases h with ⟨ha,hb,hc,hd,ha',hb',hc',hd'⟩
  have h₀ := hA.add hx
  have h₁ := (hB.add hx).neg
  have h₂ := hB.sub hx
  have h₃ := (hA.sub hx).neg
  have r₀ := rad h₀ (sq_lt ha ha')
  have r₁ := rad h₁ (by simpa only [neg_sq] using sq_lt hb hb')
  have r₂ := rad h₂ (sq_lt hc hc')
  have r₃ := rad h₃ (by simpa only [neg_sq] using sq_lt hd hd')
  have point {u v w : V → ℝ} (hu : ContDiffAt ℝ 2 u p)
      (hv : ContDiffAt ℝ 2 v p) (hw : ContDiffAt ℝ 2 w p) :
      ContDiffAt ℝ 2 (fun z => xyz (u z) (v z) (w z)) p := by
    apply (contDiffAt_piLp 2).mpr
    intro i
    fin_cases i
    · exact hu
    · exact hv
    · exact hw
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact point r₀ contDiffAt_const h₀
  · exact point r₀.neg contDiffAt_const h₀
  · exact point r₁ contDiffAt_const h₁
  · exact point r₁.neg contDiffAt_const h₁
  · exact point contDiffAt_const r₂ h₂
  · exact point contDiffAt_const r₂.neg h₂
  · exact point contDiffAt_const r₃ h₃
  · exact point contDiffAt_const r₃.neg h₃

private abbrev N := Fintype.card (PairIdx 8)
private def order : Fin N ≃ PairIdx 8 := (Fintype.equivFin _).symm
private def t (X : Points 8) (i : Fin N) := ⟪X (order i).val.1,X (order i).val.2⟫

private theorem energy (X : Points 8) (f : ℝ → ℝ) :
    Energy (dot f) X = ∑ i, f (t X i) := by
  unfold Energy dot t
  rw [← edge_sum (fun i j => f ⟪X i,X j⟫)]
  exact (Fintype.sum_equiv order _ _ (by intro i; rfl)).symm

private theorem energy_d {A B x} (h : valid A B x)
    (hc : Configuration (path A B x)) (hm : MaxLe (path A B x) (1/3)) :
    ∃ b r : Fin N → ℝ, (∀ i, r i ∈ Set.Icc (-1) (1/3)) ∧
      ∀ f g : ℝ → ℝ, (∀ u, u < 1/2 → HasDerivAt f (g u) u) →
        HasDerivAt (fun v => Energy (dot f) (path A B v)) (∑ i, b i * g (r i)) x := by
  let S := fun i v => t (path A B v) i
  have hs : ContDiffAt ℝ 2 (path A B) x :=
    path_smooth (A:=fun _ : ℝ => A) (B:=fun _ => B) (x:=fun v => v)
      contDiffAt_const contDiffAt_const contDiffAt_id h
  have ht (i) : S i x ∈ Set.Icc (-1) (1/3) := by
    refine ⟨?_,hm _ _ (order i).property⟩
    have hb := abs_real_inner_le_norm (path A B x (order i).val.1)
      (path A B x (order i).val.2)
    rw [hc.2,hc.2,one_mul] at hb
    exact (abs_le.mp hb).1
  refine ⟨fun i => deriv (S i) x,fun i => S i x,ht,?_⟩
  intro f g hd
  simp only [energy]
  apply HasDerivAt.fun_sum
  intro i _
  have hi : DifferentiableAt ℝ (S i) x :=
    ((contDiffAt_pi.mp hs (order i).val.1).inner ℝ
      (contDiffAt_pi.mp hs (order i).val.2)).differentiableAt (by norm_num)
  rw [mul_comm]
  exact (hd _ (by linarith [(ht i).2])).comp x hi.hasDerivAt

private theorem moment_one (hM701 : M701) {A B x} (h : valid A B x) :
    HasDerivAt (fun u => moment (path A B u) 1) 0 x := by
  refine (hasDerivAt_const x (-4:ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [valid_near h] with u hu
  rcases hu with ⟨ha,hb,hc,hd,ha',hb',hc',hd'⟩
  have hd := (hM701.1 (A+u) (-(B+u)) (B-u) (-(A-u))
    (abs_le.mpr ⟨by linarith,ha'.le⟩) (abs_le.mpr ⟨by linarith,by linarith⟩)
    (abs_le.mpr ⟨by linarith,hc'.le⟩) (abs_le.mpr ⟨by linarith,by linarith⟩)).1
  change moment (path A B u) 1 + 4 = _ at hd
  linarith

private theorem master (hM821 : M821) (hM822 : M822) (hM823 : M823)
    (hM701 : M701) (hM403 : M403) {A B x} (h : centerRange A B x)
    {f g : ℝ → ℝ} (hg : ContDiff ℝ 3 g)
    (hd : ∀ u, u < 1/2 → HasDerivAt f (g u) u)
    (hp : ∀ n u, u < 1/2 → 0 < iteratedDeriv n g u) :
    DifferentiableAt ℝ (fun v => Energy (dot f) (path A B v)) x ∧
    deriv g (-1) * deriv (fun v => moment (path A B v) 2) x / 2 ≤
      deriv (fun v => Energy (dot f) (path A B v)) x := by
  obtain ⟨b,r,hr,he⟩ := energy_d (A:=A) (B:=B) (x:=x) h.2.2.1
    ((hM821 A B x h).1 x ⟨h.1.le,le_rfl⟩).1 h.2.2.2
  have h₁ : ∑ i, b i = 0 := by
    have hm := he (fun t => t ^ 1) (fun _ => 1) (fun t _ => by simpa using hasDerivAt_id' t)
    simpa only [mul_one] using hm.unique (moment_one hM701 h.2.2.1)
  have h₂ : deriv (fun v => moment (path A B v) 2) x = 2 * ∑ i, b i * r i := by
    have hm := he (fun t => t ^ 2) (fun t => 2*t) (fun t _ => by
      simpa [Pi.pow_def] using (hasDerivAt_id' t).pow 2)
    refine hm.deriv.trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have h₃ (z) : 0 ≤ truncPower b r 2 z := by
    have hm := he (fun t => max 0 (t-z) ^ 3 / 3) (fun t => max 0 (t-z) ^ 2)
      (fun t _ => cubic z t)
    have hn : 0 ≤ tailDerivative A B x z :=
      (le_total 0 z).elim (hM822 _ _ _ h z) (hM823 _ _ _ h z)
    unfold truncPower
    rw [← hm.deriv]
    exact hn
  refine ⟨(he f g hd).differentiableAt,?_⟩
  rw [(he f g hd).deriv,h₂]
  linarith only [peano hM403 b r hr h₁ h₃ g hg hp]

private theorem max_via_energy (X : Points 8) (q : ℝ) :
    MaxLe X q ↔ Energy (dot (fun t => max 0 (t-q))) X = 0 := by
  unfold MaxLe Energy dot
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => le_max_left _ _))]
  simp only [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => le_max_left (0:ℝ) _),
    Finset.mem_univ,Finset.mem_filter,true_and,forall_true_left,max_eq_left_iff,sub_nonpos]


private theorem cap {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hu' : u < 1) (hv' : v < 1) :
    rimRadius u * rimRadius v - u*v ≤ 1/3 ↔
      8/9 ≤ u^2 + v^2 + 2/3*(u*v) := by
  have hn : 0 ≤ rimRadius u * rimRadius v :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsq : (rimRadius u * rimRadius v)^2 = (1-u^2)*(1-v^2) := by
    rw [mul_pow,rimRadius_sq (sq_lt hu hu').le,rimRadius_sq (sq_lt hv hv').le]
  have hpos : 0 < 1/3 + u*v := by positivity
  constructor
  · intro h
    have h' := pow_le_pow_left₀ hn (show rimRadius u * rimRadius v ≤ 1/3 + u*v by linarith) 2
    nlinarith only [h',hsq]
  · intro h
    have h' : (rimRadius u * rimRadius v)^2 ≤ (1/3 + u*v)^2 := by nlinarith only [h,hsq]
    linarith only [le_of_sq_le_sq h' hpos.le]

private def quad (u v : ℝ) := u^2+v^2+2/3*(u*v)

private theorem max_aux {a b c d : ℝ} (h : heightBox a b c d)
    (ha : a^2 ≤ 2/3) (hb : b^2 ≤ 2/3) (hc : c^2 ≤ 2/3) (hd : d^2 ≤ 2/3)
    (h₁ : a*c ≤ 1/3) (h₂ : b*d ≤ 1/3)
    (h₃ : 8/9 ≤ quad a b) (h₄ : 8/9 ≤ quad c d) :
    MaxLe (signedHeights a b c d) (1/3) := by
  rcases h with ⟨pa,pb,pc,pd,qa,qb,qc,qd⟩
  rw [max_via_energy,energy_signedHeights _ (sq_lt pa qa).le
    (sq_lt pb qb).le (sq_lt pc qc).le (sq_lt pd qd).le]
  have hz (u : ℝ) (hu : u ≤ 1/3) : max 0 (u-1/3) = 0 := max_eq_left (sub_nonpos.mpr hu)
  have hn (u v : ℝ) (pu : 0 < u) (pv : 0 < v) :
      -(rimRadius u * rimRadius v) - u*v ≤ 1/3 := by
    have hr : 0 ≤ rimRadius u * rimRadius v :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    linarith only [hr,mul_pos pu pv]
  rw [hz _ (by linarith only [ha] : 2*a^2-1 ≤ 1/3),
    hz _ (by linarith only [hb] : 2*b^2-1 ≤ 1/3),
    hz _ (by linarith only [hc] : 2*c^2-1 ≤ 1/3),
    hz _ (by linarith only [hd] : 2*d^2-1 ≤ 1/3),
    hz _ ((cap pa pb qa qb).mpr h₃),hz _ (hn a b pa pb),
    hz _ ((cap pc pd qc qd).mpr h₄),hz _ (hn c d pc pd),
    hz _ h₁,hz _ h₂,hz _ (by linarith [mul_pos pa pd] : -(a*d) ≤ 1/3),
    hz _ (by linarith [mul_pos pb pc] : -(b*c) ≤ 1/3)]
  norm_num

private structure Closed (A B : ℝ) : Prop where
  pos : 0 < B
  ord : B ≤ A
  top : A^2 ≤ 2/3
  cross : A*B ≤ 1/3
  low : 8/9 ≤ quad A B

variable {A B : ℝ}

private theorem Closed.ap (h : Closed A B) : 0 < A := h.pos.trans_le h.ord
private theorem Closed.a1 (h : Closed A B) : A < 1 := by nlinarith only [h.top]
private theorem Closed.b1 (h : Closed A B) : B < 1 := h.ord.trans_lt h.a1
private theorem Closed.bsq (h : Closed A B) : B^2 ≤ 2/3 :=
  (pow_le_pow_left₀ h.pos.le h.ord 2).trans h.top
private theorem Closed.valid (h : Closed A B) : valid A B 0 := by
  simp only [M825.valid,heightBox,add_zero,sub_zero]
  exact ⟨h.ap,h.pos,h.pos,h.ap,h.a1,h.b1,h.b1,h.a1⟩

private theorem Closed.max (h : Closed A B) : MaxLe (path A B 0) (1/3) := by
  simp only [path,movingFour,add_zero,sub_zero]
  exact max_aux ⟨h.ap,h.pos,h.pos,h.ap,h.a1,h.b1,h.b1,h.a1⟩ h.top h.bsq h.bsq h.top
    h.cross (by rw [mul_comm];exact h.cross) h.low
    (by unfold quad;rw [add_comm (B^2),mul_comm B];exact h.low)

private theorem closed_of_max (hB : 0 < B) (ho : B ≤ A) (hA : A < 1)
    (hm : MaxLe (path A B 0) (1/3)) : Closed A B := by
  have ha := hm 0 1 (by decide)
  have hb := hm 0 4 (by decide)
  have hc := hm 0 2 (by decide)
  dsimp [path,movingFour,signedHeights,fourHeights] at ha hb hc
  rw [inner_xyz] at ha hb hc
  simp only [add_zero,sub_zero,mul_zero,zero_mul,zero_add,rimRadius_neg,mul_neg,← sq,
    rimRadius_sq (sq_lt (hB.trans_le ho) hA).le] at ha hb hc
  exact ⟨hB,ho,by linarith only [ha],hb,(cap (hB.trans_le ho) hB hA (ho.trans_lt hA)).mp
    (by linarith only [hc])⟩


private theorem near_pair {a b} (ha : a^2 < (2:ℝ)/3) (hb : b^2 < 2/3)
    (hc : a*b < 1/3) (hq : 8/9 < quad a b) :
    ∀ᶠ u in 𝓝 (0:ℝ), (a+u)^2 < 2/3 ∧ (b+u)^2 < 2/3 ∧ (a+u)*(b-u) < 1/3 ∧
      8/9 < quad (a+u) (b+u) := by
  have f₁ : ContinuousAt (fun u => (a+u)^2) 0 := by fun_prop
  have f₂ : ContinuousAt (fun u => (b+u)^2) 0 := by fun_prop
  have f₃ : ContinuousAt (fun u => (a+u)*(b-u)) 0 := by fun_prop
  have f₄ : ContinuousAt (fun u => quad (a+u) (b+u)) 0 := by unfold quad;fun_prop
  exact (f₁.eventually (gt_mem_nhds (by simpa using ha : (a+0)^2 < 2/3))).and
    ((f₂.eventually (gt_mem_nhds (by simpa using hb : (b+0)^2 < 2/3))).and
      ((f₃.eventually (gt_mem_nhds (by simpa using hc : (a+0)*(b-0) < 1/3))).and
        (f₄.eventually (lt_mem_nhds (by simpa using hq : 8/9 < quad (a+0) (b+0))))))

private theorem inner_range (h : Closed A B) (ho : B < A) (ha : A^2 < 2/3)
    (hc : A*B < 1/3) (hq : 8/9 < quad A B) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), centerRange A B u := by
  have hb : B^2 < 2/3 := (pow_le_pow_left₀ h.pos.le ho.le 2).trans_lt ha
  have pos := near_pair ha hb hc hq
  have neg : Tendsto (fun u : ℝ => -u) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun u : ℝ => -u) (0:ℝ) := by fun_prop
    simpa only [neg_zero] using hc.tendsto
  have h' := ((valid_near h.valid).and (pos.and (neg.eventually pos))).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin,h'] with u hu hs
  obtain ⟨hv,⟨a,b,c,d⟩,e,f,g,k⟩ := hs
  simp only [← sub_eq_add_neg,sub_neg_eq_add] at e f g k
  have g' : (B+u)*(A-u) ≤ 1/3 := by rw [mul_comm];exact g.le
  have k' : 8/9 ≤ quad (B-u) (A-u) := by
    unfold quad
    rw [add_comm ((B-u)^2),mul_comm (B-u)]
    exact k.le
  exact ⟨hu,ho,hv,max_aux hv a.le b.le f.le e.le c.le g' d.le k'⟩
private theorem dcont {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p : V} {x : ℝ} {m : WithTop ℕ∞} {F : V → ℝ → ℝ}
    (h : ContDiffAt ℝ (m+1) (Function.uncurry F) (p,x)) :
    ContDiffAt ℝ m (fun y : V × ℝ => deriv (F y.1) y.2) (p,x) := by
  let G := fun y : V × ℝ => F y.1
  have hc : ContDiffAt ℝ (m+1) (Function.uncurry G) ((p,x),x) :=
    h.comp (g:=Function.uncurry F) (f:=fun z : (V × ℝ) × ℝ => (z.1.1,z.2)) _ (show ContDiffAt ℝ (m+1) (fun z : (V × ℝ) × ℝ => (z.1.1,z.2)) ((p,x),x)
      by fun_prop)
  exact (hc.fderiv_succ (g:=fun y : V × ℝ => y.2) contDiffAt_snd).clm_apply
    (contDiffAt_const (c:=1))

private def Eval (f : ℝ → ℝ) (y : ℝ × ℝ) (u : ℝ) :=
  Energy (dot f) (path y.1 y.2 u)

private theorem smooth_eval {f g : ℝ → ℝ} (hg : ContDiff ℝ 3 g)
    (hd : ∀ u, u < 1/2 → HasDerivAt f (g u) u)
    {A B : ℝ} (h : valid A B 0) (hm : MaxLe (path A B 0) (1/3)) :
    ContDiffAt ℝ 2 (Function.uncurry (Eval f)) ((A,B),0) := by
  have hc : ContDiffOn ℝ (1+1) f (Set.Iio (1/2)) := by
    rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Iio]
    refine ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt,by simp,?_⟩
    exact (hg.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 3)).contDiffOn.congr fun u hu =>
      (hd u hu).deriv
  let Y := fun y : (ℝ × ℝ) × ℝ => path y.1.1 y.1.2 y.2
  have hy : ContDiffAt ℝ 2 Y ((A,B),0) :=
    path_smooth (A:=fun y : (ℝ × ℝ) × ℝ => y.1.1)
      (B:=fun y => y.1.2) (x:=fun y => y.2) (by fun_prop) (by fun_prop) contDiffAt_snd h
  show ContDiffAt ℝ 2 (fun y => Energy (dot f) (Y y)) ((A,B),0)
  simp only [energy]
  apply ContDiffAt.sum
  intro i _
  have ht : ContDiffAt ℝ 2 (fun y => t (Y y) i) ((A,B),0) :=
    (contDiffAt_pi.mp hy (order i).val.1).inner ℝ (contDiffAt_pi.mp hy (order i).val.2)
  have hu : t (Y ((A,B),0)) i < 1/2 :=
    lt_of_le_of_lt (hm _ _ (order i).property) (by norm_num)
  exact (hc.contDiffAt (gt_mem_nhds hu)).comp (f:=fun y => t (Y y) i) _ ht

private def curv (f : ℝ → ℝ) (y : ℝ × ℝ) := iteratedDeriv 2 (Eval f y) 0

private theorem curv_cont {f : ℝ → ℝ}
    (hc : ContDiffAt ℝ 2 (Function.uncurry (Eval f)) ((A,B),0)) :
    ContinuousAt (curv f) (A,B) := by
  have hd : ContDiffAt ℝ 1 (Function.uncurry (fun y => deriv (Eval f y))) ((A,B),0) :=
    dcont (m:=1) (F:=Eval f) hc
  have hh := dcont (m:=0) (F:=fun y => deriv (Eval f y)) hd
  have he : curv f = fun y => deriv (deriv (Eval f y)) 0 := by
    funext y
    rw [curv,iteratedDeriv_succ,iteratedDeriv_one]
  rw [he]
  exact hh.continuousAt.comp (f:=fun y : ℝ × ℝ => (y,(0:ℝ)))
    (continuousAt_id.prodMk_nhds continuousAt_const)

private theorem moment_two (hM701 : M701) {x : ℝ} (h : valid A B x) :
    deriv (fun u => moment (path A B u) 2) x =
      (32*(3*(A^2+B^2)-2+(A+B)^2)+192*x^2)*x := by
  let D := 3*(A^2+B^2)-2+(A+B)^2
  let C := 20/3 + 3*(2*(A^2+B^2)-4/3)^2
  have h₀ : HasDerivAt (fun u : ℝ => C + 16*D*u^2 + 48*u^4)
      ((32*D+192*x^2)*x) x := by
    have h₁ := ((((hasDerivAt_id' x).pow 2).const_mul (16*D)).const_add C).add
      (((hasDerivAt_id' x).pow 4).const_mul 48)
    convert h₁ using 1
    norm_num
    ring
  refine (h₀.congr_of_eventuallyEq ?_).deriv
  filter_upwards [valid_near h] with u hu
  rcases hu with ⟨ha,hb,hc,hd,ha',hb',hc',hd'⟩
  have h₂ := (hM701.1 (A+u) (-(B+u)) (B-u) (-(A-u))
    (abs_le.mpr ⟨by linarith,ha'.le⟩) (abs_le.mpr ⟨by linarith,by linarith⟩)
    (abs_le.mpr ⟨by linarith,hc'.le⟩) (abs_le.mpr ⟨by linarith,by linarith⟩)).2
  change moment (path A B u) 2 = _ at h₂
  rw [h₂]
  unfold C D
  ring

private theorem even_at_zero (f : ℝ → ℝ) (h : valid A B 0)
    (hd : DifferentiableAt ℝ (Eval f (A,B)) 0) :
    deriv (Eval f (A,B)) 0 = 0 := by
  have he : (fun v : ℝ => Eval f (A,B) (-v)) =ᶠ[𝓝 0] Eval f (A,B) := by
    filter_upwards [valid_near h] with v hv
    rcases hv with ⟨pa,pb,pc,pd,qa,qb,qc,qd⟩
    have a := (sq_lt pa qa).le
    have b := (sq_lt pb qb).le
    have c := (sq_lt pc qc).le
    have d := (sq_lt pd qd).le
    simp only [Eval,path,movingFour,← sub_eq_add_neg,sub_neg_eq_add]
    rw [energy_signedHeights _ a b c d,energy_signedHeights _ d c b a]
    simp only [mul_comm]
    ring
  have hd' : HasDerivAt (Eval f (A,B)) (deriv (Eval f (A,B)) 0) (-0) := by
    rw [neg_zero]
    exact hd.hasDerivAt
  have h₁ := (hd'.comp 0 (hasDerivAt_id' (0:ℝ)).neg).congr_of_eventuallyEq he.symm
  linarith only [h₁.deriv]

private theorem interior (hM821 : M821) (hM822 : M822) (hM823 : M823)
    (hM701 : M701) (hM403 : M403) {f g : ℝ → ℝ} (hg : ContDiff ℝ 3 g)
    (hd : ∀ u, u < 1/2 → HasDerivAt f (g u) u)
    (hp : ∀ n u, u < 1/2 → 0 < iteratedDeriv n g u)
    (h : Closed A B) (ho : B < A) (ha : A^2 < 2/3)
    (hc : A*B < 1/3) (hq : 8/9 < quad A B) :
    32/3 * deriv g (-1) ≤ curv f (A,B) := by
  let F := Eval f (A,B)
  have hsm := smooth_eval hg hd h.valid h.max
  have hF : ContDiffAt ℝ 2 F 0 :=
    hsm.comp 0 (show ContDiffAt ℝ 2 (fun t : ℝ => ((A,B),t)) 0 from
      contDiffAt_const.prodMk contDiffAt_id)
  have hF' : ContDiffAt ℝ 1 (deriv F) 0 := hF.derivWithin (by norm_num)
  have he : deriv F 0 = 0 := even_at_zero f h.valid (hF.differentiableAt (by norm_num))
  have ht := (hF'.differentiableAt (by norm_num)).hasDerivAt.tendsto_slope_zero_right
  rw [curv,iteratedDeriv_succ,iteratedDeriv_one]
  apply ge_of_tendsto ht
  filter_upwards [inner_range h ho ha hc hq] with u hu
  have h₁ := (master hM821 hM822 hM823 hM701 hM403 hu hg hd hp).2
  rw [moment_two hM701 (A:=A) (B:=B) (x:=u) hu.2.2.1] at h₁
  have hp' : 0 < deriv g (-1) := by simpa using hp 1 (-1) (by norm_num)
  have hsum : 2/3 ≤ A^2+B^2 := by
    have hl := h.low
    unfold quad at hl
    nlinarith only [hl,sq_nonneg (A-B)]
  have hn : 32/3 ≤ (32*(3*(A^2+B^2)-2+(A+B)^2)+192*u^2)/2 := by
    nlinarith only [hsum,mul_pos h.ap h.pos,sq_nonneg u]
  rw [zero_add,he,sub_zero,smul_eq_mul,le_inv_mul_iff₀ hu.1]
  exact le_trans (by nlinarith only [mul_le_mul_of_nonneg_left hn (mul_pos hp' hu.1).le]) h₁

private theorem closed_bound {H : ℝ × ℝ → ℝ} {L : ℝ}
    (hc : ∀ {a b}, Closed a b → ContinuousAt H (a,b))
    (hint : ∀ {a b}, Closed a b → b < a → a^2 < 2/3 → a*b < 1/3 →
      8/9 < quad a b → L ≤ H (a,b)) (h : Closed A B) : L ≤ H (A,B) := by
  have moveA {a b} (h : Closed a b) (ho : b < a) (hp : a*b < 1/3)
      (hq : 8/9 < quad a b) : L ≤ H (a,b) := by
    have he : ContinuousAt (fun x => H (x,b)) a :=
      (hc h).comp (f:=fun x => (x,b)) (by fun_prop)
    have hf : ContinuousAt (fun x => quad x b) a := by unfold quad;fun_prop
    apply ge_of_tendsto (he.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Iio a)))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ho),
      mem_nhdsWithin_of_mem_nhds (hf.eventually (lt_mem_nhds hq))] with x hx hbx hq'
    change x < a at hx
    have hx₀ := h.pos.trans hbx
    have hx' : x^2 < 2/3 := lt_of_lt_of_le (by nlinarith : x^2 < a^2) h.top
    have hp' := lt_trans (mul_lt_mul_of_pos_right hx h.pos) hp
    exact hint ⟨h.pos,hbx.le,hx'.le,hp'.le,hq'.le⟩ hbx hx' hp' hq'
  have moveB {a b} (h : Closed a b) (ho : b < a) : L ≤ H (a,b) := by
    have he : ContinuousAt (fun x => H (a,x)) b :=
      (hc h).comp (f:=fun x => (a,x)) (by fun_prop)
    rcases lt_or_eq_of_le h.cross with hp|hp
    · have hf : ContinuousAt (fun x => a*x) b := by fun_prop
      apply ge_of_tendsto (he.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi b)))
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ho),
        mem_nhdsWithin_of_mem_nhds (hf.eventually (gt_mem_nhds hp))] with x hx hxa hp'
      change b < x at hx
      have hx₀ := h.pos.trans hx
      have hq' : 8/9 < quad a x := by
        refine lt_of_le_of_lt h.low ?_
        unfold quad
        nlinarith only [mul_lt_mul_of_pos_left hx h.ap,mul_pos (sub_pos.mpr hx)
          (add_pos hx₀ h.pos)]
      exact moveA ⟨hx₀,hxa.le,h.top,hp'.le,hq'.le⟩ hxa hp' hq'
    · have hq : 8/9 < quad a b := by
        unfold quad
        nlinarith only [hp,sq_pos_of_ne_zero (sub_ne_zero.mpr ho.ne')]
      have hf : ContinuousAt (fun x => quad a x) b := by unfold quad;fun_prop
      apply ge_of_tendsto (he.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Iio b)))
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h.pos),
        mem_nhdsWithin_of_mem_nhds (hf.eventually (lt_mem_nhds hq))] with x hx hx₀ hq'
      change x < b at hx
      have hp' : a*x < 1/3 := (mul_lt_mul_of_pos_left hx h.ap).trans_eq hp
      exact moveA ⟨hx₀,(hx.trans ho).le,h.top,hp'.le,hq'.le⟩ (hx.trans ho) hp' hq'
  rcases lt_or_eq_of_le h.ord with ho|ho
  · exact moveB h ho
  subst B
  have ha : A^2 = 1/3 := by
    have hx := h.low
    unfold quad at hx
    nlinarith only [h.cross,hx]
  have hA := h.ap
  have he : 1/(3*A) = A := by
    apply (div_eq_iff (by positivity : (3:ℝ)*A ≠ 0)).mpr
    nlinarith only [ha]
  have hf : ContinuousAt (fun x : ℝ => (x,1/(3*x))) A := by fun_prop (disch:=positivity)
  have hh : ContinuousAt (fun x => H (x,1/(3*x))) A :=
    ContinuousAt.comp (f:=fun x => (x,1/(3*x))) (by simpa only [he] using hc h) hf
  have ht : ContinuousAt (fun x : ℝ => x^2) A := by fun_prop
  have hh' := hh.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi A))
  simp only [he] at hh'
  apply ge_of_tendsto hh'
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ht.eventually (gt_mem_nhds (by linarith : A^2 < 2/3)))]
    with x hx hx'
  change A < x at hx
  have hx₀ := hA.trans hx
  have h₀ : 0 < 1/(3*x) := by positivity
  have he' : x * (1/(3*x)) = 1/3 := by field_simp
  have h₁ : 1/(3*x) < x := by
    apply (div_lt_iff₀ (by positivity : (0:ℝ)<3*x)).mpr
    nlinarith only [ha,mul_pos (sub_pos.mpr hx) (add_pos hx₀ hA)]
  have h₂ : 8/9 < quad x (1/(3*x)) := by
    unfold quad
    nlinarith only [he',sq_pos_of_ne_zero (sub_ne_zero.mpr h₁.ne')]
  exact moveB ⟨h₀,h₁.le,hx'.le,he'.le,h₂.le⟩ h₁

private theorem penalty (hM701 : M701) (h : Closed A B) :
    iteratedDeriv 2 (fun u =>
      moment (movingFour A B (u/Real.sqrt 2) (-u/Real.sqrt 2)) 1) 0 = 32 := by
  have he : (fun u => moment (movingFour A B (u/Real.sqrt 2) (-u/Real.sqrt 2)) 1)
      =ᶠ[𝓝 0] (fun u => 16*u^2-4) := by
    have ht : Tendsto (fun u : ℝ => u/Real.sqrt 2) (𝓝 0) (𝓝 0) := by
      have ht' : ContinuousAt (fun u : ℝ => u/Real.sqrt 2) 0 := by fun_prop
      simpa only [zero_div] using ht'.tendsto
    filter_upwards [ht.eventually (valid_near h.valid)] with u hu
    have hh : 0 < Real.sqrt 2 := by positivity
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    set v := u/Real.sqrt 2
    rcases hu with ⟨pa,pb,pc,pd,qa,qb,qc,qd⟩
    have hm := (hM701.1 (A+v) (-(B-v)) (B+v) (-(A-v))
      (abs_le.mpr ⟨by linarith,qa.le⟩) (abs_le.mpr ⟨by linarith,by linarith⟩)
      (abs_le.mpr ⟨by linarith,qb.le⟩) (abs_le.mpr ⟨by linarith,by linarith⟩)).1
    simp only [neg_div,← sub_eq_add_neg,sub_neg_eq_add,movingFour,signedHeights]
    have hv : v^2 = u^2/2 := by unfold v;rw [div_pow,hs]
    linarith only [hm,hv]
  rw [he.iteratedDeriv_eq 2,iteratedDeriv_succ,iteratedDeriv_one]
  have h₁ : deriv (fun u : ℝ => 16*u^2-4) = fun u => 32*u := by
    ext u
    have hd := ((((hasDerivAt_id' u).pow 2).const_mul 16).sub_const 4).deriv
    convert hd using 1
    norm_num
    ring
  rw [h₁]
  simp

end

end M825

theorem verifiedM825 (hM821 : M821) (hM822 : M822) (hM823 : M823) (hM202 : M202) (hM201 : M201) (hM701 : M701) (hM403 : M403) : M825 := by
  intro A B hB ho hA hm
  have h := M825.closed_of_max hB ho hA hm
  refine ⟨?_,M825.penalty hM701 h⟩
  intro f hs
  obtain ⟨_,g,hg,hd,hp,he⟩ := M825.spectrum hM201 hM202 hs
  rw [← he]
  apply M825.closed_bound (H:=M825.curv f) _ _ h
  · intro a b h'
    exact M825.curv_cont (M825.smooth_eval hg hd h'.valid h'.max)
  · intro a b h'
    exact M825.interior hM821 hM822 hM823 hM701 hM403 hg hd hp h'

end Sphere.Proofs
