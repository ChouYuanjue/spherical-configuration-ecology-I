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

namespace M824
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

private theorem symm {A B u} (h : valid A B u) (f : ℝ → ℝ) :
    Energy (dot f) (path A B u) = Energy (dot f) (path B A u) ∧
    Energy (dot f) (path A B u) = Energy (dot f) (path A B (-u)) := by
  rcases h with ⟨ha,hb,hc,hd,ha',hb',hc',hd'⟩
  have a := (sq_lt ha ha').le
  have b := (sq_lt hb hb').le
  have c := (sq_lt hc hc').le
  have d := (sq_lt hd hd').le
  unfold path movingFour
  rw [energy_signedHeights _ a b c d,energy_signedHeights _ b a d c]
  simp only [← sub_eq_add_neg,sub_neg_eq_add]
  rw [energy_signedHeights _ d c b a]
  constructor <;> simp only [mul_comm] <;> ring

private theorem valid_swap {A B u} (h : valid A B u) : valid B A u := by
  rcases h with ⟨ha,hb,hc,hd,ha',hb',hc',hd'⟩
  exact ⟨hb,ha,hd,hc,hb',ha',hd',hc'⟩

private theorem valid_rev {A B u} (h : valid A B u) : valid A B (-u) := by
  rcases h with ⟨ha,hb,hc,hd,ha',hb',hc',hd'⟩
  simp only [valid,heightBox,← sub_eq_add_neg,sub_neg_eq_add]
  exact ⟨hd,hc,hb,ha,hd',hc',hb',ha'⟩

private theorem valid_scale {A B x} (h : valid A B x) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    valid A B (u*x) := by
  rcases h with ⟨ha,hb,hc,hd,ha',hb',hc',hd'⟩
  rcases hu with ⟨h₀,h₁⟩
  rcases le_total 0 x with h|h
  · have h₂ := mul_nonneg h₀ h
    have h₃ := mul_le_of_le_one_left h h₁
    unfold valid heightBox
    exact ⟨by linarith,by linarith,by linarith,by linarith,
      by linarith,by linarith,by linarith,by linarith⟩
  · have h₂ := mul_nonpos_of_nonneg_of_nonpos h₀ h
    have h₃ : x ≤ u*x := by nlinarith
    unfold valid heightBox
    exact ⟨by linarith,by linarith,by linarith,by linarith,
      by linarith,by linarith,by linarith,by linarith⟩

private theorem center (a b c d : ℝ) :
    Centered (signedHeights a b c d) ↔ a-b+c-d = 0 := by
  have he : (∑ i, signedHeights a b c d i) = xyz 0 0 (2*(a-b+c-d)) := by
    ext j
    fin_cases j <;>
      simp [signedHeights,fourHeights,Fin.sum_univ_eight,xyz]
    ring
  unfold Centered
  rw [he]
  constructor
  · intro h
    have h' := congrArg (fun p : E => p 2) h
    simpa [xyz] using h'
  · intro h
    rw [h,mul_zero]
    ext j
    fin_cases j <;> simp [xyz]

private theorem config {A B u} (h : valid A B u) (hm : MaxLe (path A B u) (1/3)) :
    Configuration (path A B u) ∧ Centered (path A B u) := by
  have hn (i) : ‖path A B u i‖ = 1 := by
    have H : ⟪path A B u i,path A B u i⟫ = 1 := by
      rcases h with ⟨ha,hb,hc,hd,ha',hb',hc',hd'⟩
      fin_cases i <;>
        dsimp [path,movingFour,signedHeights,fourHeights] <;> rw [inner_xyz] <;>
        simp only [rimRadius_neg,← sq,neg_sq,
          rimRadius_sq (sq_lt ha ha').le,rimRadius_sq (sq_lt hb hb').le,
          rimRadius_sq (sq_lt hc hc').le,rimRadius_sq (sq_lt hd hd').le] <;> ring
    rw [real_inner_self_eq_norm_sq] at H
    nlinarith only [H,norm_nonneg (path A B u i)]
  have sep (i j) (hij : i < j) (he : path A B u i = path A B u j) : False := by
    have hl := hm i j hij
    rw [he,real_inner_self_eq_norm_sq,hn] at hl
    norm_num at hl
  refine ⟨⟨?_,hn⟩,?_⟩
  · intro i j he
    rcases lt_trichotomy i j with hij|hij|hij
    · exact (sep i j hij he).elim
    · exact hij
    · exact (sep j i hij he.symm).elim
  · exact (center _ _ _ _).mpr (by ring)

private theorem final (A B : ℝ) :
    Preserves (path A B 0) (turn (Real.pi/2) 1 (-1)) := by
  let σ : Fin 8 → Fin 8 := ![6,7,4,5,3,2,1,0]
  have he (i) : turn (Real.pi/2) 1 (-1) (path A B 0 i) = path A B 0 (σ i) := by
    ext j
    fin_cases i <;> fin_cases j <;>
      simp [path,movingFour,signedHeights,fourHeights,turn,xyz,σ,rimRadius_neg]
  have hs : Function.Surjective σ := by unfold Function.Surjective;decide
  unfold Preserves
  rw [← Set.range_comp,show turn (Real.pi/2) 1 (-1) ∘ path A B 0 = path A B 0 ∘ σ
    from funext he]
  rw [Set.range_comp,hs.range_eq,Set.image_univ]

private def Good (A B x : ℝ) : Prop :=
  ∀ u ∈ Set.Icc (0:ℝ) 1, MaxLe (path A B (u*x)) (1/3) ∧
    ∀ f : ℝ → ℝ, Spectrum f →
      let F := fun v => Energy (dot f) (path A B (v*x))
      DifferentiableAt ℝ F u ∧ (0 < u → 0 < deriv F u)

private theorem transfer {A B x C D y} (h : valid A B x)
    (hs : ∀ u, valid A B (u*x) → ∀ f : ℝ → ℝ,
      Energy (dot f) (path A B (u*x)) = Energy (dot f) (path C D (u*y)))
    (hg : Good C D y) : Good A B x := by
  intro u hu
  obtain ⟨hm,hg'⟩ := hg _ hu
  have hv := valid_scale h hu
  refine ⟨?_,?_⟩
  · rw [max_via_energy,hs u hv,← max_via_energy]
    exact hm
  intro f hf
  have he : (fun v => Energy (dot f) (path A B (v*x))) =ᶠ[𝓝 u]
      (fun v => Energy (dot f) (path C D (v*y))) := by
    have hn : ContinuousAt (fun v => v*x) u := by fun_prop
    filter_upwards [hn.eventually (valid_near hv)] with v h using hs v h f
  exact ⟨(hg' f hf).1.congr_of_eventuallyEq he,fun hu' => he.deriv_eq.symm ▸ (hg' f hf).2 hu'⟩

private theorem not_square {A x} (hx : 0 < x) (h : valid A A x)
    (hm : MaxLe (path A A x) (1/3)) : False := by
  have h₁ := hm 4 6 (by decide)
  have h₂ := hm 2 6 (by decide)
  rcases h with ⟨_,_,hc,_,_,_,hc',_⟩
  dsimp [path,movingFour,signedHeights,fourHeights] at h₁ h₂
  rw [inner_xyz] at h₁ h₂
  simp only [rimRadius_neg,mul_zero,zero_add,mul_neg,neg_mul,neg_neg,
    ← sq,rimRadius_sq (sq_lt hc hc').le] at h₁ h₂
  nlinarith only [h₁,h₂,mul_pos hx hc]

private theorem canonical (hM821 : M821) (hM822 : M822) (hM823 : M823)
    (hM201 : M201) (hM202 : M202) (hM701 : M701) (hM403 : M403)
    {A B x} (h : centerRange A B x) : Good A B x := by
  intro u hu
  have hr : u*x ∈ Set.Icc 0 x :=
    ⟨mul_nonneg hu.1 h.1.le,mul_le_of_le_one_left h.1.le hu.2⟩
  obtain ⟨hc,_,hm⟩ := (hM821 _ _ _ h).1 _ hr
  have hv := valid_scale (A:=A) (B:=B) (x:=x) h.2.2.1 hu
  refine ⟨hm,?_⟩
  intro f hf
  obtain ⟨_,g,hg,hd,hp,_⟩ := spectrum hM201 hM202 hf
  obtain ⟨b,r,_,he⟩ := energy_d hv hc hm
  have hd' := (he f g hd).differentiableAt
  have hm' : HasDerivAt (fun v => v*x) x u := by
    simpa using (hasDerivAt_id' u).mul_const x
  have hg' := hd'.hasDerivAt.comp u hm'
  refine ⟨hg'.differentiableAt,?_⟩
  intro hu'
  have hr' : centerRange A B (u*x) := ⟨mul_pos hu' h.1,h.2.1,hv,hm⟩
  have hp' : 0 < deriv g (-1) := by simpa using hp 1 (-1) (by norm_num)
  have hpos := (div_pos (mul_pos hp' (hM821 _ _ _ hr').2.2) (by norm_num : (0:ℝ) < 2))
  have hh := (master hM821 hM822 hM823 hM701 hM403 hr' hg hd hp).2
  exact hg'.deriv.symm ▸ mul_pos (lt_of_lt_of_le hpos hh) h.1

private theorem normal {A B x} (hx : x ≠ 0) (h : valid A B x)
    (hm : MaxLe (path A B x) (1/3))
    (can : ∀ C D y, centerRange C D y → Good C D y) : Good A B x := by
  have nonneg {A B x} (hx : 0 < x) (h : valid A B x)
      (hm : MaxLe (path A B x) (1/3)) : Good A B x := by
    rcases lt_trichotomy B A with ht|rfl|ht
    · exact can A B x ⟨hx,ht,h,hm⟩
    · exact (not_square hx h hm).elim
    · have hm' : MaxLe (path B A x) (1/3) := by
        rw [max_via_energy,← (symm h _).1,← max_via_energy]
        exact hm
      exact transfer h (fun _ hu f => (symm hu f).1) (can B A x ⟨hx,ht,valid_swap h,hm'⟩)
  rcases lt_or_gt_of_ne hx with ht|ht
  · have hm' : MaxLe (path A B (-x)) (1/3) := by
      rw [max_via_energy,← (symm h _).2,← max_via_energy]
      exact hm
    apply transfer h _ (nonneg (neg_pos.mpr ht) (valid_rev h) hm')
    intro u hu f
    rw [mul_neg]
    exact (symm hu f).2
  · exact nonneg ht h hm

end

end M824

theorem verifiedM824 (hM821 : M821) (hM822 : M822) (hM823 : M823) (hM201 : M201) (hM202 : M202) (hM701 : M701) (hM403 : M403) : M824 := by
  intro a b c d h
  dsimp only
  intro hc hm hne
  let A := (a+d)/2
  let B := (b+c)/2
  let x := (a-d)/2
  have hs := (M824.center _ _ _ _).mp hc
  have ha : A+x = a := by unfold A x;ring
  have hb : B+x = b := by unfold B x;linarith
  have hd : A-x = d := by unfold A x;ring
  have he : B-x = c := by unfold B x;linarith
  have hv : M824.valid A B x := by unfold M824.valid;rw [ha,hb,he,hd];exact h
  have eq : signedHeights a b c d = M824.path A B x := by
    unfold M824.path movingFour
    rw [ha,hb,he,hd]
  rw [eq] at hm hne ⊢
  have hx : x ≠ 0 := by
    intro hx
    rw [hx] at hne
    exact hne (M824.final A B)
  have hg := M824.normal hx hv hm
    (fun _ _ _ => M824.canonical hM821 hM822 hM823 hM201 hM202 hM701 hM403)
  let γ := fun t => M824.path A B ((1-t)*x)
  have h01 {t : ℝ} (ht : t ∈ Set.Icc 0 1) : 1-t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  refine ⟨γ,by simp [γ],?_,?_,by simpa [γ] using M824.final A B,?_⟩
  · intro t ht
    have hd : ContDiffAt ℝ 2 γ t :=
      M824.path_smooth (A:=fun _ : ℝ => A) (B:=fun _ => B) (x:=fun v => (1-v)*x)
        contDiffAt_const contDiffAt_const (by fun_prop) (M824.valid_scale hv (h01 ht))
    exact (hd.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).contDiffWithinAt
  · intro t ht
    have hm' := (hg _ (h01 ht)).1
    have hc' := M824.config (M824.valid_scale hv (h01 ht)) hm'
    exact ⟨hc'.1,hc'.2,hm'⟩
  intro f hf
  let F := fun t => Energy (dot f) (γ t)
  let G := fun v => Energy (dot f) (M824.path A B (v*x))
  have hd {t : ℝ} (ht : t ∈ Set.Icc 0 1) : HasDerivAt F (deriv G (1-t) * -1) t := by
    have hd' : HasDerivAt (fun v : ℝ => 1-v) (-1) t := (hasDerivAt_id' t).const_sub 1
    exact ((hg _ (h01 ht)).2 f hf).1.hasDerivAt.comp t hd'
  have hn {t : ℝ} (ht : t ∈ Set.Icc 0 1) (ht' : t < 1) : deriv F t < 0 := by
    rw [(hd ht).deriv,mul_neg_one]
    exact neg_lt_zero.mpr (((hg _ (h01 ht)).2 f hf).2 (sub_pos.mpr ht'))
  refine ⟨hn ⟨le_rfl,zero_le_one⟩ zero_lt_one,
    strictAntiOn_of_deriv_neg (convex_Icc 0 1)
      (fun t ht => (hd ht).continuousAt.continuousWithinAt) ?_⟩
  rw [interior_Icc]
  exact fun _ ht => hn (Set.Ioo_subset_Icc_self ht) ht.2

end Sphere.Proofs
