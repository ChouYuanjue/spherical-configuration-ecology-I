import SphereTasks.Part2
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

noncomputable section
open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace ENNReal

namespace Sphere.Proofs
open Sphere.Tasks

namespace M209Aux

variable {s n k m : ℕ} {g f : ℝ → ℝ} {A : Set ℝ} {t : Fin s → ℝ}

def Smooth (g : ℝ → ℝ) (A : Set ℝ) :=
  ∀ k : ℕ, ∀ x ∈ A, DifferentiableAt ℝ (iteratedDeriv k g) x

lemma Smooth.diff (h : Smooth g A) {x : ℝ} (hx : x ∈ A) : DifferentiableAt ℝ g x := by
  simpa only [iteratedDeriv_zero] using h 0 x hx

lemma Smooth.neg (h : Smooth g A) : Smooth (-g) A := by
  intro k x hx
  rw [show iteratedDeriv k (-g) = -iteratedDeriv k g by funext y; exact iteratedDeriv_neg k g y]
  exact (h k x hx).neg

lemma jet_sub (ho : IsOpen A) (hg : Smooth g A) (hf : Smooth f A)
    (k : ℕ) {x : ℝ} (hx : x ∈ A) :
    iteratedDeriv k (g-f) x = iteratedDeriv k g x - iteratedDeriv k f x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have he : iteratedDeriv k (g-f) =ᶠ[𝓝 x] iteratedDeriv k g - iteratedDeriv k f :=
      eventually_of_mem (ho.mem_nhds hx) fun _ h => ih h
    rw [iteratedDeriv_succ,he.deriv_eq,deriv_sub (hg k _ hx) (hf k _ hx)]
    simp only [iteratedDeriv_succ]

lemma Smooth.sub (hg : Smooth g A) (hf : Smooth f A) (ho : IsOpen A) :
    Smooth (g-f) A := by
  intro k x hx
  have he : iteratedDeriv k (g-f) =ᶠ[𝓝 x] iteratedDeriv k g - iteratedDeriv k f :=
    eventually_of_mem (ho.mem_nhds hx) fun _ h => jet_sub ho hg hf k h
  exact he.differentiableAt_iff.mpr ((hg k x hx).sub (hf k x hx))

def Doubles (g : ℝ → ℝ) (t : Fin s → ℝ) (A : Set ℝ) :=
  ∀ i, t i ∈ A ∧ g (t i) = 0 ∧ deriv g (t i) = 0

lemma Doubles.van (h : Doubles g t A) (i : Fin s) {j : ℕ} (hj : j < 2) :
    iteratedDeriv j g (t i) = 0 := by
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · simpa using (h i).2.1
  · simpa only [iteratedDeriv_one] using (h i).2.2

lemma Doubles.count (h : Doubles g t A) (ht : Function.Injective t) (hz : ZeroBound g A m) :
    2*s ≤ m := by
  have e := hz s t (fun _ => 2) ht fun i => ⟨(h i).1,by decide,fun _ hj => h.van i hj⟩
  simpa [mul_comm] using e

lemma saturated (h : Doubles g t A) (ht : Function.Injective t)
    (hz : ZeroBound g A (2*s)) {x : ℝ} (hx : x ∈ A) (he : g x = 0) :
    x ∈ range t ∧ deriv g x = 0 ∧ iteratedDeriv 2 g x ≠ 0 := by
  classical
  have hm : x ∈ range t := by
    by_contra hn
    have hh := hz (s+1) (Fin.cons x t) (Fin.cons 1 (fun _ => 2))
      (Fin.cons_injective_iff.mpr ⟨hn,ht⟩) (by
        intro i
        cases i using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero]
          exact ⟨hx,by decide,fun j hj => by rw [show j = 0 by omega]; simpa using he⟩
        | succ i =>
          simp only [Fin.cons_succ]
          exact ⟨(h i).1,by decide,fun _ hj => h.van i hj⟩)
    simp [Fin.sum_univ_succ] at hh
    omega
  refine ⟨hm,?_⟩
  obtain ⟨l,rfl⟩ := hm
  refine ⟨(h l).2.2,?_⟩
  intro hc
  have hh := hz s t (fun i => 2 + if i = l then 1 else 0) ht (by
    intro i
    refine ⟨(h i).1,by omega,?_⟩
    intro j hj
    by_cases hl : i = l
    · subst i
      simp only [ite_true] at hj
      rcases lt_or_ge j 2 with hj'|hj'
      · exact h.van _ hj'
      · rw [show j = 2 by omega]
        exact hc
    · rw [ite_eq_right hl] at hj
      exact h.van _ hj)
  simp [Finset.sum_add_distrib] at hh
  omega

/-- A double zero with positive second derivative has a nonnegative
    neighbourhood. Only the ordinary mean value theorem is needed. -/
lemma local_min (ho : IsOpen A) (hg : Smooth g A) {x : ℝ} (hx : x ∈ A)
    (he : g x = 0) (hd : deriv g x = 0) (hp : 0 < iteratedDeriv 2 g x) :
    ∀ᶠ y in 𝓝 x, 0 ≤ g y := by
  have hu : ∀ᶠ y in 𝓝 x, y ∈ A ∧ 0 < iteratedDeriv 2 g y :=
    (ho.eventually_mem hx).and ((hg 2 x hx).continuousAt.eventually (lt_mem_nhds hp))
  obtain ⟨a,b,hx',hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
  have hs' (u : ℝ) (hu : u ∈ Ioo a b) : DifferentiableAt ℝ g u := hg.diff (hs hu).1
  have hm : StrictMonoOn (deriv g) (Ioo a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    · intro y hy
      simpa only [iteratedDeriv_one] using (hg 1 y (hs hy).1).continuousAt.continuousWithinAt
        (s := Ioo a b)
    · intro y hy
      simpa only [show 2 = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_zero]
        using (hs (interior_subset hy)).2
  have mv (u v : ℝ) (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b) (huv : u < v) :
      ∃ c ∈ Ioo u v, deriv g c = (g v - g u)/(v-u) := by
    have hb : Icc u v ⊆ Ioo a b := Icc_subset_Ioo hu.1 hv.2
    exact exists_deriv_eq_slope g huv
      (fun y hy => (hs' y (hb hy)).continuousAt.continuousWithinAt)
      (fun y hy => (hs' y (hb (Ioo_subset_Icc_self hy))).differentiableWithinAt)
  filter_upwards [isOpen_Ioo.mem_nhds hx'] with y hy
  rcases lt_trichotomy x y with hy'|hy'|hy'
  · obtain ⟨c,hc,eq⟩ := mv x y hx' hy hy'
    have hh := hm hx' ⟨hx'.1.trans hc.1,hc.2.trans hy.2⟩ hc.1
    rw [hd,eq,he,sub_zero] at hh
    rw [lt_div_iff₀ (sub_pos.mpr hy'),zero_mul] at hh
    exact hh.le
  · exact (hy' ▸ he.symm.le)
  · obtain ⟨c,hc,eq⟩ := mv y x hy hx' hy'
    have hh := hm ⟨hy.1.trans hc.1,hc.2.trans hx'.2⟩ hx' hc.2
    rw [hd,eq,he,div_lt_iff₀ (sub_pos.mpr hy')] at hh
    linarith

def plus (g : ℝ → ℝ) := {x | 0 < g x ∨ g x = 0 ∧ 0 < iteratedDeriv 2 g x}

lemma plus_open (ho : IsOpen A) (hg : Smooth g A) {x : ℝ} (hx : x ∈ A)
    (hd : g x = 0 → deriv g x = 0) (hp : x ∈ plus g) :
    x ∈ interior (plus g) := by
  rw [mem_interior_iff_mem_nhds]
  rcases hp with h|⟨he,hp⟩
  · exact ((hg.diff hx).continuousAt.eventually (lt_mem_nhds h)).mono fun _ hy => Or.inl hy
  · filter_upwards [local_min ho hg hx he (hd he) hp,
      (hg 2 x hx).continuousAt.eventually (lt_mem_nhds hp)] with y hy hy'
    exact hy.lt_or_eq.elim (fun h => Or.inl h) fun h => Or.inr ⟨h.symm,hy'⟩

lemma propagate (ho : IsOpen A) (hc : IsPreconnected A) (hg : Smooth g A)
    (h : Doubles g t A) (ht : Function.Injective t) (hz : ZeroBound g A (2*s))
    (hpos : ∃ x ∈ A, 0 < g x) :
    (∀ x ∈ A, x ∉ range t → 0 < g x) ∧ ∀ i, 0 < iteratedDeriv 2 g (t i) := by
  have known {x : ℝ} (hx : x ∈ A) (he : g x = 0) := saturated h ht hz hx he
  have cover : A ⊆ interior (plus g) ∪ interior (plus (-g)) := by
    intro x hx
    have pp := plus_open ho hg hx (fun he => (known hx he).2.1)
    have nn := plus_open ho hg.neg hx (by
      intro he
      have h0 : g x = 0 := by simpa using he
      rw [← iteratedDeriv_one,iteratedDeriv_neg,iteratedDeriv_one,(known hx h0).2.1,neg_zero])
    rcases lt_trichotomy 0 (g x) with hp|hp|hp
    · exact Or.inl (pp (Or.inl hp))
    · rcases lt_or_gt_of_ne (known hx hp.symm).2.2 with hl|hl
      · exact Or.inr (nn (Or.inr ⟨by simp [← hp],by rw [iteratedDeriv_neg]; linarith⟩))
      · exact Or.inl (pp (Or.inr ⟨hp.symm,hl⟩))
    · exact Or.inr (nn (Or.inl (neg_pos.mpr hp)))
  have dis : Disjoint (interior (plus g)) (interior (plus (-g))) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hp := interior_subset hx
    have hn := interior_subset hy
    simp only [plus,mem_ofPred_eq,Pi.neg_apply,iteratedDeriv_neg] at hp hn
    rcases hp with h|⟨h,h'⟩ <;> rcases hn with k|⟨k,k'⟩ <;> linarith
  obtain ⟨x,hx,h0⟩ := hpos
  have sub : A ⊆ plus g := Set.Subset.trans (hc.subset_left_of_subset_union
    isOpen_interior isOpen_interior dis cover
    ⟨x,hx,plus_open ho hg hx (fun he => (known hx he).2.1) (Or.inl h0)⟩) interior_subset
  refine ⟨?_,?_⟩
  · intro y hy hnot
    exact (sub hy).resolve_right fun he => hnot (known hy he.1).1
  · intro i
    exact ((sub (h i).1).resolve_left (not_lt.mpr (h i).2.1.le)).2

def D (u : ℝ) (g : ℝ → ℝ) (x : ℝ) := deriv g x - u * g x

variable {x : ℝ}

lemma jet (ho : IsOpen A) (hg : Smooth g A) (u : ℝ) (k : ℕ) (hx : x ∈ A) :
    iteratedDeriv k (D u g) x = iteratedDeriv (k+1) g x - u * iteratedDeriv k g x := by
  induction k generalizing x with
  | zero => simp [D]
  | succ k ih =>
    have he : iteratedDeriv k (D u g) =ᶠ[𝓝 x]
        fun y => iteratedDeriv (k+1) g y - u * iteratedDeriv k g y :=
      Filter.eventually_of_mem (ho.mem_nhds hx) fun _ h => ih h
    rw [iteratedDeriv_succ, he.deriv_eq,
      deriv_fun_sub (hg _ _ hx) ((hg _ _ hx).const_mul _),deriv_const_mul _ (hg _ _ hx)]
    simp only [iteratedDeriv_succ]

lemma Smooth.step (hg : Smooth g A) (ho : IsOpen A) (u : ℝ) : Smooth (D u g) A := by
  intro k x hx
  have he : iteratedDeriv k (D u g) =ᶠ[𝓝 x]
      fun y => iteratedDeriv (k+1) g y - u * iteratedDeriv k g y :=
    Filter.eventually_of_mem (ho.mem_nhds hx) fun _ h => jet ho hg u k h
  exact he.differentiableAt_iff.mpr ((hg _ _ hx).sub ((hg _ _ hx).const_mul _))

lemma factors_sub (ho : IsOpen A) (hg : Smooth g A) (hf : Smooth f A) (l : List ℝ)
    {x : ℝ} (hx : x ∈ A) :
    diffFactors l (g-f) x = diffFactors l g x - diffFactors l f x := by
  have agree (L : List ℝ) (u v : ℝ → ℝ) (he : EqOn u v A) (y : ℝ) (hy : y ∈ A) :
      diffFactors L u y = diffFactors L v y := by
    induction L generalizing u v y with
    | nil => exact he hy
    | cons c L ih =>
      rw [diffFactors,diffFactors]
      refine ih _ _ ?_ y hy
      intro z hz
      have eq : u =ᶠ[𝓝 z] v := eventually_of_mem (ho.mem_nhds hz) fun _ h => he h
      dsimp only
      rw [eq.deriv_eq,he hz]
  induction l generalizing g f with
  | nil => rfl
  | cons c l ih =>
    rw [diffFactors,diffFactors,diffFactors]
    refine (agree l _ (D c g-D c f) ?_ x hx).trans (ih (hg.step ho c) (hf.step ho c))
    intro y hy
    dsimp only
    rw [deriv_sub (hg.diff hy) (hf.diff hy)]
    simp only [D,Pi.sub_apply]
    ring

lemma mix_deriv (w a : Fin k → ℝ) (x : ℝ) :
    HasDerivAt (mixture w a) (mixture (fun i => w i * a i) a x) x := by
  unfold mixture
  refine HasDerivAt.fun_sum (A := fun i y => w i * expPot (a i) y) ?_
  intro i _
  have hh := ((hasDerivAt_id' x).const_mul (a i)).exp.const_mul (w i)
  simpa only [expPot,mul_one,mul_assoc,mul_comm (a i) (Real.exp _)] using hh

lemma mix_smooth (w a : Fin k → ℝ) (A : Set ℝ) : Smooth (mixture w a) A := by
  intro j x _
  induction j generalizing w with
  | zero => simpa only [iteratedDeriv_zero] using (mix_deriv w a x).differentiableAt
  | succ j ih =>
    rw [iteratedDeriv_succ',show deriv (mixture w a) =
        mixture (fun i => w i*a i) a from funext fun y => (mix_deriv w a y).deriv]
    exact ih _

lemma mix_const (c : ℝ) (w a : Fin k → ℝ) :
    (fun x => c + mixture w a x) = mixture (Fin.cons c w) (Fin.cons 0 a) := by
  funext x
  simp [mixture,Fin.sum_univ_succ,expPot]

def P (l : List ℝ) (y : ℝ) := (l.map fun z => y-z).prod

lemma mix_factors (l : List ℝ) (w a : Fin k → ℝ) (x : ℝ) :
    diffFactors l (mixture w a) x = ∑ i, w i * P l (a i) * expPot (a i) x := by
  induction l generalizing w with
  | nil => simp [P,diffFactors,mixture]
  | cons z l ih =>
    have eq : (fun y => deriv (mixture w a) y - z * mixture w a y) =
        mixture (fun i => w i * (a i-z)) a := by
      funext y
      rw [(mix_deriv w a y).deriv]
      simp only [mixture,Finset.mul_sum,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [diffFactors,eq,ih]
    simp [P,mul_assoc]

def repeated (a : Fin k → ℝ) := List.ofFn a ++ List.ofFn a

lemma repeated_length (a : Fin k → ℝ) : (repeated a).length = 2*k := by
  simp [repeated,two_mul]

lemma repeated_zero (a : Fin k → ℝ) (y : ℝ) :
    P (repeated a) y = 0 ↔ y ∈ range a := by
  simp [P,repeated,List.prod_eq_zero_iff,List.mem_ofFn,sub_eq_zero,eq_comm]

lemma repeated_nn (a : Fin k → ℝ) (y : ℝ) : 0 ≤ P (repeated a) y := by
  simp only [P,repeated,List.map_append,List.prod_append]
  exact mul_self_nonneg _

variable {μ : Measure ℝ} {τ : ℝ}

lemma ae_positive (hz : μ (Iic 0) = 0) : ∀ᵐ y ∂μ, 0 < y := by
  rw [ae_iff,show {x : ℝ | ¬ 0 < x} = Iic 0 by ext; simp]
  exact hz

def mon (a : List ℝ) (k : ℕ) (x s : ℝ) :=
  s^k * (a.map (fun z => s-z)).prod * expPot s x

lemma mon_cons (a : List ℝ) (z : ℝ) (k : ℕ) (x : ℝ) :
    mon (z::a) k x = fun s => mon a (k+1) x s - z * mon a k x s := by
  funext s
  simp only [mon,List.map_cons,List.prod_cons,pow_succ]
  ring

lemma integrable (hM202 : M202) (hμ : PosMeasure μ) (a : List ℝ)
    (k : ℕ) (x : ℝ) (hx : x < 1) : Integrable (mon a k x) μ := by
  induction a generalizing k with
  | nil =>
    have h := hM202 μ hμ k x hx
    by_contra hn
    have he := integral_undef hn
    simp only [mon,List.map_nil,List.prod_nil,mul_one] at he
    exact h.2.2.ne' (h.2.1.trans he)
  | cons z a ih =>
    rw [mon_cons]
    exact (ih (k+1)).sub ((ih k).const_mul z)

lemma positive_error (hM206 : M206) (hM202 : M202) (hμ : PosMeasure μ)
    (hn : AtLeastNodes μ (s+1)) (b : Fin k → ℝ) (hb : Function.Injective b)
    (hk : k ≤ s) (hx : x < 1) :
    0 < diffFactors (0 :: repeated b) (Laplace μ) x := by
  rw [hM206.2 μ hμ _ _ hx]
  let F (y : ℝ) := y * P (repeated b) y * expPot y x
  simp only [List.map_cons,List.prod_cons,sub_zero]
  have hi : Integrable F μ := by
    have e : F = mon (repeated b) 1 x := by funext; simp [F,P,mon]
    rw [e]
    exact integrable hM202 hμ (repeated b) 1 x hx
  have hnn : 0 ≤ᵐ[μ] F := by
    filter_upwards [ae_positive hμ.2.1] with y hy
    exact mul_nonneg (mul_nonneg hy.le (repeated_nn _ y)) (Real.exp_pos _).le
  apply (integral_pos_iff_support_of_nonneg_ae hnn hi).mpr
  obtain ⟨a,ha,hS⟩ := hn
  have hnot : ¬ range a ⊆ range b := by
    intro h
    have e := Set.ncard_le_ncard h (Set.finite_range _)
    rw [ncard_range_of_injective ha,ncard_range_of_injective hb,Nat.card_fin,Nat.card_fin] at e
    omega
  obtain ⟨z,⟨i,rfl⟩,hz⟩ := Set.not_subset.mp hnot
  have hF : F (a i) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hS i).1.ne' (mt (repeated_zero b _).mp hz)) (Real.exp_pos _).ne'
  have hP (l : List ℝ) : Continuous (P l) := by
    induction l with
    | nil => rw [show P [] = fun _ => 1 by funext; simp [P]]; exact continuous_const
    | cons z l ih =>
      have e : P (z::l) = fun y => (y-z) * P l y := by funext; simp [P]
      rw [e]
      exact (continuous_id.sub continuous_const).mul ih
  have hc : Continuous F :=
    (continuous_id.mul (hP _)).mul (continuous_id.mul continuous_const).rexp
  have hmem : Function.support F ∈ 𝓝 (a i) :=
    hc.continuousAt.eventually (eventually_ne_nhds hF)
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hmem
  exact lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr ((hS i).2 _ hr)) (measure_mono hsub)

lemma dominated (hμ : PosMeasure μ) (hi : Integrable (fun y => expPot y τ) μ) :
    ContinuousWithinAt (Laplace μ) (Iic τ) τ ∧ Tendsto (Laplace μ) atBot (𝓝 0) := by
  have dom (L : Filter ℝ) [L.IsCountablyGenerated] (hL : ∀ᶠ x in L, x ≤ τ)
      (f : ℝ → ℝ) (hf : ∀ y : ℝ, 0 < y → Tendsto (expPot y) L (𝓝 (f y))) :
      Tendsto (Laplace μ) L (𝓝 (∫ y, f y ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (F := fun x y => expPot y x) _ _ _ hi
    · exact (ae_positive hμ.2.1).mono fun y hy => hf y hy
    · refine Eventually.of_forall fun x => Continuous.aestronglyMeasurable ?_
      unfold expPot
      fun_prop
    · filter_upwards [hL] with x hx
      filter_upwards [ae_positive hμ.2.1] with y hy
      unfold expPot
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hy.le)
  constructor
  · refine dom _ self_mem_nhdsWithin (fun y => expPot y τ) (fun y _ => ?_)
    have h : Continuous (expPot y) := by unfold expPot; fun_prop
    exact h.continuousWithinAt
  · simpa using dom atBot (eventually_le_atBot τ) (fun _ => 0)
      (fun _ hy => Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hy))

abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Value and derivative coordinates are kept in separate blocks. -/
def curve (u : Fin s → ℝ) (v : Fin k → ℝ) (x : ℝ) : V (s+k) :=
  WithLp.toLp 2 (Fin.append (fun i => expPot (u i) x) (fun i => x * expPot (v i) x))

lemma left (u : Fin s → ℝ) (v : Fin k → ℝ) (x : ℝ) (i : Fin s) :
    curve u v x (Fin.castAdd k i) = expPot (u i) x := Fin.append_left
      (fun i => expPot (u i) x) (fun i => x * expPot (v i) x) i

lemma right (u : Fin s → ℝ) (v : Fin k → ℝ) (x : ℝ) (i : Fin k) :
    curve u v x (Fin.natAdd s i) = x * expPot (v i) x := Fin.append_right
      (fun i => expPot (u i) x) (fun i => x * expPot (v i) x) i

lemma curve_diff (u : Fin s → ℝ) (v : Fin k → ℝ) : Differentiable ℝ (curve u v) := by
  rw [differentiable_piLp]
  intro i
  cases i using Fin.addCases with
  | left i => simp only [left,expPot]; fun_prop
  | right i => simp only [right,expPot]; fun_prop

lemma curve_inner (u : Fin s → ℝ) (v : Fin k → ℝ) (x : ℝ) (w : V (s+k)) :
    ⟪w,curve u v x⟫ =
      (∑ i, w (Fin.castAdd k i) * expPot (u i) x) +
      ∑ i, w (Fin.natAdd s i) * (x * expPot (v i) x) := by
  rw [PiLp.inner_apply,Fin.sum_univ_add]
  simp only [Real.inner_apply,left,right]

lemma concur (hM206 : M206) (a b c : Fin k → ℝ) (ha : Function.Injective a)
    (hn : ∃ i, b i ≠ 0 ∨ c i ≠ 0) :
    ZeroBound (fun x => ∑ i, expPot (a i) x * (b i + c i*x)) univ (2*k-1) := by
  let p : ∀ _i : Fin k, Fin 2 → ℝ := fun i => ![b i,c i]
  have e : ∃ i j, p i j ≠ 0 := by
    obtain ⟨i,h|h⟩ := hn
    · exact ⟨i,0,h⟩
    · exact ⟨i,1,h⟩
  simpa [p,Fin.sum_univ_two,mul_comm k 2] using hM206.1 k a (fun _ => 2) p ha e

def projection {d : ℕ} (i : Fin d) : V d →L[ℝ] ℝ := EuclideanSpace.proj i

lemma proj_curve_left (u : Fin s → ℝ) (v : Fin k → ℝ) (x : ℝ) (i : Fin s) :
    projection (Fin.castAdd k i) (curve u v x) = expPot (u i) x := left u v x i

lemma proj_curve_right (u : Fin s → ℝ) (v : Fin k → ℝ) (x : ℝ) (i : Fin k) :
    projection (Fin.natAdd s i) (curve u v x) = x * expPot (v i) x := right u v x i

lemma combine {d : ℕ} (a p : Fin k → ℝ) (hp : ∀ i, 0 < p i) (v : ℝ → V d) :
    ∃ (m : ℕ) (b q : Fin m → ℝ), m ≤ k ∧ Function.Injective b ∧
      range b = range a ∧ (∀ i, 0 < q i) ∧ (∑ i, q i) = (∑ i, p i) ∧
      (∑ i, q i • v (b i)) = ∑ i, p i • v (a i) := by
  classical
  let T := Finset.univ.image a
  let e : Fin T.card ≃ ↥T := Fintype.equivOfCardEq (by simp)
  let W := fun x => ∑ i with a i = x, p i
  have hm i (_ : i ∈ Finset.univ) : a i ∈ T := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have rep {G : Type} [AddCommMonoid G] (f : ℝ → G) :
      ∑ i, f (e i) = ∑ x ∈ T, f x := by
    rw [Equiv.sum_comp e (fun i : ↥T => f i),Finset.sum_coe_sort]
  refine ⟨T.card,fun i => e i,fun i => W (e i),?_,
    fun i j h => e.injective (Subtype.ext h),?_,?_,?_,?_⟩
  · simpa using (Finset.card_image_le (s := Finset.univ) (f := a))
  · ext x
    constructor
    · rintro ⟨i,rfl⟩
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (e i).property
      exact ⟨j,hj⟩
    · rintro ⟨i,rfl⟩
      let y : ↥T := ⟨a i,hm i (Finset.mem_univ i)⟩
      exact ⟨e.symm y,congrArg Subtype.val (e.apply_symm_apply y)⟩
  · intro i
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp (e i).property
    exact Finset.sum_pos (fun _ _ => hp _) ⟨j,Finset.mem_filter.mpr ⟨hj,he⟩⟩
  · rw [rep W]
    exact Finset.sum_fiberwise_of_maps_to hm p
  · rw [rep (fun x => W x • v x),← Finset.sum_fiberwise_of_maps_to hm
      (fun i => p i • v (a i))]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold W
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]

lemma enumeration (X : Points n) :
    ∃ t : Fin (InnerValues X).ncard → ℝ, Function.Injective t ∧ range t = InnerValues X := by
  have hf : (InnerValues X).Finite := by
    refine (Set.finite_range fun a : Fin n × Fin n => ⟪X a.1,X a.2⟫).subset ?_
    rintro x ⟨i,j,_,rfl⟩
    exact ⟨(i,j),rfl⟩
  let e : Fin (InnerValues X).ncard ≃ ↥hf.toFinset :=
    Fintype.equivOfCardEq (by simp [ncard_eq_toFinset_card _ hf])
  refine ⟨fun i => (e i).val,fun i j h => e.injective (Subtype.ext h),?_⟩
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact hf.mem_toFinset.mp (e i).property
  · intro hx
    let y : ↥hf.toFinset := ⟨x,hf.mem_toFinset.mpr hx⟩
    exact ⟨e.symm y,congrArg Subtype.val (e.apply_symm_apply y)⟩

lemma add_constant (hM206 : M206) (a b c : Fin k → ℝ) (ha : Function.Injective a)
    (hn : ∀ i, a i < 0) {d : ℝ} (hd : d ≠ 0) :
    ZeroBound (fun x => (∑ i, expPot (a i) x * (b i + c i*x)) + d) univ (2*k) := by
  let u : Fin (k+1) → ℝ := Fin.cons 0 a
  let r : Fin (k+1) → ℕ := Fin.cons 1 (fun _ => 2)
  let p : ∀ i, Fin (r i) → ℝ := fun i j =>
    if j.val = 0 then (Fin.cons d b : Fin (k+1) → ℝ) i
      else (Fin.cons 0 c : Fin (k+1) → ℝ) i
  have hu : Function.Injective u := by
    apply Fin.cons_injective_iff.mpr
    exact ⟨by rintro ⟨i,hi⟩; exact (hn i).ne hi,ha⟩
  have hp : ∃ i j, p i j ≠ 0 := ⟨0,⟨0,by simp [r]⟩,by simpa [p]⟩
  have ee (x : ℝ) : (∑ i, expPot (u i) x * ∑ j, p i j * x^j.val) =
      (∑ i, expPot (a i) x * (b i + c i*x)) + d := by
    rw [Fin.sum_univ_succ,add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      change expPot (u i.succ) x * (∑ j : Fin 2, p i.succ j * x^j.val) = _
      rw [Fin.sum_univ_two]
      simp [u,p]
    · change expPot (u 0) x * (∑ j : Fin 1, p 0 j * x^j.val) = _
      rw [Fin.sum_univ_one]
      simp [u,p,expPot]
  have hs : (∑ i, r i) - 1 = 2*k := by
    rw [Fin.sum_univ_succ]
    simp [r]
    omega
  have ht := hM206.1 (k+1) u r p hu hp
  rw [funext ee,hs] at ht
  exact ht

lemma bound209 (hM206 : M206) (a : Fin k → ℝ) (ha : Function.Injective a)
    (hn : ∀ i, a i < 0) (u : V (k+k)) (hu : u ≠ 0) (d : ℝ) :
    ZeroBound (fun x => ⟪u,curve a a x⟫ + d) univ (if d = 0 then 2*k-1 else 2*k) := by
  let b := fun i => u (Fin.castAdd k i)
  let c := fun i => u (Fin.natAdd k i)
  have h : (fun x => ⟪u,curve a a x⟫ + d) =
      fun x => (∑ i, expPot (a i) x * (b i + c i*x)) + d := by
    funext x
    rw [curve_inner,← Finset.sum_add_distrib]
    exact congrArg (fun z => z+d) (Finset.sum_congr rfl fun i _ => by unfold b c; ring)
  rw [h]
  by_cases hz : d = 0
  · have he : ∃ i, b i ≠ 0 ∨ c i ≠ 0 := by
      by_contra! hf
      apply hu
      apply PiLp.ext
      intro i
      cases i using Fin.addCases with
      | left i => exact (hf i).1
      | right i => exact (hf i).2
    simpa only [hz,ite_true,add_zero] using concur hM206 a b c ha he
  · rw [ite_eq_right hz]
    exact add_constant hM206 a b c ha hn hz

def closedCurve {d : ℕ} (v : ℝ → V d) := insert 0 (range (fun x : ℝ => v ‖x‖))

lemma in_curve {d : ℕ} (v : ℝ → V d) {x : ℝ} (hx : 0 ≤ x) :
    v x ∈ closedCurve v :=
  Or.inr ⟨x,by simp [Real.norm_of_nonneg hx]⟩

lemma compact_curve (a : Fin k → ℝ) (hn : ∀ i, a i < 0) :
    IsCompact (closedCurve (curve a a)) := by
  have ht : Tendsto (curve a a) atTop (𝓝 0) := by
    let e : V (k+k) ≃L[ℝ] (Fin (k+k) → ℝ) := PiLp.continuousLinearEquiv 2 ℝ _
    have he : Tendsto (fun x => e (curve a a x)) atTop (𝓝 (e 0)) := by
      apply tendsto_pi_nhds.mpr
      intro i
      change Tendsto (fun x => curve a a x i) atTop (𝓝 0)
      cases i using Fin.addCases with
      | left i =>
        simp only [left,expPot]
        exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (hn i))
      | right i =>
        simp only [right,expPot]
        have hx : Tendsto (fun x => -a i * x) atTop atTop :=
          tendsto_id.const_mul_atTop (neg_pos.mpr (hn i))
        have hh := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hx).const_mul
          (-a i)⁻¹
        have eq (x : ℝ) : -(-a i*x) = a i*x := by ring
        simpa only [Function.comp_def,pow_one,eq,mul_zero,← mul_assoc,
          inv_mul_cancel₀ (neg_ne_zero.mpr (hn i).ne),one_mul] using hh
    simpa only [Function.comp_def,ContinuousLinearEquiv.symm_apply_apply] using
      (e.symm.continuous.tendsto _).comp he
  exact (ht.comp tendsto_norm_cocompact_atTop).isCompact_insert_range_of_cocompact
    ((curve_diff _ _).continuous.comp continuous_norm)

lemma on_face (hM208 : M208) {v : ℝ → V (s+s)} (hs : 0 < s)
    (hc : IsCompact (closedCurve v)) {m : V (s+s)}
    (hm : m ∈ interior (convexHull ℝ (closedCurve v))) (hne : m ≠ v 0)
    (hb : ∀ u : V (s+s), u ≠ 0 → ∀ d : ℝ,
      ZeroBound (fun x => ⟪u,v x⟫ + d) univ (if d = 0 then 2*s-1 else 2*s)) :
    ∃ (k : ℕ) (b p : Fin k → ℝ) (c : ℝ), k ≤ s ∧ Function.Injective b ∧ 0 < c ∧
      (∀ i, 0 < p i ∧ 0 < b i) ∧ m = c • v 0 + ∑ i, p i • v (b i) ∧
      (k = s → c + ∑ i, p i = 1) := by
  classical
  obtain ⟨l,y,w,c,d,u,_,hc',h0,hh,hy,hw,he⟩ :=
    hM208 _ _ (v 0) m hc (in_curve v le_rfl) hm hne.symm
  have hu : u ≠ 0 := by
    intro hz
    have hl : 0 < l := by
      by_contra! hn
      have hl : l = 0 := by omega
      subst l
      simp at hw
      exact hne (by simpa [hw] using he)
    have hf := (hy ⟨0,hl⟩).2.2
    simp only [hz,inner_zero_left,zero_add] at hf h0
    exact h0.ne' hf
  let I := Finset.univ.filter (fun i => y i ≠ 0)
  let e : Fin I.card ≃ ↥I := Fintype.equivOfCardEq (by simp)
  have preimage (i : Fin I.card) : ∃ z : ℝ, 0 < z ∧ v z = y (e i) := by
    have hz := (Finset.mem_filter.mp (e i).property).2
    obtain ⟨x,hx⟩ := (mem_insert_iff.mp (hy (e i)).1).resolve_left hz
    refine ⟨‖x‖,lt_of_le_of_ne (norm_nonneg _) ?_,hx⟩
    intro h
    have h' := (hy (e i)).2.2
    change v ‖x‖ = _ at hx
    rw [← hx,← h] at h'
    exact h0.ne' h'
  choose a ha hva using preimage
  let W := fun i => w (e i)
  obtain ⟨k,b,p,_,hbi,hbr,hp,hps,hpv⟩ :=
    combine a W (fun i => (hy (e i)).2.1) v
  have hgood (i : Fin k) : 0 < b i ∧ ⟪u,v (b i)⟫ + d = 0 := by
    have hmem : b i ∈ range a := hbr ▸ mem_range_self i
    obtain ⟨j,hj⟩ := hmem
    rw [← hj,hva]
    exact ⟨ha j,(hy (e j)).2.2⟩
  let F := fun x => ⟪u,v x⟫ + d
  have hd : Doubles F b univ := by
    intro i
    have hl : IsLocalMin F (b i) := by
      filter_upwards [lt_mem_nhds (hgood i).1] with x hx
      exact (hgood i).2.le.trans (hh (v x) (in_curve _ (le_of_lt hx)))
    exact ⟨mem_univ _,(hgood i).2,hl.deriv_eq_zero⟩
  have hct := hd.count hbi (hb u hu d)
  refine ⟨k,b,p,c,by split_ifs at hct <;> omega,hbi,hc',
    fun i => ⟨hp i,(hgood i).1⟩,?_,?_⟩
  · rw [hpv,he]
    congr 1
    simp only [W,hva]
    rw [Equiv.sum_comp e (fun i : ↥I => w i • y i),Finset.sum_coe_sort I (fun i => w i • y i)]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i hi hn
    have hz : y i = 0 := by simpa [I] using hn
    rw [hz,smul_zero]
  · intro hks
    have hn : d ≠ 0 := by intro hz; rw [ite_eq_left hz] at hct; omega
    have hi : I = Finset.univ := by
      apply Finset.filter_true_of_mem
      intro i _ hz
      have hf := (hy i).2.2
      rw [hz,inner_zero_right,zero_add] at hf
      exact hn hf
    rw [hps]
    unfold W
    rw [Equiv.sum_comp e (fun i : ↥I => w i),Finset.sum_coe_sort,hi]
    exact hw

lemma mass_pos (hμ : PosMeasure μ) (hi : Integrable (fun x => expPot x τ) μ) :
    0 < Laplace μ τ := by
  have hp : 0 ≤ (fun x => expPot x τ) := fun _ => (Real.exp_pos _).le
  refine lt_of_le_of_ne (integral_nonneg hp) ?_
  intro he
  have h0 := (integral_eq_zero_iff_of_nonneg hp hi).mp he.symm
  have _ : (ae μ).NeBot := ae_neBot.mpr hμ.1
  obtain ⟨x,hx⟩ := h0.exists
  exact (Real.exp_pos _).ne' hx

lemma tilt (hμ : PosMeasure μ) (hi : Integrable (fun x => expPot x τ) μ)
    (hn : AtLeastNodes μ (s+1)) :
    ∃ β : Measure ℝ, β univ = 1 ∧ β (Iic 0) = 0 ∧ AtLeastNodes β (s+1) ∧
      ∀ (x : ℝ) (H : ℝ → ℝ),
        (∫ y, H y * expPot (x-τ) y ∂β) =
          (∫ y, H y * expPot y x ∂μ) / Laplace μ τ := by
  let C := Laplace μ τ
  have hc : 0 < C := mass_pos hμ hi
  let f (x : ℝ) := ENNReal.ofReal (expPot x τ / C)
  have hf : Measurable f := by
    apply Measurable.ennreal_ofReal
    unfold expPot
    fun_prop
  have hnn (x : ℝ) : 0 < expPot x τ / C := div_pos (Real.exp_pos _) hc
  have he : μ ≪ μ.withDensity f := withDensity_absolutelyContinuous' hf.aemeasurable
    (Eventually.of_forall fun x => (ENNReal.ofReal_pos.mpr (hnn x)).ne')
  refine ⟨μ.withDensity f,?_,(withDensity_absolutelyContinuous _ _) hμ.2.1,?_,?_⟩
  · rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    unfold f
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.div_const C)
      (Eventually.of_forall fun y => (hnn y).le),integral_div]
    change ENNReal.ofReal (C / C) = 1
    rw [div_self hc.ne',ENNReal.ofReal_one]
  · obtain ⟨a,ha,hs⟩ := hn
    exact ⟨a,ha,fun i => ⟨(hs i).1,fun r hr hzero => (hs i).2 r hr (he hzero)⟩⟩
  · intro x H
    rw [integral_withDensity_eq_integral_toReal_smul hf
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),← integral_div]
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    have h : expPot y τ * expPot (x-τ) y = expPot y x := by
      unfold expPot
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [f,ENNReal.toReal_ofReal (hnn y).le,smul_eq_mul]
    rw [← h]
    ring

lemma mean_interior (hM207 : M207) (hM206 : M206) (a : Fin s → ℝ)
    (ha : Function.Injective a) (hn : ∀ i, a i < 0)
    (h1 : μ univ = 1) (hz : μ (Iic 0) = 0) (hs : AtLeastNodes μ (s+1)) :
    Integrable (curve a a) μ ∧
    (∫ y, curve a a y ∂μ) ∈ interior (convexHull ℝ (closedCurve (curve a a))) := by
  have h : IsProbabilityMeasure μ := ⟨h1⟩
  obtain ⟨C,hC⟩ := (compact_curve a hn).isBounded.exists_norm_le
  have hd := curve_diff a a
  have hi : Integrable (curve a a) μ := by
    refine Integrable.of_bound hd.continuous.aestronglyMeasurable C ?_
    filter_upwards [ae_positive hz] with y hy
    exact hC _ (in_curve _ hy.le)
  refine ⟨hi,?_⟩
  obtain ⟨S,hS,hp⟩ := hM207 _ (curve a a) μ (Ioi 0) hd.continuous.continuousOn
    (fun y _ => hd y) h1 hz hi (by rwa [show (s+s)/2 = s by omega]) subset_closure
    (Set.Subset.refl _) (by
      intro u hu d l x r hx hr
      have he := bound209 hM206 a ha hn u hu d l x r hx fun i =>
        ⟨mem_univ _,(hr i).2⟩
      split_ifs at he <;> omega)
  refine interior_mono (convexHull_mono ?_) hp
  rintro _ ⟨x,hx,rfl⟩
  exact in_curve _ (le_of_lt (hS hx))

lemma transfer (x r C : ℝ) (w a p : Fin k → ℝ)
    (hp : ∀ i, C * p i = w i * expPot (a i) r) (H : ℝ → ℝ) :
    C * (∑ i, p i * (H (a i)*expPot (x-r) (a i))) =
      mixture (fun i => w i * H (a i)) a x := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc,hp]
  have he : expPot (a i) r * expPot (x-r) (a i) = expPot (a i) x := by
    unfold expPot
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← he]
  ring

lemma interpolate (hM206 : M206) (hM207 : M207) (hM208 : M208) (hM202 : M202)
    (hμ : PosMeasure μ) (hi : Integrable (fun y => expPot y τ) μ) (hτ : τ ≤ 1)
    (hs : 0 < s) (hn : AtLeastNodes μ (s+1)) (ht : Function.Injective t)
    (hlt : ∀ i, t i < τ) :
    ∃ (k : ℕ) (w b : Fin k → ℝ) (c : ℝ), k ≤ s ∧ Function.Injective b ∧ 0 < c ∧
      (∀ i, 0 < w i ∧ 0 < b i) ∧
      (∀ i, c + mixture w b (t i) = Laplace μ (t i) ∧
        deriv (fun x => c + mixture w b x) (t i) = deriv (Laplace μ) (t i)) ∧
      (k = s → c + mixture w b τ = Laplace μ τ) := by
  let a := fun i => t i - τ
  let C := Laplace μ τ
  let v := curve a a
  have hc : 0 < C := mass_pos hμ hi
  have ha : Function.Injective a := fun i j h => ht (sub_left_inj.mp h)
  have hneg : ∀ i, a i < 0 := fun i => sub_neg.mpr (hlt i)
  obtain ⟨β,h1,hz,hs',he⟩ := tilt hμ hi hn
  obtain ⟨hv,hin⟩ := mean_interior hM207 hM206 a ha hneg h1 hz hs'
  let m := ∫ y, v y ∂β
  have hl (i : Fin s) :
      projection (Fin.castAdd s i) m = Laplace μ (t i) / C := by
    unfold m v
    rw [← ContinuousLinearMap.integral_comp_comm _ hv]
    simpa only [proj_curve_left,a,Laplace,C,one_mul] using he (t i) (fun _ => 1)
  have hd (i : Fin s) :
      projection (Fin.natAdd s i) m = deriv (Laplace μ) (t i) / C := by
    unfold m v
    rw [← ContinuousLinearMap.integral_comp_comm _ hv,← iteratedDeriv_one,
      (hM202 μ hμ 1 (t i) ((hlt i).trans_le hτ)).2.1]
    simpa only [proj_curve_right,a,C,pow_one] using he (t i) (fun y => y)
  have hne : m ≠ v 0 := by
    intro eq
    let i : Fin s := ⟨0,hs⟩
    have hp := div_pos (hM202 μ hμ 1 (t i) ((hlt i).trans_le hτ)).2.2 hc
    rw [iteratedDeriv_one,← hd i,eq] at hp
    unfold v at hp
    rw [proj_curve_right,zero_mul] at hp
    exact lt_irrefl _ hp
  obtain ⟨k,b,p,c,hks,hb,hc',hp,hm,hfull⟩ := on_face hM208 hs (compact_curve a hneg)
    hin hne (bound209 hM206 a ha hneg)
  let w := fun i => C*p i/expPot (b i) τ
  have hw (i : Fin k) : C*p i = w i * expPot (b i) τ :=
    (div_mul_cancel₀ _ (Real.exp_pos _).ne').symm
  refine ⟨k,w,b,C*c,hks,hb,mul_pos hc hc',fun i =>
    ⟨div_pos (mul_pos hc (hp i).1) (Real.exp_pos _),(hp i).2⟩,?_,?_⟩
  · intro i
    have hy := hl i
    have hz' := hd i
    change m = c • v 0 + ∑ j, p j • v (b j) at hm
    rw [hm] at hy hz'
    simp only [v,map_add,map_smul,map_sum,smul_eq_mul,proj_curve_left,proj_curve_right,
      mul_zero,zero_add,show expPot (a i) 0 = 1 by simp [expPot],mul_one,a] at hy hz'
    constructor
    · have h := transfer (t i) _ _ _ _ _ hw (fun _ => 1)
      simp only [one_mul,mul_one] at h
      rw [← h,← mul_add,hy,mul_div_cancel₀ _ hc.ne']
    · rw [((mix_deriv w b (t i)).const_add (C*c)).deriv,
        ← transfer (t i) _ _ _ _ _ hw (fun y => y),hz',mul_div_cancel₀ _ hc.ne']
  · intro h
    unfold mixture
    simp only [← hw,← Finset.mul_sum,← mul_add,hfull h,mul_one,C]

lemma upper (hM205 : M205) (hM206 : M206) (hM202 : M202)
    (hμ : PosMeasure μ) (hi : Integrable (fun y => expPot y τ) μ) (hτ : τ ≤ 1)
    (hn : AtLeastNodes μ (s+1)) (ht : Function.Injective t) (hlt : ∀ i, t i < τ)
    {w b : Fin k → ℝ} {c : ℝ} (hk : k ≤ s) (hb : Function.Injective b) (hc : 0 < c)
    (hw : ∀ i, 0 < w i)
    (he : ∀ i, c + mixture w b (t i) = Laplace μ (t i) ∧
      deriv (fun x => c + mixture w b x) (t i) = deriv (Laplace μ) (t i))
    (hfull : k = s → c + mixture w b τ = Laplace μ τ) :
    k = s ∧
    (∀ i, iteratedDeriv 2 (Laplace μ) (t i) <
      iteratedDeriv 2 (fun x => c + mixture w b x) (t i)) ∧
    (∀ x < τ, x ∉ range t → Laplace μ x < c + mixture w b x) := by
  let U := fun x => c + mixture w b x
  let L := 0 :: repeated b
  have hf : Smooth (Laplace μ) (Iio τ) := fun j y hy =>
    (hM202 μ hμ j y ((mem_Iio.mp hy).trans_le hτ)).1
  have hu : Smooth U univ := by
    unfold U
    rw [mix_const]
    exact mix_smooth _ _ _
  have hU : Smooth U (Iio τ) := fun j y _ => hu j y (mem_univ _)
  have hp (y : ℝ) (hy : y < τ) : 0 < diffFactors L (Laplace μ - U) y := by
    rw [factors_sub isOpen_Iio hf hU L (mem_Iio.mpr hy)]
    have hz : diffFactors L U y = 0 := by
      unfold U
      rw [mix_const,mix_factors,Fin.sum_univ_succ]
      have h0 (z : ℝ) : P L z = z * P (repeated b) z := by simp [P,L]
      have h (j : Fin k) := (repeated_zero b _).mpr (mem_range_self j)
      simp [h0,h]
    rw [hz,sub_zero]
    exact positive_error hM206 hM202 hμ hn b hb hk (hy.trans_le hτ)
  obtain ⟨hcont,hlim⟩ := dominated hμ hi
  have hz := (hM205 L (Laplace μ - U)).2 τ (hf.sub hU isOpen_Iio)
    (hcont.sub (hu.diff (mem_univ τ)).continuousAt.continuousWithinAt) hp
  have hd : Doubles (Laplace μ - U) t (Iio τ) := by
    intro i
    have h : t i ∈ Iio τ := hlt i
    refine ⟨h,sub_eq_zero.mpr (he i).1.symm,?_⟩
    rw [deriv_sub (hf.diff h) (hU.diff h)]
    exact sub_eq_zero.mpr (he i).2.symm
  have ht' := hd.count ht hz
  have hlen : L.length = 2*k+1 := by simp [L,repeated_length]
  have hks : k = s := by rw [hlen] at ht'; split_ifs at ht' <;> omega
  have hend : (Laplace μ - U) τ = 0 := sub_eq_zero.mpr (hfull hks).symm
  rw [ite_eq_left hend,hlen,Nat.add_sub_cancel,hks] at hz
  have hd' : Doubles (U - Laplace μ) t (Iio τ) := by
    intro i
    have h : t i ∈ Iio τ := hlt i
    refine ⟨h,sub_eq_zero.mpr (he i).1,?_⟩
    rw [deriv_sub (hU.diff h) (hf.diff h)]
    exact sub_eq_zero.mpr (he i).2
  have hz' : ZeroBound (U - Laplace μ) (Iio τ) (2*s) := by
    intro l x r hx hr
    refine hz l x r hx fun i => ⟨(hr i).1,(hr i).2.1,fun j hj => ?_⟩
    rw [← neg_sub,iteratedDeriv_neg,(hr i).2.2 j hj,neg_zero]
  have hpos : ∃ y ∈ Iio τ, 0 < (U - Laplace μ) y := by
    obtain ⟨y,hy,hy'⟩ := ((hlim.eventually (gt_mem_nhds hc)).and
      (eventually_lt_atBot τ)).exists
    refine ⟨y,hy',sub_pos.mpr (hy.trans_le (le_add_of_nonneg_right ?_))⟩
    exact Finset.sum_nonneg fun i _ => (mul_pos (hw i) (Real.exp_pos _)).le
  obtain ⟨h1,h2⟩ := propagate isOpen_Iio isPreconnected_Iio (hU.sub hf isOpen_Iio)
    hd' ht hz' hpos
  refine ⟨hks,fun i => ?_,fun y hy h => sub_pos.mp (h1 y hy h)⟩
  have h := h2 i
  rw [jet_sub isOpen_Iio hU hf _ (hd i).1] at h
  exact sub_pos.mp h

end M209Aux

open M209Aux in
theorem verifiedM209 (hM206 : M206) (hM207 : M207) (hM208 : M208) (hM202 : M202) (hM205 : M205) : M209 := by
  intro n X μ τ hn _ hμ hm hτ hi hs
  obtain ⟨t,ht,hr⟩ := enumeration X
  generalize (InnerValues X).ncard = s at *
  have hpos : 0 < s := by
    let i : Fin n := ⟨0,by omega⟩
    let j : Fin n := ⟨1,hn⟩
    have hy : ⟪X i,X j⟫ ∈ range t := by
      rw [hr]
      exact ⟨i,j,show 0 < 1 by decide,rfl⟩
    obtain ⟨r,_⟩ := hy
    exact Nat.zero_lt_of_lt r.isLt
  have hlt (i : Fin s) : t i < τ := by
    have hy : t i ∈ InnerValues X := hr ▸ mem_range_self i
    obtain ⟨j,l,hjl,he⟩ := hy
    rw [he]
    exact hm j l hjl
  obtain ⟨k,w,b,c,hk,hb,hc,hw,he,hfull⟩ :=
    interpolate hM206 hM207 hM208 hM202 hμ hi hτ hpos hs ht hlt
  obtain ⟨hks,h2,hg⟩ := upper hM205 hM206 hM202 hμ hi hτ hs ht hlt hk hb hc
    (fun i => (hw i).1) he hfull
  subst k
  refine ⟨w,b,c,⟨hpos,hb,hw⟩,hc,?_,hfull rfl,?_⟩
  · intro x hx
    rw [← hr] at hx
    obtain ⟨i,rfl⟩ := hx
    exact ⟨(he i).1,(he i).2,h2 i⟩
  · rw [hr] at hg
    exact hg

end Sphere.Proofs
