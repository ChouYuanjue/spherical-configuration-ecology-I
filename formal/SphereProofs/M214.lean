import SphereTasks.Part2
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

noncomputable section
open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace ENNReal

namespace Sphere.Proofs
open Sphere.Tasks

namespace M214Aux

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

lemma upgrade (hM205 : M205) {X : Points n} (ht : Function.Injective t)
    (hr : range t = InnerValues X) {w a : Fin s → ℝ} (ha : PositiveList w a)
    {p b : Fin k → ℝ} (hp : ∀ i, 0 < p i) {c : ℝ} (hc : 0 < c)
    (hv : ∀ i, c + mixture p b (t i) = mixture w a (t i))
    (hd : ∀ i, deriv (mixture p b) (t i) = deriv (mixture w a) (t i)) :
    Contact X (mixture w a) (fun x => c + mixture p b x) ∧
      ∀ x ∉ InnerValues X, mixture w a x < c + mixture p b x := by
  let F := mixture w a
  let G := fun x => c + mixture p b x
  have hf : Smooth F univ := mix_smooth _ _ _
  have hg : Smooth G univ := by unfold G; rw [mix_const]; exact mix_smooth _ _ _
  have hgd (x : ℝ) : deriv G x = deriv (mixture p b) x := by unfold G; simp
  have hh : Doubles (G-F) t univ := by
    intro i
    refine ⟨mem_univ _,sub_eq_zero.mpr (hv i),?_⟩
    rw [deriv_sub (hg.diff (mem_univ _)) (hf.diff (mem_univ _)),hgd,hd]
    exact sub_self _
  have hs := hg.sub hf isOpen_univ
  have h0 : P (repeated a) 0 ≠ 0 := by
    rw [Ne,repeated_zero]
    rintro ⟨i,he⟩
    exact (ha.2.2 i).2.ne' he
  have hpc (x : ℝ) : 0 < diffFactors (repeated a) (G-F) x := by
    rw [factors_sub isOpen_univ hg hf _ (mem_univ _)]
    unfold G F
    rw [mix_const,mix_factors,mix_factors,Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    have hn : ∑ i, w i * P (repeated a) (a i) * expPot (a i) x = 0 := by
      exact Finset.sum_eq_zero fun i _ => by
        rw [(repeated_zero a _).mpr (mem_range_self i),mul_zero,zero_mul]
    rw [hn,sub_zero]
    exact add_pos_of_pos_of_nonneg
      (mul_pos (mul_pos hc (lt_of_le_of_ne (repeated_nn _ _) h0.symm)) (Real.exp_pos _))
      (Finset.sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (hp i).le (repeated_nn _ _)) (Real.exp_pos _).le)
  obtain ⟨hz,hright⟩ := (hM205 (repeated a) (G-F)).1 (fun j x => hs j x (mem_univ _)) hpc
  rw [repeated_length] at hz hright
  obtain ⟨R,hR⟩ := (finite_range t).bddAbove
  have hne : ¬ ZeroBound (G-F) (Iic R) (2*s-1) := by
    intro hb
    have hr' : Doubles (G-F) t (Iic R) :=
      fun i => ⟨hR (mem_range_self i),(hh i).2⟩
    have hc' := hr'.count ht hb
    have hpos := ha.1
    omega
  obtain ⟨x,hx⟩ := exists_gt R
  obtain ⟨hpos,hsec⟩ := propagate isOpen_univ isPreconnected_univ hs hh ht hz
    ⟨x,mem_univ _,hright R (Nat.mul_pos (by decide) ha.1) hne x hx⟩
  constructor
  · intro y hy
    rw [← hr] at hy
    obtain ⟨i,rfl⟩ := hy
    have hh' := hsec i
    rw [jet_sub isOpen_univ hg hf _ (mem_univ _)] at hh'
    exact ⟨hv i,(hgd _).trans (hd i),sub_pos.mp hh'⟩
  · intro y hy
    exact sub_pos.mp (hpos y (mem_univ _) (by rwa [hr]))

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

def nodes (t : Fin (s+1) → ℝ) (i : Fin (s+1)) := t i - t 0

def contactCurve (t : Fin (s+1) → ℝ) := curve (fun i : Fin s => nodes t i.succ) (nodes t)

/-- The first value coordinate would be constantly one, so the dimension
    of the contact curve is exactly one less than twice the node count. -/
lemma contact_bound (hM206 : M206) {t : Fin (s+1) → ℝ} (ht : Function.Injective t)
    (u : V (s+(s+1))) (hu : u ≠ 0) (d : ℝ) :
    ZeroBound (fun x => ⟪u,contactCurve t x⟫ + d) (Ioi 0) (s+(s+1)) := by
  let b : Fin (s+1) → ℝ := Fin.cons d (fun i : Fin s => u (Fin.castAdd (s+1) i))
  let c : Fin (s+1) → ℝ := fun i => u (Fin.natAdd s i)
  have ne : ∃ i, b i ≠ 0 ∨ c i ≠ 0 := by
    by_contra! hz
    apply hu
    apply PiLp.ext
    intro i
    cases i using Fin.addCases with
    | left i => simpa [b] using (hz i.succ).1
    | right i => exact (hz i).2
  have he : (fun x => ⟪u,contactCurve t x⟫ + d) =
      fun x => ∑ i, expPot (nodes t i) x * (b i + c i*x) := by
    funext x
    rw [contactCurve,curve_inner,Fin.sum_univ_succ (fun i => u (Fin.natAdd s i) *
        (x*expPot (nodes t i) x)),Fin.sum_univ_succ (fun i =>
        expPot (nodes t i) x * (b i + c i*x))]
    have h0 : expPot (nodes t 0) x = 1 := by simp [nodes,expPot]
    simp only [b,c,h0,Fin.cons_zero,Fin.cons_succ]
    have hsum : ∑ i : Fin s, expPot (nodes t i.succ) x *
          (u (Fin.castAdd (s+1) i) + u (Fin.natAdd s i.succ)*x) =
        (∑ i : Fin s, u (Fin.castAdd (s+1) i) * expPot (nodes t i.succ) x) +
          ∑ i : Fin s, u (Fin.natAdd s i.succ) * (x * expPot (nodes t i.succ) x) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]
    ring
  have hn : Function.Injective (nodes t) :=
    fun _ _ h => ht (sub_left_inj.mp h)
  rw [he]
  intro k x r hx hr
  have hb := concur hM206 _ _ _ hn ne k x r hx
    (fun i => ⟨mem_univ _,(hr i).2⟩)
  omega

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

lemma interior_atomic (hM207 : M207) {d : ℕ} (v : ℝ → V d)
    (hd : Differentiable ℝ v) (w a : Fin k → ℝ) (ha : PositiveList w a)
    (hw : (∑ i, w i) = 1) (hk : d/2+1 = k) {D : Set ℝ}
    (hD : D ⊆ Ioi 0) (hc : Ioi (0:ℝ) ⊆ closure D)
    (hb : ∀ u : V d, u ≠ 0 → ∀ b : ℝ,
      ZeroBound (fun x => ⟪u,v x⟫ + b) (Ioi 0) d) :
    ∃ S : Finset ℝ, (S : Set ℝ) ⊆ D ∧
      (∑ i, w i • v (a i)) ∈ interior (convexHull ℝ (v '' (S : Set ℝ))) := by
  let μ (i : Fin k) := ENNReal.ofReal (w i) • Measure.dirac (a i)
  have hμ : (∑ i, μ i) univ = 1 := by
    simp only [μ,sum_apply,smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem (Set.mem_univ _),
      mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (ha.2.2 i).1.le),hw,ENNReal.ofReal_one]
  have hz : (∑ i, μ i) (Iic 0) = 0 := by
    rw [sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h : a i ∉ Iic 0 := not_le.mpr (ha.2.2 i).2
    simp [μ,h]
  have hi (i : Fin k) : Integrable v (μ i) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hn : AtLeastNodes (∑ i, μ i) (d/2+1) := by
    rw [hk]
    refine ⟨a,ha.2.1,fun i => ⟨(ha.2.2 i).2,?_⟩⟩
    intro r hr
    rw [sum_apply]
    apply ne_of_gt
    apply lt_of_lt_of_le _ (Finset.single_le_sum (f := fun j => μ j (Metric.ball (a i) r))
      (fun _ _ => bot_le) (Finset.mem_univ i))
    simp only [μ,smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem (Metric.mem_ball_self hr),
      mul_one]
    exact ENNReal.ofReal_pos.mpr (ha.2.2 i).1
  have eq : (∫ x, v x ∂∑ i, μ i) = ∑ i, w i • v (a i) := by
    rw [integral_finsetSum_measure (fun i _ => hi i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [μ,integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (ha.2.2 i).1.le]
  rw [← eq]
  exact hM207 d v _ D hd.continuous.continuousOn (fun x _ => hd x) hμ hz
    (integrable_finsetSum_measure.mpr (fun i _ => hi i)) hn hc hD hb

lemma force (hM208 : M208) {d : ℕ} (v : ℝ → V d) (S L : Finset ℝ) (m : V d)
    (hm : m ∈ interior (convexHull ℝ (v '' (S : Set ℝ)))) (hne : m ≠ v 0) :
    ∃ (k : ℕ) (a p : Fin k → ℝ) (c : ℝ),
      k ≤ L.card+d ∧ Function.Injective a ∧ (L : Set ℝ) ⊆ range a ∧
      range a ⊆ (L : Set ℝ) ∪ (S : Set ℝ) ∧ 0 < c ∧ (∀ i, 0 < p i) ∧
      c + ∑ i, p i = 1 ∧ m = c • v 0 + ∑ i, p i • v (a i) := by
  classical
  let T := insert (v 0) (v '' (S : Set ℝ))
  have ht : IsCompact T := (((S.finite_toSet).image v).insert _).isCompact
  have hmi : m ∈ interior (convexHull ℝ T) :=
    interior_mono (convexHull_mono (subset_insert _ _)) hm
  let R (z : ℝ) := 1 - (L.card:ℝ)*z
  let vL := ∑ y ∈ L, v y
  let q (z : ℝ) := (R z)⁻¹ • (m - z • vL)
  have hr : ContinuousAt R 0 := by unfold R; fun_prop
  have hr0 : R 0 = 1 := by simp [R]
  have hq : ContinuousAt q 0 :=
    (hr.inv₀ (by rw [hr0]; norm_num)).smul
      (continuousAt_const.sub (continuousAt_id.smul continuousAt_const))
  have hq0 : q 0 = m := by simp [q,hr0]
  have he : ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < R z ∧
      q z ∈ interior (convexHull ℝ T) ∧ q z ≠ v 0 := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact (hr.eventually (lt_mem_nhds (show 0 < R 0 by rw [hr0]; norm_num))).and
      ((hq.eventually (isOpen_interior.mem_nhds (by rwa [hq0]))).and
       (hq.eventually (isOpen_ne.mem_nhds (show q 0 ≠ v 0 by rwa [hq0]))))
  obtain ⟨z,hz,hR,hq',hne'⟩ := (eventually_mem_nhdsWithin.and he).exists
  have hz' : 0 < z := hz
  obtain ⟨k,y,w,α,b,u,hk,hα,hup,_,hw,htot,hrep⟩ :=
    hM208 d T (v 0) (q z) ht (mem_insert _ _) hq' hne'.symm
  have hn (i : Fin k) : ∃ x ∈ S, v x = y i := by
    have hy : y i ≠ v 0 := by
      intro h
      have h0 := (hw i).2.2
      rw [h] at h0
      exact hup.ne' h0
    exact (mem_insert_iff.mp (hw i).1).resolve_left hy
  choose a ha hva using hn
  let e : Fin L.card ≃ ↥L := Fintype.equivOfCardEq (by simp)
  let A := Fin.append (fun i => (e i).val) a
  let W := Fin.append (fun _ : Fin L.card => z) (fun i => R z * w i)
  have hW (i : Fin (L.card + k)) : 0 < W i := by
    cases i using Fin.addCases with
    | left i => rw [show W (Fin.castAdd k i) = z by exact Fin.append_left _ _ _]; exact hz'
    | right i =>
      unfold W
      rw [Fin.append_right]
      exact mul_pos hR (hw i).2.1
  obtain ⟨j,B,P,hj,hB,hra,hP,hs,hs'⟩ := combine A W hW v
  refine ⟨j,B,P,R z*α,by omega,hB,?_,?_,mul_pos hR hα,hP,?_,?_⟩
  · rw [hra]
    intro x hx
    let aL : ↥L := ⟨x,hx⟩
    refine ⟨Fin.castAdd k (e.symm aL),?_⟩
    unfold A
    rw [Fin.append_left,e.apply_symm_apply]
  · rw [hra]
    rintro _ ⟨i,rfl⟩
    cases i using Fin.addCases with
    | left i =>
      unfold A
      rw [Fin.append_left]
      exact Or.inl (e i).property
    | right i =>
      unfold A
      rw [Fin.append_right]
      exact Or.inr (ha i)
  · rw [hs,Fin.sum_univ_add]
    simp only [W,Fin.append_left,Fin.append_right,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
    have h := congrArg (fun x => R z*x) htot
    unfold R at *
    linarith
  · rw [hs',Fin.sum_univ_add]
    simp only [W,A,Fin.append_left,Fin.append_right,mul_smul,hva,← Finset.smul_sum]
    rw [Equiv.sum_comp e (fun i : ↥L => v i),Finset.sum_coe_sort]
    have h := congrArg (fun x => R z • x) hrep
    dsimp only [q] at h
    rw [smul_inv_smul₀ hR.ne',smul_add] at h
    rw [sub_eq_iff_eq_add.mp h]
    unfold vL
    abel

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

lemma normalized {t : Fin (s+1) → ℝ} {a w p : Fin (s+1) → ℝ} {C : ℝ}
    (hp : ∀ i, C * p i = w i * expPot (a i) (t 0)) (ht : ∑ i, p i = 1)
    {b q r : Fin k → ℝ} {c : ℝ} (hr : ∀ i, C*r i = q i*expPot (b i) (t 0))
    (hs : c + ∑ i, r i = 1)
    (he : ∑ i, p i • contactCurve t (a i) =
      c • contactCurve t 0 + ∑ i, r i • contactCurve t (b i)) :
    (∀ i, C*c + mixture q b (t i) = mixture w a (t i)) ∧
    ∀ i, deriv (mixture q b) (t i) = deriv (mixture w a) (t i) := by
  have hv (i : Fin (s+1)) :
      ∑ j, p j * expPot (nodes t i) (a j) = c + ∑ j, r j * expPot (nodes t i) (b j) := by
    cases i using Fin.cases with
    | zero => simp [nodes,expPot,ht,hs]
    | succ i =>
      have eq := congrArg (projection (Fin.castAdd (s+1) i)) he
      simp only [contactCurve,map_sum,map_smul,map_add,proj_curve_left,smul_eq_mul] at eq
      simpa [expPot] using eq
  have hd (i : Fin (s+1)) :
      ∑ j, p j * (a j * expPot (nodes t i) (a j)) =
        ∑ j, r j * (b j * expPot (nodes t i) (b j)) := by
    have eq := congrArg (projection (Fin.natAdd s i)) he
    simpa only [contactCurve,map_sum,map_smul,map_add,proj_curve_right,smul_eq_mul,
      zero_mul,mul_zero,zero_add] using eq
  constructor
  · intro i
    have eq := congrArg (fun y => C*y) (hv i)
    have e1 := transfer (t i) _ _ _ _ _ hp (fun _ => 1)
    have e2 := transfer (t i) _ _ _ _ _ hr (fun _ => 1)
    simp only [one_mul,mul_one] at e1 e2
    unfold nodes at eq
    rw [e1,mul_add,e2] at eq
    exact eq.symm
  · intro i
    have eq := congrArg (fun y => C*y) (hd i)
    unfold nodes at eq
    rw [transfer _ _ _ _ _ _ hp (fun x => x),transfer _ _ _ _ _ _ hr (fun x => x)] at eq
    rw [(mix_deriv q b _).deriv,(mix_deriv w a _).deriv]
    exact eq.symm

lemma interpolate (hM206 : M206) (hM207 : M207) (hM208 : M208)
    {t : Fin (s+1) → ℝ} (ht : Function.Injective t)
    {w a : Fin (s+1) → ℝ} (hw : PositiveList w a)
    {D : Set ℝ} (L : Finset ℝ) (hd : D ⊆ Ioi 0) (hcl : Ioi (0:ℝ) ⊆ closure D)
    (hl : (L : Set ℝ) ⊆ Ioi 0) :
    ∃ (k : ℕ) (q b : Fin k → ℝ) (c : ℝ), PositiveList q b ∧ 0 < c ∧
      (L : Set ℝ) ⊆ range b ∧ range b \ (L : Set ℝ) ⊆ D ∧
      k ≤ L.card + 2*(s+1) - 1 ∧
      (∀ i, c + mixture q b (t i) = mixture w a (t i)) ∧
      ∀ i, deriv (mixture q b) (t i) = deriv (mixture w a) (t i) := by
  let C := mixture w a (t 0)
  have hC : 0 < C := Finset.sum_pos
    (fun i _ => mul_pos (hw.2.2 i).1 (Real.exp_pos _)) Finset.univ_nonempty
  let p := fun i => w i * expPot (a i) (t 0) / C
  have hp : PositiveList p a := by
    refine ⟨hw.1,hw.2.1,fun i => ⟨?_,(hw.2.2 i).2⟩⟩
    exact div_pos (mul_pos (hw.2.2 i).1 (Real.exp_pos _)) hC
  have hpt : ∑ i, p i = 1 := by
    unfold p
    rw [← Finset.sum_div]
    exact div_self hC.ne'
  let v := contactCurve t
  let m := ∑ i, p i • v (a i)
  have hne : m ≠ v 0 := by
    intro he
    have eq := congrArg (projection (Fin.natAdd s (0 : Fin (s+1)))) he
    simp only [m,v,contactCurve,map_sum,map_smul,proj_curve_right,smul_eq_mul,
      nodes,sub_self,expPot,zero_mul,Real.exp_zero,mul_one] at eq
    exact (Finset.sum_pos (s := Finset.univ)
      (fun i _ => mul_pos (hp.2.2 i).1 (hp.2.2 i).2) Finset.univ_nonempty).ne' eq
  obtain ⟨S,hS,hi⟩ := interior_atomic hM207 v (curve_diff _ _) _ _ hp hpt
    (by omega) hd hcl (contact_bound hM206 ht)
  obtain ⟨k,b,r,c,hk,hb,hL,hsub,hc,hr,hs,he⟩ := force hM208 v S L m hi hne
  have hk' : 0 < k := by
    by_contra! h
    have hh : k = 0 := by omega
    subst k
    simp at hs
    simp [hs] at he
    exact hne he
  let q := fun i => C * r i / expPot (b i) (t 0)
  have hq : PositiveList q b := by
    refine ⟨hk',hb,fun i => ⟨div_pos (mul_pos hC (hr i)) (Real.exp_pos _),?_⟩⟩
    exact (hsub (mem_range_self i)).elim (fun h => hl h) (fun h => hd (hS h))
  refine ⟨k,q,b,C*c,hq,mul_pos hC hc,hL,?_,by omega,?_⟩
  · intro x hx
    exact hS ((hsub hx.1).resolve_left hx.2)
  · exact normalized (fun i => mul_div_cancel₀ _ hC.ne') hpt
      (fun i => (div_mul_cancel₀ _ (Real.exp_pos _).ne').symm) hs he

end M214Aux

open M214Aux in
theorem verifiedM214 (hM205 : M205) (hM206 : M206) (hM207 : M207) (hM208 : M208) : M214 := by
  intro n X _ _ w a ha D L hd hcl hl
  obtain ⟨t,ht,hr⟩ := enumeration X
  generalize (InnerValues X).ncard = s at *
  cases s with
  | zero => exact False.elim ((Nat.lt_irrefl _) ha.1)
  | succ s =>
    obtain ⟨k,q,b,c,hq,hc,hL,hD,hk,hv,he⟩ :=
      interpolate hM206 hM207 hM208 ht ha L hd hcl hl
    exact ⟨k,q,b,c,hq,hc,hL,hD,hk,upgrade hM205 ht hr ha
      (fun i => (hq.2.2 i).1) hc hv he⟩

end Sphere.Proofs
