import SphereTasks.Part1B
import SphereTasks.Part4
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

namespace Sphere.Proofs
open Sphere.Tasks

open scoped RealInnerProductSpace Topology
open Real Filter
namespace M457Work
noncomputable section

private def R (u : E) := xyz (-u 1) (u 0) (-u 2)
private def D (u : E) := xyz (-u 0) (-u 1) (u 2)
private def W (u : E) := xyz (u 1) (-u 0) (-u 2)
private def ring4 (u : E) : Points 4 := ![u,R u,D u,W u]
private def both (u v : E) : Points 8 := Fin.append (ring4 u) (ring4 v)
private def row (u : E) (g : E → ℝ) := g u+g (R u)+g (D u)+g (W u)
private def P (u v : E) := u 0*v 0+u 1*v 1
private def S (u v : E) := u 0*v 1-u 1*v 0
private def unit (u : E) := u 0^2+u 1^2+u 2^2 = 1
private def test (f : ℝ → ℝ) (u w v : E) := deriv f ⟪u,v⟫ * ⟪w,v⟫

private lemma sum_both (u v : E) (g : E → ℝ) :
    ∑ i, g (both u v i) = row u g+row v g := by
  rw [Fin.sum_univ_add (a:=4) (b:=4)]
  simp only [both,Fin.append_left,Fin.append_right,Fin.sum_univ_four]
  rfl

private lemma ip (u v : E) :
    ⟪u,v⟫ = u 0*v 0 + u 1*v 1 + u 2*v 2 := by
  simp [PiLp.inner_apply,Fin.sum_univ_succ,add_assoc,mul_comm]

/-- The star at a vertex, obtained by moving that vertex alone. -/
private lemma star {n : ℕ} {X : Points n} {f : ℝ → ℝ} (h : Stationary f X)
    (i : Fin n) (w : E) (hw : ⟪X i,w⟫ = 0) : ∑ j, test f (X i) w (X j) = 0 := by
  let U : Points n := fun a => if a = i then w else 0
  have t : Tangent X U := by
    intro a
    by_cases k : a=i
    · subst a;simp [U,hw]
    · simp [U,k]
  let b := fun j => test f (X i) w (X j)
  have h₀ : b i = 0 := by unfold b test;rw [real_inner_comm (X i) w,hw,mul_zero]
  have split (j k : Fin n) : (if j < k then deriv f ⟪X j,X k⟫ * edgeD X U j k else 0) =
      (if j=i then (if j<k then b k else 0) else 0)+
      (if k=i then (if j<k then b j else 0) else 0) := by
    by_cases hj : j=i <;> by_cases hk : k=i
    · subst j k;simp
    · subst j;simp [edgeD,U,b,test,hk]
    · subst k;simp [edgeD,U,b,test,hj,real_inner_comm (X i) (X j),real_inner_comm w (X j)]
    · simp [edgeD,U,hj,hk]
  have eq := h U t
  unfold firstVar at eq
  simp only [Finset.sum_filter,split,Finset.sum_add_distrib] at eq
  rw [Finset.sum_comm (f:=fun j k => if j=i then (if j<k then b k else 0) else 0)] at eq
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at eq
  rw [←Finset.sum_add_distrib] at eq
  refine Eq.trans (Finset.sum_congr rfl ?_) eq
  intro k _
  change b k = _
  rcases lt_trichotomy i k with h|h|h
  · simp [h,h.not_gt]
  · subst k;simp [h₀]
  · simp [h,h.not_gt]

private def balance (f : ℝ → ℝ) (u v : E) :=
  ∀ w : E, ⟪u,w⟫ = 0 → row u (test f u w)+row v (test f u w) = 0
private def rise (u : E) := xyz (-u 2*u 0) (-u 2*u 1) (1-u 2^2)
private def spin (u : E) := xyz (-u 1) (u 0) 0


private lemma ip₀ (u v : E) : ⟪u,v⟫ = u 2*v 2+P u v := by
  rw [ip];unfold P;ring
private lemma ip₁ (u v : E) : ⟪u,R v⟫ = -(u 2*v 2)-S u v := by
  rw [ip];simp [R,S,xyz];ring
private lemma ip₂ (u v : E) : ⟪u,D v⟫ = u 2*v 2-P u v := by
  rw [ip];simp [D,P,xyz];ring
private lemma ip₃ (u v : E) : ⟪u,W v⟫ = -(u 2*v 2)+S u v := by
  rw [ip];simp [W,S,xyz];ring

variable {u v : E} {f : ℝ → ℝ}

private lemma selfP (hu : unit u) : P u u = 1-u 2^2 := by
  unfold unit at hu
  unfold P
  linarith

private lemma selfS (u : E) : S u u = 0 := by unfold S;ring

private lemma squares (hu : unit u) (hv : unit v) :
    P u v ^ 2+S u v ^ 2 = (1-u 2^2)*(1-v 2^2) := by
  rw [←selfP hu,←selfP hv]; unfold P S;ring

private lemma rise_orth (hu : unit u) : ⟪u,rise u⟫ = 0 := by
  rw [ip]
  simp [rise,xyz]
  unfold unit at hu
  linear_combination -u 2*hu

private lemma riseP (u v : E) : P (rise u) v = -u 2*P u v := by
  simp [P,rise,xyz];ring
private lemma riseS (u v : E) : S (rise u) v = -u 2*S u v := by
  simp [S,rise,xyz];ring
private lemma riseZ (u : E) : rise u 2 = 1-u 2^2 := rfl

private lemma inside (f : ℝ → ℝ) (hu : unit u) :
    row u (test f u (rise u)) =
    2*u 2*(1-u 2^2)*(deriv f (2*u 2^2-1)-deriv f (-(u 2^2))) := by
  have hh : ⟪rise u,u⟫ = 0 := (real_inner_comm _ _).trans (rise_orth hu)
  unfold row test
  rw [hh,ip₁,ip₁,ip₂,ip₂,ip₃,ip₃,riseP,riseS,riseZ,selfP hu,selfS]
  rw [show u 2*u 2-(1-u 2^2)=2*u 2^2-1 by ring]
  simp only [sub_zero,add_zero,←sq]
  ring

private def middle (g : ℝ → ℝ) (p a b : ℝ) :=
  (g (p+a)+g (p-a)-g (-p+b)-g (-p-b))/2

private lemma abs_sum (g : ℝ → ℝ) (p a : ℝ) :
    g (p+|a|)+g (p-|a|) = g (p+a)+g (p-a) := by
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,sub_neg_eq_add,←sub_eq_add_neg,add_comm]

private lemma abs_diff (f : ℝ → ℝ) (p a : ℝ) :
    deriv f (p+a)-deriv f (p-a) = 2*a*s4Average f p |a| := by
  rcases lt_trichotomy a 0 with h|rfl|h
  · rw [abs_of_neg h,s4Average]
    simp [h.ne]
    field_simp [h.ne]; ring
  · simp
  · rw [abs_of_pos h,s4Average]
    simp [h.ne',mul_div_cancel₀ _ (mul_ne_zero two_ne_zero h.ne')]

private lemma outside (f : ℝ → ℝ) (u v : E) :
    row v (test f u (rise u)) =
      2*v 2*(1-u 2^2)*middle (deriv f) (u 2*v 2) |P u v| |S u v| -
      2*u 2*((P u v)^2*s4Average f (u 2*v 2) |P u v|+
        (S u v)^2*s4Average f (-(u 2*v 2)) |S u v|) := by
  unfold row test middle
  rw [ip₀ u v,ip₀ (rise u) v,ip₁,ip₁,ip₂,ip₂,ip₃,ip₃,riseP,riseS,riseZ]
  rw [abs_sum,sub_sub,abs_sum]
  linear_combination -u 2*P u v*abs_diff f (u 2*v 2) (P u v)
    - u 2*S u v*abs_diff f (-(u 2*v 2)) (S u v)


private def compatible (f : ℝ → ℝ) (u v : E) :=
  P u v = 0 ∨ s4Average f (u 2*v 2) |P u v| = s4Average f (-(u 2*v 2)) |S u v|

private lemma height (hu : unit u) (hv : unit v) (h : balance f u v)
    (hz : 0 < u 2) (ha : u 2^2 < 1) (hc : compatible f u v) :
    deriv f (2*u 2^2-1)-deriv f (-(u 2^2)) +
      (u 2*v 2)/(u 2^2)*middle (deriv f) (u 2*v 2) |P u v| |S u v| -
      (1-v 2^2)*s4Average f (-(u 2*v 2)) |S u v| = 0 := by
  have eq := h (rise u) (rise_orth hu)
  rw [inside f hu,outside] at eq
  have ht : (P u v)^2*s4Average f (u 2*v 2) |P u v|+
        (S u v)^2*s4Average f (-(u 2*v 2)) |S u v| =
      (1-u 2^2)*(1-v 2^2)*s4Average f (-(u 2*v 2)) |S u v| := by
    rw [←squares hu hv,add_mul]
    rcases hc with h|h
    · simp [h]
    · rw [h]
  rw [ht] at eq
  have hr : (u 2*v 2)/(u 2^2) = v 2/u 2 := by field_simp
  rw [hr]
  apply mul_left_cancel₀ (show 2*u 2*(1-u 2^2) ≠ 0 from
    (mul_pos (mul_pos (by norm_num) hz) (sub_pos.mpr ha)).ne')
  have e : u 2*(v 2/u 2)=v 2 := mul_div_cancel₀ _ hz.ne'
  linear_combination eq + 2*(1-u 2^2)*middle (deriv f) (u 2*v 2) |P u v| |S u v| * e

private lemma revP (u v : E) : P v u = P u v := by unfold P;ring
private lemma revS (u v : E) : |S v u| = |S u v| := by
  rw [show S v u = -S u v by unfold S;ring,abs_neg]

private lemma equations (hu : unit u) (hv : unit v) (h : balance f u v) (h' : balance f v u)
    (hz : 0 < u 2) (hw : 0 < v 2) (ha : u 2^2 < 1) (hb : v 2^2 < 1)
    (hc : compatible f u v) :
    s4Equations f (u 2^2) (v 2^2) |P u v| |S u v| := by
  have hd : compatible f v u := by
    unfold compatible
    rw [revP u v,revS u v,mul_comm (v 2) (u 2)]
    exact hc
  have hw' := height hv hu h' hw hb hd
  rw [revP u v,revS u v,mul_comm (v 2) (u 2)] at hw'
  unfold s4Equations
  rw [←mul_pow,Real.sqrt_sq (mul_pos hz hw).le]
  exact ⟨height hu hv h hz ha hc,hw'⟩


private lemma Rpolar (z t : ℝ) :
    R (polar z t) = polar (-z) (t+π/2) := by
  simp [R,polar,xyz,Real.cos_add_pi_div_two,Real.sin_add_pi_div_two]

private lemma Dpolar (z t : ℝ) :
    D (polar z t) = polar z (t+π) := by
  simp [D,polar,xyz,Real.cos_add_pi,Real.sin_add_pi]

private lemma Wpolar (z t : ℝ) :
    W (polar z t) = polar (-z) (t+3*(π/2)) := by
  rw [show t+3*(π/2)=t+π+π/2 by ring]
  simp [W,polar,xyz,Real.cos_add_pi_div_two,Real.sin_add_pi_div_two]

private def east (A : ℝ) := polar (√A) 0
private def arm (B θ : ℝ) := polar (√B) θ

private lemma standard (A B θ : ℝ) : twoS4 A B θ = both (east A) (arm B θ) := by
  have h : both (east A) (arm B θ) =
      ![east A,R (east A),D (east A),W (east A),arm B θ,R (arm B θ),D (arm B θ),W (arm B θ)] :=
    by funext i;fin_cases i <;> rfl
  rw [h]
  funext i
  fin_cases i <;> norm_num [twoS4,east,arm,Rpolar,Dpolar,Wpolar] <;> congr 1 <;> ring

private lemma polar_unit {A : ℝ} (ha : 0 ≤ A) (hb : A < 1) (θ : ℝ) :
    unit (polar (√A) θ) := by
  simp [unit,polar,xyz,Real.sq_sqrt ha,mul_pow,Real.sq_sqrt (sub_nonneg.mpr hb.le)]
  linear_combination (1-A)*Real.cos_sq_add_sin_sq θ

private lemma raw (A B θ : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    P (east A) (arm B θ) = (√(1-A)*√(1-B))*cos θ ∧
    S (east A) (arm B θ) = (√(1-A)*√(1-B))*sin θ := by
  simp [P,S,east,arm,polar,xyz,Real.sq_sqrt ha,Real.sq_sqrt hb,mul_assoc]

private lemma command (u v : E) (h : Stationary f (both u v)) :
    balance f u v ∧ balance f v u := by
  constructor
  · intro w hw
    have k := star h 0 w (show ⟪both u v 0,w⟫ = 0 from hw)
    rw [sum_both] at k
    exact k
  · intro w hw
    have k := star h 4 w (show ⟪both u v 4,w⟫ = 0 from hw)
    rw [sum_both,add_comm] at k
    exact k

private lemma endpoint {A B : ℝ} (hB : 0 < B) (hBA : B < A) (hA : A < 1)
    (h : Stationary f (twoS4 A B (π/2))) : s4Equations f A B 0 (√(1-A)*√(1-B)) := by
  have a := hB.trans hBA
  have b := hBA.trans hA
  rw [standard] at h
  obtain ⟨h₁,h₂⟩ := command _ _ h
  obtain ⟨h₃,h₄⟩ := raw A B (π/2) a.le hB.le
  rw [cos_pi_div_two,mul_zero] at h₃
  rw [sin_pi_div_two,mul_one] at h₄
  have e := equations (polar_unit a.le hA 0) (polar_unit hB.le b (π/2))
    h₁ h₂ (Real.sqrt_pos.mpr a) (Real.sqrt_pos.mpr hB)
    (by change (√A)^2 < 1;rwa [Real.sq_sqrt a.le])
    (by change (√B)^2 < 1;rwa [Real.sq_sqrt hB.le]) (Or.inl h₃)
  change s4Equations f ((√A)^2) ((√B)^2) |P (east A) (arm B (π/2))|
    |S (east A) (arm B (π/2))| at e
  rwa [Real.sq_sqrt a.le,Real.sq_sqrt hB.le,h₃,h₄,abs_zero,
    abs_of_nonneg (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))] at e


private lemma RR (u : E) : R (R u) = D u := by simp [R,D,xyz]
private lemma RD (u : E) : R (D u) = W u := by simp [R,D,W,xyz]
private lemma RW (u : E) : R (W u) = u := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [R,W,xyz]
private lemma Ri (u v : E) : ⟪R u,R v⟫ = ⟪u,v⟫ := by
  rw [ip,ip];simp [R,xyz];ring

private lemma rowR (g : E → ℝ) (u : E) :
    row u (fun t => g (R t)) = row u g := by
  unfold row
  dsimp only
  rw [RR,RD,RW]
  ring

private lemma row_const (g : E → ℝ) (h : ∀ u, g (R u) = g u) (u : E) :
    row u g = 4*g u := by
  unfold row
  rw [←RD,←RR,h,h,h,h,h,h]
  ring


private lemma ordered {n : ℕ} (X : Points n) (f : ℝ → ℝ) :
    2 * Energy (dot f) X = ∑ i, ((∑ j, f ⟪X i,X j⟫)-f ⟪X i,X i⟫) := by
  let g := fun i j : Fin n => if i < j then f ⟪X i,X j⟫ else 0
  have e : Energy (dot f) X = ∑ i, ∑ j, g i j := by
    simp only [Energy,dot,Finset.sum_filter,g]
  have rev : Energy (dot f) X = ∑ i, ∑ j, g j i := by rw [e,Finset.sum_comm]
  rw [two_mul]
  conv_lhs => lhs;rw [e]
  conv_lhs => rhs;rw [rev]
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [←Finset.sum_add_distrib]
  have eq : f ⟪X i,X i⟫ = ∑ j, if i=j then f ⟪X i,X j⟫ else 0 := by simp
  conv_rhs => rhs;rw [eq]
  rw [←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h|rfl|h
  · simp [g,h,h.not_gt,h.ne]
  · simp [g]
  · simp [g,h,h.not_gt,h.ne',real_inner_comm (X i) (X j)]

private def interact (f : ℝ → ℝ) (u v : E) := row v (fun t => f ⟪u,t⟫)
private def share (f : ℝ → ℝ) (u v x : E) :=
  interact f x u+interact f x v-f ⟪x,x⟫

private lemma inv (f : ℝ → ℝ) (u v x : E) : share f u v (R x) = share f u v x := by
  have eq (t : E) : interact f (R x) t = interact f x t := by
    unfold interact
    rw [←rowR (fun a => f ⟪R x,a⟫) t]
    simp only [Ri]
  unfold share
  rw [eq,eq,Ri]

private lemma double (f : ℝ → ℝ) (u v : E) :
    2 * Energy (dot f) (both u v) = 4*share f u v u+4*share f u v v := by
  rw [ordered]
  have roweq (x : E) : (∑ j, f ⟪x,both u v j⟫) - f ⟪x,x⟫ = share f u v x := by
    rw [sum_both u v (fun t => f ⟪x,t⟫)];rfl
  simp_rw [roweq]
  rw [sum_both,row_const _ (inv _ _ _),row_const _ (inv _ _ _)]

private def cross (f : ℝ → ℝ) (p a b : ℝ) :=
  f (p+a)+f (p-a)+f (-p+b)+f (-p-b)
private def core (f : ℝ → ℝ) (A : ℝ) := 4*f (-A)+2*f (2*A-1)

private lemma inter (f : ℝ → ℝ) (u v : E) :
    interact f u v = cross f (u 2*v 2) (P u v) (S u v) := by
  unfold interact row cross
  dsimp only
  rw [ip₀ u v,ip₁,ip₂,ip₃];ring
private lemma symm_inter (f : ℝ → ℝ) (u v : E) :
    interact f v u = interact f u v := by
  rw [inter,inter,revP u v,mul_comm (v 2) (u 2),
    show S v u = -S u v by unfold S;ring]
  unfold cross
  rw [sub_neg_eq_add,←sub_eq_add_neg];ring
private lemma self_inter (f : ℝ → ℝ) (hu : unit u) :
    2*(interact f u u-f ⟪u,u⟫) = core f (u 2^2) := by
  rw [inter,ip₀,selfP hu,selfS,←sq]
  unfold cross core
  rw [show u 2^2-(1-u 2^2)=2*u 2^2-1 by ring]
  simp only [sub_zero,add_zero]
  ring

private lemma cost_both (f : ℝ → ℝ) (hu : unit u) (hv : unit v) :
    Energy (dot f) (both u v) =
      core f (u 2^2)+core f (v 2^2)+4*cross f (u 2*v 2) (P u v) (S u v) := by
  have h := double f u v
  unfold share at h
  rw [symm_inter f u v,inter f u v] at h
  linarith only [h,self_inter f hu,self_inter f hv]


variable {g : ℝ → ℝ}
private abbrev J : Set ℝ := Set.Ioo (-1) 1
private abbrev same (f g : ℝ → ℝ) := Set.EqOn f g (Set.Ico (-1) 1)
private lemma local_eq (h : same f g) {t : ℝ} (ht : t ∈ J) :
    f =ᶠ[𝓝 t] g :=
  (isOpen_Ioo.eventually_mem ht).mono fun _ hx => h ⟨hx.1.le,hx.2⟩

/-- At antipodes equality of the ambient derivatives is not assumed:
    the first variation of that particular edge vanishes. -/
private lemma transfer {X : Points 8} (hx : Configuration X) (hs : Stationary f X)
    (h : same f g) : Stationary g X := by
  intro v hv
  refine Eq.trans ?_ (hs v hv)
  unfold firstVar
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  have hij := (Finset.mem_filter.mp hj).2
  have h₁ : ⟪X i,X j⟫ < 1 := by
    have hq := norm_sub_sq_real (X i) (X j)
    rw [hx.2,hx.2] at hq
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr (hx.1.ne hij.ne))
    nlinarith
  by_cases h₂ : X i+X j = 0
  · have he : edgeD X v i j = 0 := by
      have e : -X i = X j := neg_eq_iff_add_eq_zero.mpr h₂
      have ht := hv j
      rw [←e,inner_neg_left] at ht
      rw [edgeD,←e,inner_neg_right,real_inner_comm (X i) (v i),hv i]
      linarith
    rw [he,mul_zero,mul_zero]
  have h₃ : -1 < ⟪X i,X j⟫ := by
    have hq := norm_add_sq_real (X i) (X j)
    rw [hx.2,hx.2] at hq
    nlinarith [norm_pos_iff.mpr h₂]
  rw [(local_eq h ⟨h₃,h₁⟩).deriv_eq]

variable {A B p b : ℝ}

private lemma sep (hB : 0 < B) (hBA : B < A) (hA : A < 1)
    (hp : 0 < p) (hb : 0 < b) (hp₂ : p^2=A*B) (hb₂ : b^2=(1-A)*(1-B)) :
    p+b < 1 := by
  have hs : 2*p < A+B := by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hBA.ne)]
  have h : p < 1 := by linarith
  nlinarith [sq_nonneg (b-(1-p))]

private lemma transfer_ep (hB : 0 < B) (hBA : B < A) (hA : A < 1)
    (hp : 0 < √(A*B)) (hb : 0 < b) (hs : √(A*B)+b < 1)
    (h : same f g) (he : s4Equations f A B 0 b) : s4Equations g A B 0 b := by
  unfold s4Equations s4Average at he ⊢
  simp [hb.ne'] at he ⊢
  have eq (x : ℝ) (l : -1 < x) (r : x < 1) : deriv f x = deriv g x :=
    (local_eq h ⟨l,r⟩).deriv_eq
  rw [eq (2*A-1) (by linarith) (by linarith),eq (-A) (by linarith) (by linarith),
    eq (2*B-1) (by linarith) (by linarith),eq (-B) (by linarith) (by linarith),
    eq (√(A*B)) (by linarith) (by linarith),
    eq (-√(A*B)+b) (by linarith) (by linarith),eq (-√(A*B)-b) (by linarith) (by linarith)] at he
  exact he


private lemma value (hg : validS4 g) (h : same f g) {x : ℝ} (hx : x ∈ J) :
    HasDerivAt f (deriv g x) x := by
  have hs := hg.1.contDiffAt (Iio_mem_nhds hx.2)
  exact (hs.differentiableAt (by norm_num)).hasDerivAt.congr_of_eventuallyEq (local_eq h hx)

private lemma slope (hg : validS4 g) {x : ℝ} (hx : x ∈ J) :
    HasDerivAt (deriv g) (iteratedDeriv 2 g x) x := by
  have hp := (hg.2 x ⟨hx.1.le,hx.2⟩).1
  rw [show (2:ℕ)=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one] at hp ⊢
  exact (differentiableAt_of_deriv_ne_zero hp.ne').hasDerivAt

private def force (g : ℝ → ℝ) (p x v : ℝ) :=
  (deriv g (p+x)-deriv g (p-x))*v
private def accel (g : ℝ → ℝ) (p x v a : ℝ) :=
  (iteratedDeriv 2 g (p+x)+iteratedDeriv 2 g (p-x))*v^2 + force g p x a

private lemma df (hg : validS4 g) (h : same f g) {x : ℝ → ℝ} {z t : ℝ}
    (dx : HasDerivAt x z t) (hl : p-x t ∈ J) (hr : p+x t ∈ J) :
    HasDerivAt (fun θ => f (p+x θ)+f (p-x θ)) (force g p (x t) z) t := by
  have ha := (value hg h hr).comp t (dx.const_add p)
  have hb := (value hg h hl).comp t (dx.const_sub p)
  exact (ha.add hb).congr_deriv (by unfold force;ring)

private lemma dforce (hg : validS4 g) {x v : ℝ → ℝ} {a t : ℝ}
    (dx : HasDerivAt x (v t) t) (dv : HasDerivAt v a t)
    (hl : p-x t ∈ J) (hr : p+x t ∈ J) :
    HasDerivAt (fun θ => force g p (x θ) (v θ)) (accel g p (x t) (v t) a) t := by
  have ha := (slope hg hr).comp t (dx.const_add p)
  have hb := (slope hg hl).comp t (dx.const_sub p)
  exact ((ha.sub hb).mul dv).congr_deriv (by simp [accel,force,Function.comp_def];ring)

private def total (f : ℝ → ℝ) (K p b θ : ℝ) :=
  K+4*cross f p (b*cos θ) (b*sin θ)
private def velocity (g : ℝ → ℝ) (p b θ : ℝ) :=
  4*(force g p (b*cos θ) (b*(-sin θ))+force g (-p) (b*sin θ) (b*cos θ))

private lemma valid (hp : 0 < p) (hb : 0 < b) (hs : p+b < 1) (θ : ℝ) :
    p-b*cos θ ∈ J ∧ p+b*cos θ ∈ J ∧ -p-b*sin θ ∈ J ∧ -p+b*sin θ ∈ J := by
  have h₁ := abs_le.mp (Real.abs_cos_le_one θ)
  have h₂ := abs_le.mp (Real.abs_sin_le_one θ)
  have c₁ := mul_le_mul_of_nonneg_left h₁.1 hb.le
  have c₂ := mul_le_mul_of_nonneg_left h₁.2 hb.le
  have s₁ := mul_le_mul_of_nonneg_left h₂.1 hb.le
  have s₂ := mul_le_mul_of_nonneg_left h₂.2 hb.le
  simp only [J,Set.mem_Ioo]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
    ⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

private lemma dtotal (hg : validS4 g) (h : same f g) (hp : 0 < p) (hb : 0 < b)
    (hs : p+b < 1) (K : ℝ) : deriv (total f K p b) = velocity g p b := by
  funext t
  obtain ⟨h₁,h₂,h₃,h₄⟩ := valid hp hb hs t
  have dc := (Real.hasDerivAt_cos t).const_mul b
  have ds := (Real.hasDerivAt_sin t).const_mul b
  have h' := ((df hg h dc h₁ h₂).add (df hg h ds h₃ h₄)).const_mul 4
  have eq : total f K p b =
      (fun θ => K + 4*((f (p+b*cos θ)+f (p-b*cos θ))+
        (f (-p+b*sin θ)+f (-p-b*sin θ)))) := by
    funext θ;unfold total cross;ring
  rw [eq]
  exact (h'.const_add K).deriv

private lemma dvelocity (hg : validS4 g) (hp : 0 < p) (hb : 0 < b)
    (hs : p+b < 1) :
    deriv (velocity g p b) (π/2) =
      8*b^2*(iteratedDeriv 2 g p-s4Average g (-p) b) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := valid hp hb hs (π/2)
  have dc := (Real.hasDerivAt_cos (π/2)).const_mul b
  have ds := (Real.hasDerivAt_sin (π/2)).const_mul b
  have dc' := (Real.hasDerivAt_sin (π/2)).neg.const_mul b
  have h := ((dforce hg dc dc' h₁ h₂).add (dforce hg ds dc h₃ h₄)).const_mul 4
  change deriv (velocity g p b) (π/2) = _
  have he := h.deriv
  change deriv (velocity g p b) (π/2) = _ at he
  rw [he]
  simp [accel,force,s4Average,hb.ne']
  field_simp
  ring


private lemma explicit_cost (f : ℝ → ℝ) (hB : 0 < B) (hBA : B < A) (hA : A < 1) :
    s4Cost f A B = total f (core f A+core f B) (√(A*B)) (√(1-A)*√(1-B)) := by
  funext θ
  have a := hB.trans hBA
  have b := hBA.trans hA
  have hu : unit (east A) := polar_unit a.le hA 0
  have hv : unit (arm B θ) := polar_unit hB.le b θ
  obtain ⟨hp,hs⟩ := raw A B θ a.le hB.le
  rw [s4Cost,standard,cost_both f hu hv,hp,hs]
  change core f ((√A)^2)+core f ((√B)^2)+4*cross f (√A*√B) _ _ = _
  rw [Real.sq_sqrt a.le,Real.sq_sqrt hB.le,←Real.sqrt_mul a.le]
  rfl

private lemma absurd (hM454 : M454) (hM456 : M456) {a : ℝ}
    (hg : validS4 g) (h : s4Param A B a b) (he : s4Equations g A B a b)
    (h₁ : s4Average g (√(A*B)) a ≤ s4Average g (-√(A*B)) b)
    (h₂ : a = 0 ∨ s4Average g (√(A*B)) a = s4Average g (-√(A*B)) b) : False := by
  obtain ⟨hA,hA',hB,hb,hd⟩ := hM454 g A B a b hg h he h₁ h₂
  exact (hM456 g A B a b hg h hA hA' hB hb).not_ge hd
end
end M457Work

open M457Work

theorem verifiedM457 (hM453 : M453) (hM454 : M454) (hM456 : M456) (hM125 : M125) : M457 := by
  rintro f ⟨g,hg,he⟩
  constructor
  · intro X hx hs hi
    obtain ⟨A,B,a,b,h,_,e,eq⟩ := hM453 g X hg hx (transfer hx hs he) hi
    exact M457Work.absurd hM454 hM456 hg h e eq.le (Or.inr eq)
  intro A B hB hBA hA hs
  let p := √(A*B)
  let b := √(1-A)*√(1-B)
  have ha := hB.trans hBA
  have hb' := hBA.trans hA
  have hp : 0 < p := Real.sqrt_pos.mpr (mul_pos ha hB)
  have hb : 0 < b := mul_pos (Real.sqrt_pos.mpr (sub_pos.mpr hA))
    (Real.sqrt_pos.mpr (sub_pos.mpr hb'))
  have hb₂ : b^2=(1-A)*(1-B) := by
    unfold b
    rw [mul_pow,Real.sq_sqrt (sub_nonneg.mpr hA.le),Real.sq_sqrt (sub_nonneg.mpr hb'.le)]
  have hsep := sep hB hBA hA hp hb (Real.sq_sqrt (mul_pos ha hB).le) hb₂
  have heq := transfer_ep hB hBA hA hp hb hsep he (endpoint hB hBA hA hs)
  have hparam : s4Param A B 0 b :=
    ⟨hB,hBA,hA,le_rfl,hb,by rw [zero_pow (by decide : 2 ≠ 0),zero_add,hb₂]⟩
  have hgap : s4Average g (-p) b < iteratedDeriv 2 g p := by
    by_contra! h
    exact M457Work.absurd hM454 hM456 hg hparam heq (by simpa [s4Average,p] using h)
      (Or.inl rfl)
  rw [explicit_cost f hB hBA hA,show (2:ℕ)=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one,
    dtotal hg he hp hb hsep,dvelocity hg hp hb hsep]
  exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hb)) (sub_pos.mpr hgap)

end Sphere.Proofs
