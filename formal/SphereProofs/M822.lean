import SphereTasks.Part8AB
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace

namespace M822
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
private lemma centerRange_x_lt {A B x : ℝ} (hcr : centerRange A B x) : x < (A - B) / 2 := by
  rcases hcr with ⟨hx_pos, hBA, ⟨_, _, hc0, hd0, _, _, _, hd1⟩, hmax⟩
  by_contra hnx
  have hle : A - x ≤ B + x := by linarith only [hnx]
  have h46 : ⟪movingFour A B x x 4, movingFour A B x x 6⟫ ≤ 1 / 3 := hmax 4 6 (by decide)
  have h26 : ⟪movingFour A B x x 2, movingFour A B x x 6⟫ ≤ 1 / 3 := hmax 2 6 (by decide)
  dsimp [movingFour, signedHeights, fourHeights] at h46 h26
  rw [inner_xyz] at h46 h26
  simp only [rimRadius_neg, mul_zero, zero_add, mul_neg, neg_mul, neg_neg] at h46 h26
  set c := B - x
  set d := A - x
  have hcd : c < d := by dsimp [c, d]; linarith only [hBA]
  have hc_sq : c ^ 2 ≤ 1 := by nlinarith only [hc0, hcd, hd1]
  have hd_sq : d ^ 2 ≤ 1 := by nlinarith only [hd0, hd1]
  have hprod_le : rimRadius c * rimRadius d ≤ 1 / 3 + c * d := by linarith only [h46]
  have hsq_ineq : (rimRadius c * rimRadius d) ^ 2 ≤ (1 / 3 + c * d) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hprod_le 2
  have hr_sq : (rimRadius c * rimRadius d) ^ 2 = (1 - c ^ 2) * (1 - d ^ 2) := by
    calc (rimRadius c * rimRadius d) ^ 2 = rimRadius c ^ 2 * rimRadius d ^ 2 := by ring
      _ = (1 - c ^ 2) * (1 - d ^ 2) := by rw [rimRadius_sq hc_sq, rimRadius_sq hd_sq]
  rw [hr_sq] at hsq_ineq
  have hquad : 8 / 9 ≤ c ^ 2 + d ^ 2 + (2 / 3) * (c * d) := by linarith only [hsq_ineq]
  have hlt_83 : c ^ 2 + d ^ 2 + (2 / 3) * (c * d) < (8 / 3) * d ^ 2 := by
    nlinarith only [hc0, hcd]
  have hd2_gt : 1 / 3 < d ^ 2 := by linarith only [hquad, hlt_83]
  have hd2_le : d ^ 2 ≤ 1 / 3 := by
    nlinarith only [hle, hd0, h26]
  linarith only [hd2_gt, hd2_le]


private abbrev r := rimRadius
private def H (u v : ℝ) := r u * r v - u*v
private def L (u v : ℝ) := -(r u * r v) - u*v
private def K (u v : ℝ) := (u/r u)*r v + (v/r v)*r u + (u+v)
private def J (u v : ℝ) := (u/r u)*r v + (v/r v)*r u - (u+v)
private def w (u : ℝ) := 2 * u^2-1
private def tr (z t : ℝ) := max 0 (t-z)

private def D (f : ℝ → ℝ) (a b c d x : ℝ) :=
    4*a*f (w a) - 4*d*f (w d) + (4*b*f (w b) - 4*c*f (w c)) +
    2*(K d c*f (H d c) - K a b*f (H a b)) +
    2*(J a b*f (L a b) - J d c*f (L d c)) +
    4*((d-b)*f (b*d) - (a-c)*f (a*c)) +
    8*x*(f (-(a*d)) + f (-(b*c)))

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
    HasDerivAt (fun u => tr z u ^ 3 / 3) (tr z t ^ 2) t := by
  have hd := ((hinge (t-z) 1).comp t ((hasDerivAt_id' t).sub_const z)).div_const 3
  convert hd using 1 <;> try rfl
  unfold tr
  push_cast
  ring

private theorem dr {t : ℝ} (h : t^2 < 1) : HasDerivAt r (-(t/r t)) t := by
  have hd := (((hasDerivAt_id' t).pow 2).const_sub 1).sqrt (by
    change 1-t^2 ≠ 0
    linarith)
  convert hd using 1 <;> try rfl
  unfold r rimRadius
  norm_num [Pi.pow_apply]
  ring

private theorem hw {u : ℝ → ℝ} {t du : ℝ} (h : HasDerivAt u du t) :
    HasDerivAt (fun y => w (u y)) (4*u t*du) t := by
  convert (((h.pow 2).const_mul 2).sub_const 1) using 1 <;> try rfl
  norm_num
  ring
private theorem hhigh {u v : ℝ → ℝ} {t e : ℝ}
    (hu : HasDerivAt u e t) (hv : HasDerivAt v e t) (a : u t ^ 2 < 1) (b : v t ^ 2 < 1) :
    HasDerivAt (fun y => H (u y) (v y)) (-K (u t) (v t)*e) t := by
  convert (((dr a).comp t hu).mul ((dr b).comp t hv)).sub (hu.mul hv) using 1 <;> try rfl
  simp only [Function.comp_apply,K]
  ring
private theorem hlow {u v : ℝ → ℝ} {t e : ℝ}
    (hu : HasDerivAt u e t) (hv : HasDerivAt v e t) (a : u t ^ 2 < 1) (b : v t ^ 2 < 1) :
    HasDerivAt (fun y => L (u y) (v y)) (J (u t) (v t)*e) t := by
  convert ((((dr a).comp t hu).mul ((dr b).comp t hv)).neg).sub (hu.mul hv) using 1 <;> try rfl
  simp only [Function.comp_apply,J]
  ring

private theorem sq_lt {x : ℝ} (ha : 0 < x) (hb : x < 1) : x^2 < 1 := by nlinarith

private theorem D_formula {F f : ℝ → ℝ} (hf : ∀ t, HasDerivAt F (f t) t)
    {A B x : ℝ} (h : centerRange A B x) :
    HasDerivAt (fun u => Energy (dot F) (movingFour A B u u))
      (D f (A+x) (B+x) (B-x) (A-x) x) x := by
  rcases h.2.2.1 with ⟨a0,b0,c0,d0,a1,b1,c1,d1⟩
  have a := sq_lt a0 a1
  have b := sq_lt b0 b1
  have c := sq_lt c0 c1
  have d := sq_lt d0 d1
  have da : HasDerivAt (fun u => A+u) 1 x := (hasDerivAt_id' x).const_add A
  have db : HasDerivAt (fun u => B+u) 1 x := (hasDerivAt_id' x).const_add B
  have dc : HasDerivAt (fun u => B-u) (-1) x := (hasDerivAt_id' x).const_sub B
  have dd : HasDerivAt (fun u => A-u) (-1) x := (hasDerivAt_id' x).const_sub A
  have comp {g : ℝ → ℝ} {e} (hg : HasDerivAt g e x) :
      HasDerivAt (fun u => F (g u)) (f (g x)*e) x := (hf _).comp x hg
  have ha := (((comp (hw da)).add (comp (hw db))).add (comp (hw dc))).add (comp (hw dd))
  have hh := (ha.add ((comp (hhigh da db a b)).const_mul 2)).add
    ((comp (hlow da db a b)).const_mul 2)
  have hl := (hh.add ((comp (hhigh dc dd c d)).const_mul 2)).add
    ((comp (hlow dc dd c d)).const_mul 2)
  have hu := (hl.add ((comp (da.mul dc)).const_mul 4)).add
    ((comp (da.mul dd).neg).const_mul 4)
  have hv := (hu.add ((comp (db.mul dc).neg).const_mul 4)).add
    ((comp (db.mul dd)).const_mul 4)
  have he (v y) : K v y = K y v ∧ J v y = J y v ∧ H v y = H y v ∧ L v y = L y v := by
    unfold K J H L
    constructor
    · ring
    constructor
    · ring
    constructor <;> ring
  obtain ⟨eK,eJ,eH,eL⟩ := he (B-x) (A-x)
  simp only [eK,eJ,eH,eL] at hv
  have hv' := hv.congr_of_eventuallyEq (f₁ := fun u => Energy (dot F) (movingFour A B u u)) (by
    filter_upwards [(da.pow 2).continuousAt.eventually (gt_mem_nhds a),
      (db.pow 2).continuousAt.eventually (gt_mem_nhds b),
      (dc.pow 2).continuousAt.eventually (gt_mem_nhds c),
      (dd.pow 2).continuousAt.eventually (gt_mem_nhds d)] with u au bu cu du
    exact energy_signedHeights F au.le bu.le cu.le du.le)
  convert hv' using 1
  simp only [D,Pi.mul_apply,Pi.neg_apply]
  ring

private structure Box (a b c d x : ℝ) : Prop where
  pos : 0 < x
  c0 : 0 < c
  bd : b < d
  ad : a = d + 2*x
  bc : b = c + 2*x
  asq : a^2 ≤ 2/3
  pp : b*d ≤ 1/3
  hh : H d c ≤ 1/3

private theorem box {A B x} (h : centerRange A B x) : Box (A+x) (B+x) (B-x) (A-x) x := by
  have hx := centerRange_x_lt h
  have hmax := h.2.2.2
  have hm := hmax 0 1 (by decide)
  have hp := hmax 2 6 (by decide)
  have hh := hmax 4 6 (by decide)
  dsimp [movingFour,signedHeights,fourHeights] at hm hp hh
  rw [inner_xyz] at hm hp hh
  simp only [rimRadius_neg,mul_zero,zero_mul,add_zero,zero_add,mul_neg,neg_mul,neg_neg] at hm hp hh
  have ha := sq_lt h.2.2.1.1 h.2.2.1.2.2.2.2.1
  refine ⟨h.1,h.2.2.1.2.2.1,by linarith,by ring,by ring,?_,hp,?_⟩
  · nlinarith only [rimRadius_sq ha.le,hm]
  · unfold H r
    linarith only [hh]

variable {a b c d x : ℝ}

private theorem Box.b0 (h : Box a b c d x) : 0 < b := by linarith only [h.bc,h.pos,h.c0]
private theorem Box.d0 (h : Box a b c d x) : 0 < d := h.b0.trans h.bd
private theorem Box.a0 (h : Box a b c d x) : 0 < a := by linarith only [h.ad,h.d0,h.pos]
private theorem Box.da (h : Box a b c d x) : d < a := by linarith only [h.ad,h.pos]
private theorem Box.cb (h : Box a b c d x) : c < b := by linarith only [h.bc,h.pos]
private theorem Box.bsq (h : Box a b c d x) : b^2 ≤ 1/3 := by
  nlinarith only [h.pp,h.bd,h.b0]
private theorem Box.csq (h : Box a b c d x) : c^2 ≤ 1/3 :=
  (pow_le_pow_left₀ h.c0.le h.cb.le 2).trans h.bsq
private theorem Box.dsq (h : Box a b c d x) : d^2 ≤ 2/3 :=
  (pow_le_pow_left₀ h.d0.le h.da.le 2).trans h.asq

private theorem radius {u : ℝ} (hu : u^2 ≤ 2/3) :
    4/7 ≤ r u ∧ r u ≤ 1 ∧ r u ^ 2 = 1-u^2 := by
  have hr : r u ^ 2 = 1-u^2 := rimRadius_sq (by linarith)
  have h0 : 0 ≤ r u := Real.sqrt_nonneg _
  exact ⟨by nlinarith,by nlinarith [sq_nonneg u],hr⟩
private theorem radB {u : ℝ} (hu : u^2 ≤ 1/3) : 4/5 ≤ r u := by
  obtain ⟨ha,_,hb⟩ := radius (show u^2 ≤ 2/3 by linarith)
  nlinarith

private theorem K_id {u v : ℝ} (hu : u^2 ≤ 2/3) (hv : v^2 ≤ 1/3) :
    (K u v - (u+v)) * (r u * r v) = (u+v)*(1-u*v) := by
  obtain ⟨hU,_,hU'⟩ := radius hu
  obtain ⟨hV,_,hV'⟩ := radius (show v^2 ≤ 2/3 by linarith)
  have h1 : 0 < r u := by linarith
  have h2 : 0 < r v := by linarith
  unfold K
  field_simp
  linear_combination v*hU' + u*hV'

private theorem rprod {u v : ℝ} (hu : u^2 ≤ 2/3) (hv : v^2 ≤ 1/3) :
    (r u*r v)^2 = (1-u*v)^2 - (u-v)^2 := by
  rw [mul_pow,(radius hu).2.2,(radius (show v^2 ≤ 2/3 by linarith)).2.2]
  ring

private theorem Box.quad (h : Box a b c d x) : 8/9 ≤ c^2 + d^2 + (2/3)*(c*d) := by
  have hh : r d*r c ≤ 1/3+d*c := sub_le_iff_le_add.mp h.hh
  have hp : 0 ≤ r d*r c := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have he := pow_le_pow_left₀ hp hh 2
  rw [rprod h.dsq h.csq] at he
  linarith
private theorem Box.half (h : Box a b c d x) : 1/2 ≤ d := by
  have hd : c < d := h.cb.trans h.bd
  nlinarith only [h.quad,hd,h.c0,h.d0]

private theorem rpos {u : ℝ} (hu : u^2 ≤ 2/3) : 0 < r u :=
  lt_of_lt_of_le (by norm_num) (radius hu).1
private theorem Box.low (h : Box a b c d x) : 9/4 ≤ K d c := by
  have h0 := h.c0
  have hd := h.d0
  have hp : d*c ≤ 1/3 := by nlinarith only [hd,h.cb,h.pp]
  have hr := mul_pos (rpos h.dsq) (rpos (show c^2 ≤ 2/3 by linarith [h.csq]))
  have hh : r d*r c ≤ 1/3+d*c := sub_le_iff_le_add.mp h.hh
  have hi : 9/4*(1/3+d*c) ≤ (4/3)*(d+c) := by
    have hsq := mul_nonneg (show 0 ≤ d*c by positivity) (sub_nonneg.mpr hp)
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [h.quad,hsq,hp]
  have hn : d+c ≤ 9/4 := by nlinarith [h.dsq,h.csq]
  apply le_of_mul_le_mul_right _ hr
  have he := K_id h.dsq h.csq
  linarith only [he,hi,mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hn)]

private theorem Box.gap (h : Box a b c d x) :
    b*d - H d c ≤ (d-c)^2 - 4*d*x := by
  have hd := h.d0
  have hp : d*c ≤ 1/3 := by nlinarith only [hd,h.cb,h.pp]
  have hr : 1/3 ≤ r d * r c := by
    have hu := (radius h.dsq).1
    have hv := radB h.csq
    nlinarith
  have hs := rprod h.dsq h.csq
  have hcc : 0 ≤ 1-d*c-r d*r c := by nlinarith [sq_nonneg (d-c)]
  have hk : 1-d*c-r d*r c ≤ (d-c)^2 := by
    nlinarith only [hs,mul_nonneg hcc (show 0 ≤ r d*r c-d*c by linarith)]
  unfold H
  linarith only [hk,h.pp,congrArg (fun z => d*z) h.bc]

private theorem rmono {u v : ℝ} (hv : 0 < v) (h : v ≤ u) : r u ≤ r v := by
  exact Real.sqrt_le_sqrt (by nlinarith)

private theorem unit_dot {u v : ℝ} (hu : u^2 ≤ 2/3) (hv : v^2 ≤ 1/3) :
    r u*r v ≤ 1-u*v := by
  have h1 := (radius hu).2.2
  have h2 := (radius (show v^2 ≤ 2/3 by linarith)).2.2
  nlinarith only [h1,h2,sq_nonneg (u-v),sq_nonneg (r u-r v)]

private theorem spread {p q u v : ℝ}
    (hp : u ≤ p) (hq : v ≤ q) (h : p ≤ q) (hu : 0 < u) (hv : 0 < v)
    (he : v^2-u^2 = q^2-p^2) : (q-p)*q ≤ (v-u)*v := by
  have hl : q-p ≤ v-u := by
    apply le_of_mul_le_mul_right _ (show 0 < v+u by linarith)
    linarith only [he,mul_le_mul_of_nonneg_left (add_le_add hq hp) (sub_nonneg.mpr h)]
  have h2 := pow_le_pow_left₀ (sub_nonneg.mpr h) hl 2
  linarith only [he,h2]

private theorem Box.delta (h : Box a b c d x) :
    2*x*K d c ≤ H d c - H a b := by
  have hc : c^2 ≤ 2/3 := by linarith [h.csq]
  have hb : b^2 ≤ 2/3 := by linarith [h.bsq]
  have huv := mul_pos (rpos h.dsq) (rpos hc)
  have hp : 1-a*b ≤ 1-d*c := by
    linarith only [mul_le_mul h.da.le h.cb.le h.c0.le h.a0.le]
  have hs := spread (unit_dot h.asq h.bsq) (unit_dot h.dsq h.csq)
    hp (mul_pos (rpos h.asq) (rpos hb)) huv (by
      rw [rprod h.dsq h.csq,rprod h.asq h.bsq,h.ad,h.bc];ring)
  have hq : 0 ≤ 1-d*c + r d*r c := by linarith [unit_dot h.dsq h.csq]
  have hm : 2*x*(d+c) ≤ a*b-d*c := by
    rw [h.ad,h.bc]
    nlinarith [sq_nonneg x]
  apply le_of_mul_le_mul_right _ huv
  unfold H
  linarith only [hs,mul_le_mul_of_nonneg_right hm hq,
    congrArg (fun z => 2*x*z) (K_id h.dsq h.csq)]

private theorem ratio {u v : ℝ} (hv : 0 < v) (hvu : v ≤ u)
    (hu : u^2 ≤ 2/3) (hv' : v^2 ≤ 2/3) :
    (u/r u - v/r v) * r u ^ 3 ≤ u-v := by
  have hr := rmono hv hvu
  have h1 := rpos hu
  have h2 := rpos hv'
  have hs := (radius hu).2.2
  have he : r u*r v ≤ 1-u*v := by
    nlinarith only [hs,(radius hv').2.2,sq_nonneg (u-v),sq_nonneg (r u-r v)]
  have hb := mul_le_mul hvu hr h1.le (hv.le.trans hvu)
  have hm := mul_nonneg (sub_nonneg.mpr hvu)
    (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hb (hv.le.trans hvu)))
  have hn := mul_le_mul_of_nonneg_left he (mul_pos hv h1).le
  field_simp
  linarith only [hm,hn,congrArg (fun z => (v*r u-(u-v)*r v)*z) hs]

private theorem piece {u v a b C : ℝ} (hv : 0 < v) (hvu : v ≤ u)
    (hu : u^2 ≤ 2/3) (hv' : v^2 ≤ 2/3) (hC : 1 ≤ C * r u ^ 3)
    (ha : 0 ≤ a) (hab : a ≤ b) (ha' : a ≤ 1) (hc : 0 ≤ C) :
    (u/r u)*a - (v/r v)*b ≤ (u-v)*C := by
  have h0 : 0 ≤ u-v := sub_nonneg.mpr hvu
  have hb : u/r u - v/r v ≤ (u-v)*C := by
    apply le_of_mul_le_mul_right _ (pow_pos (rpos hu) 3)
    linarith only [ratio hv hvu hu hv',mul_le_mul_of_nonneg_left hC h0]
  have h1 := mul_le_mul_of_nonneg_right hb ha
  have h2 := mul_le_mul_of_nonneg_left hab (div_nonneg hv.le (rpos hv').le)
  linarith only [h1,h2,mul_le_mul_of_nonneg_left ha' (mul_nonneg h0 hc)]

private theorem Box.kdiff (h : Box a b c d x) : K a b - K d c ≤ 20*x := by
  have hc : c^2 ≤ 2/3 := by linarith [h.csq]
  have hb : b^2 ≤ 2/3 := by linarith [h.bsq]
  have h1 : 1 ≤ (343/64) * r a ^ 3 := by
    linarith only [pow_le_pow_left₀ (by norm_num) (radius h.asq).1 3]
  have h2 : 1 ≤ (125/64) * r b ^ 3 := by
    linarith only [pow_le_pow_left₀ (by norm_num) (radB h.bsq) 3]
  have u := piece h.d0 h.da.le h.asq h.dsq h1 (rpos hb).le
    (rmono h.c0 h.cb.le) (radius hb).2.1 (by norm_num)
  have v := piece h.c0 h.cb.le hb hc h2 (rpos h.asq).le
    (rmono h.d0 h.da.le) (radius h.asq).2.1 (by norm_num)
  unfold K
  linarith only [u,v,h.ad,h.bc,h.pos]

private theorem mix {δ x u v : ℝ} (hx : 0 < x) (hd : 2*x ≤ δ)
    (hu : 0 < u) (hle : v ≤ 1/3) (hvu : v = u+2*δ*x)
    (hneg : 4*((δ-2*x)*v^2 - (δ+2*x)*u^2) < 0) :
    δ^2 < v ∧ -(16/3)*x*(v-δ^2) ≤ 4*((δ-2*x)*v^2 - (δ+2*x)*u^2) := by
  have hδ : 0 < δ := by linarith
  have he : 4*((δ-2*x)*v^2 - (δ+2*x)*u^2) =
      16*x*(u*(δ^2-v) + δ^2*x*(δ-2*x)) := by rw [hvu];ring
  have hr := mul_nonneg (mul_nonneg (sq_nonneg δ) hx.le) (sub_nonneg.mpr hd)
  have hh : δ^2 < v := by
    by_contra! hv
    have hs := add_nonneg (mul_nonneg hu.le (sub_nonneg.mpr hv)) hr
    exact hneg.not_ge (he.symm ▸ mul_nonneg (show 0 ≤ 16*x by positivity) hs)
  refine ⟨hh,?_⟩
  have hb : u ≤ 1/3 := by linarith [mul_pos hδ hx]
  have hg := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hh.le)
  have hc : -(1/3)*(v-δ^2) ≤ u*(δ^2-v) + δ^2*x*(δ-2*x) := by linarith
  linarith only [he,mul_le_mul_of_nonneg_left hc hx.le]

private theorem p_cost (h : Box a b c d x) {z} (hz : 0 ≤ z)
    (hn : 4*((d-b)*tr z (b*d)^2 - (a-c)*tr z (a*c)^2) < 0) :
    2*x ≤ tr z (H d c) ∧
      -(16/3)*x*tr z (H d c) ≤ 4*((d-b)*tr z (b*d)^2 - (a-c)*tr z (a*c)^2) := by
  have hv : 0 < a*c-z := by
    by_contra! hle
    have he : tr z (a*c) = 0 := max_eq_left hle
    rw [he] at hn
    nlinarith only [hn,mul_nonneg (sub_nonneg.mpr h.bd.le) (sq_nonneg (tr z (b*d)))]
  have he : b*d-z = (a*c-z)+2*(d-c)*x := by rw [h.ad,h.bc];ring
  have hdc := h.cb.trans h.bd
  have hw : 0 < b*d-z := by linarith only [he,hv,mul_pos (sub_pos.mpr hdc) h.pos]
  have h1 : tr z (a*c) = a*c-z := max_eq_right hv.le
  have h2 : tr z (b*d) = b*d-z := max_eq_right hw.le
  have h3 : d-b = (d-c)-2*x := by linarith [h.bc]
  have h4 : a-c = (d-c)+2*x := by linarith [h.ad]
  rw [h1,h2,h3,h4] at hn ⊢
  obtain ⟨hv',hp⟩ := mix h.pos (show 2*x ≤ d-c by linarith [h.bc,h.bd])
    hv (by linarith [h.pp] : b*d-z ≤ 1/3) he hn
  have H0 : H d c-z ≤ tr z (H d c) := le_max_right _ _
  have H1 : 2*x ≤ 4*d*x := by linarith [mul_le_mul_of_nonneg_right h.half h.pos.le]
  have H2 : b*d-z-(d-c)^2 ≤ tr z (H d c) := by linarith only [H0,h.gap,H1,h.pos]
  refine ⟨by linarith only [H1,h.gap,H0,hv'],?_⟩
  exact (mul_le_mul_of_nonpos_left H2 (show -(16/3)*x ≤ 0 by linarith [h.pos])).trans hp

private theorem h_cost (h : Box a b c d x) {z} (hz : 0 ≤ z) :
    0 ≤ 2*(K d c*tr z (H d c)^2 - K a b*tr z (H a b)^2) ∧
    (2*x ≤ tr z (H d c) → (16/3)*x*tr z (H d c) ≤
      2*(K d c*tr z (H d c)^2 - K a b*tr z (H a b)^2)) := by
  have hk : 0 < K d c := by linarith [h.low]
  have ht : 0 ≤ tr z (H d c) := le_max_left _ _
  have hgoal : 0 ≤ (16/3)*x*tr z (H d c) :=
    mul_nonneg (by have := h.pos; positivity) ht
  by_cases he : H a b ≤ z
  · have h0 : tr z (H a b) = 0 := max_eq_left (sub_nonpos.mpr he)
    rw [h0]
    constructor
    · nlinarith only [mul_nonneg hk.le (sq_nonneg (tr z (H d c)))]
    intro hh
    have h3 : (8/3)*x ≤ K d c*tr z (H d c) := by
      linarith only [h.pos,mul_le_mul h.low hh (by linarith [h.pos]) hk.le]
    linarith only [mul_le_mul_of_nonneg_right h3 ht]
  have hu : 0 < H a b-z := sub_pos.mpr (lt_of_not_ge he)
  have hv : 0 < H d c-z := by linarith only [hu,h.delta,mul_pos h.pos hk]
  rw [show tr z (H d c) = H d c-z from max_eq_right hv.le] at hgoal ⊢
  rw [show tr z (H a b) = H a b-z from max_eq_right hu.le]
  suffices h' : (16/3)*x*(H d c-z) ≤
      2*(K d c*(H d c-z)^2 - K a b*(H a b-z)^2) from ⟨hgoal.trans h',fun _ => h'⟩
  let u := H a b-z
  let v := H d c-z
  have hΔ : 2*x*K d c ≤ v-u := by unfold u v;linarith only [h.delta]
  have hvu : u ≤ v := by linarith only [hΔ,mul_pos h.pos hk]
  have hv3 : v ≤ 1/3 := by unfold v;linarith [h.hh]
  have hy : 2*x*K d c*v ≤ v^2-u^2 := by
    linarith only [mul_le_mul_of_nonneg_right hΔ hv.le,mul_le_mul_of_nonneg_left hvu hu.le]
  have hc : 4/3 ≤ K d c ^ 2 - 10*v := by
    nlinarith only [h.low,hv3]
  have hq := mul_le_mul_of_nonneg_right h.kdiff (sq_nonneg u)
  have hl := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le hvu 2) h.pos.le
  have hf := mul_le_mul_of_nonneg_left hc (mul_pos h.pos hv).le
  change (16/3)*x*v ≤ 2*(K d c*v^2 - K a b*u^2)
  linarith only [hq,hl,hf,mul_le_mul_of_nonneg_left hy hk.le]

private theorem pay (h : Box a b c d x) {z} (hz : 0 ≤ z) :
    0 ≤ D (fun t => tr z t ^ 2) a b c d x := by
  have chk {u v : ℝ} (hu : 0 < u) (huv : u < v) :
      0 ≤ 4*v*tr z (w v)^2 - 4*u*tr z (w u)^2 := by
    have hm : tr z (w u) ≤ tr z (w v) :=
      max_le_max le_rfl (by unfold w; nlinarith)
    exact sub_nonneg.mpr (mul_le_mul (by linarith)
      (pow_le_pow_left₀ (le_max_left _ _) hm 2) (sq_nonneg _) (by linarith))
  have ha := chk h.d0 h.da
  have hb := chk h.c0 h.cb
  have hzL {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : tr z (L u v) = 0 := by
    apply max_eq_left
    unfold L
    linarith [mul_pos hu hv,mul_nonneg (show 0 ≤ r u from Real.sqrt_nonneg _)
      (show 0 ≤ r v from Real.sqrt_nonneg _)]
  have hn := mul_nonneg (show 0 ≤ 8*x by linarith [h.pos])
    (add_nonneg (sq_nonneg (tr z (-(a*d)))) (sq_nonneg (tr z (-(b*c)))))
  simp only [D]
  rw [hzL h.a0 h.b0,hzL h.d0 h.c0]
  obtain ⟨hh₀,hh₁⟩ := h_cost h hz
  rcases le_or_gt 0 (4*((d-b)*tr z (b*d)^2 - (a-c)*tr z (a*c)^2)) with hp|hp
  · linarith only [ha,hb,hh₀,hp,hn]
  · obtain ⟨hu,hv⟩ := p_cost h hz hp
    linarith only [ha,hb,hh₁ hu,hv,hn]

end

end M822

theorem verifiedM822 (hM821 : M821) : M822 := by
  intro A B x h z hz
  change 0 ≤ deriv (fun u => Energy (dot (fun t => M822.tr z t ^ 3 / 3)) (movingFour A B u u)) x
  rw [(M822.D_formula (M822.cubic z) h).deriv]
  exact M822.pay (M822.box h) hz

end Sphere.Proofs
