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
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace

namespace M823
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
private theorem rmono {u v : ℝ} (hv : 0 < v) (h : v ≤ u) : r u ≤ r v := by
  exact Real.sqrt_le_sqrt (by nlinarith)

private theorem unit_dot {u v : ℝ} (hu : u^2 ≤ 2/3) (hv : v^2 ≤ 1/3) :
    r u*r v ≤ 1-u*v := by
  have h1 := (radius hu).2.2
  have h2 := (radius (show v^2 ≤ 2/3 by linarith)).2.2
  nlinarith only [h1,h2,sq_nonneg (u-v),sq_nonneg (r u-r v)]


private theorem J_fact {u v} (hru : 0 < r u) (hrv : 0 < r v) : J u v = (u/r u - v/r v)*(r v-r u) := by
  by_cases hu : r u = 0
  · exfalso
    exact (hru.ne' hu)
  by_cases hv : r v = 0
  · exfalso
    exact (hrv.ne' hv)
  unfold J
  field_simp
  ring

private theorem J_box {u v : ℝ} (hu : u^2 ≤ 2/3) (hv : v^2 ≤ 1/3)
    (h : v < u) (hp : 0 < v) : 0 ≤ J u v ∧ J u v ≤ (3/2)*(u-v) := by
  have hv' : v^2 ≤ 2/3 := by linarith
  have hu0 := hp.trans h
  have hru := rpos hu
  have hrv := rpos hv'
  have hb := rmono hp h.le
  have hr : r v - r u ≤ u-v := by
    have h1 : u ≤ r v := by nlinarith [(radius hv').2.2]
    have h2 : v ≤ r u := by nlinarith [(radius hu).2.2]
    apply le_of_mul_le_mul_right _ (show 0 < r v + r u by positivity)
    linarith only [(radius hv').2.2,(radius hu).2.2,
      mul_le_mul_of_nonneg_left (add_le_add h1 h2) (sub_nonneg.mpr h.le)]
  have hl : v / r v ≤ u / r u :=
    (div_le_div_iff₀ hrv hru).mpr (mul_le_mul h.le hb hru.le hu0.le)
  have ht : u/r u ≤ 3/2 := by
    rw [div_le_iff₀ hru]
    nlinarith [(radius hu).1]
  rw [J_fact hru hrv]
  have hh := sub_nonneg.mpr hb
  exact ⟨mul_nonneg (sub_nonneg.mpr hl) hh,
    mul_le_mul (by linarith [div_pos hp hrv]) hr hh (by norm_num)⟩

private theorem J_id {u v} (hu : u^2 ≤ 2/3) (hv : v^2 ≤ 1/3) :
    J u v * (r u*r v) = (u+v)*(1-u*v-r u*r v) := by
  have he := K_id hu hv
  unfold K at he
  unfold J
  linarith only [he]

private theorem Box.rise (h : Box a b c d x) : 0 ≤ L a b - L d c ∧
    L a b - L d c ≤ 2*x*J a b ∧ J d c ≤ J a b := by
  have hc : c^2 ≤ 2/3 := by linarith [h.csq]
  have hb : b^2 ≤ 2/3 := by linarith [h.bsq]
  have ha := mul_pos (rpos h.asq) (rpos hb)
  have hd := mul_pos (rpos h.dsq) (rpos hc)
  have hp : 1-a*b ≤ 1-d*c := by
    linarith only [mul_le_mul h.da.le h.cb.le h.c0.le h.a0.le]
  have hU := unit_dot h.asq h.bsq
  have hV := unit_dot h.dsq h.csq
  have hr : r a*r b ≤ r d*r c :=
    mul_le_mul (rmono h.d0 h.da.le) (rmono h.c0 h.cb.le) (rpos hb).le (rpos h.dsq).le
  have he : (r d*r c)^2 - (r a*r b)^2 = (1-d*c)^2 - (1-a*b)^2 := by
    rw [rprod h.dsq h.csq,rprod h.asq h.bsq,h.ad,h.bc];ring
  have ht : (1-d*c)-(1-a*b) ≤ r d*r c-r a*r b := by
    apply le_of_mul_le_mul_right _ (show 0 < r d*r c+r a*r b by positivity)
    linarith only [he,mul_le_mul_of_nonneg_left (add_le_add hV hU) (sub_nonneg.mpr hp)]
  have h0 : 0 ≤ L a b-L d c := by unfold L;linarith only [ht]
  refine ⟨h0,?_,?_⟩
  · have hq := pow_le_pow_left₀ (sub_nonneg.mpr hp) ht 2
    have hm : a*b-d*c ≤ 2*x*(a+b) := by rw [h.ad,h.bc];nlinarith [sq_nonneg x]
    apply le_of_mul_le_mul_right _ ha
    unfold L
    linarith only [he,hq,congrArg (fun z => 2*x*z) (J_id h.asq h.bsq),
      mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hU)]
  · have hJ := (J_box h.dsq h.csq (h.cb.trans h.bd) h.c0).1
    apply le_of_mul_le_mul_right _ ha
    refine (mul_le_mul_of_nonneg_left hr hJ).trans ?_
    rw [J_id h.dsq h.csq,J_id h.asq h.bsq]
    exact mul_le_mul (add_le_add h.da.le h.cb.le) (by unfold L at h0;linarith only [h0])
      (sub_nonneg.mpr hV) (add_pos h.a0 h.b0).le

private def negtr (z t : ℝ) := max 0 (z-t)

private theorem Box.lowerL (h : Box a b c d x) (z : ℝ) :
    -9*x*(d-c)^2 ≤
      2*(J a b*negtr z (L a b) - J d c*negtr z (L d c)) := by
  obtain ⟨hL,hL',hJ⟩ := h.rise
  obtain ⟨h0,hb⟩ := J_box h.asq h.bsq (h.bd.trans h.da) h.b0
  have hs : negtr z (L d c) ≤ negtr z (L a b)+(L a b-L d c) := by
    apply max_le
    · exact add_nonneg (le_max_left _ _) hL
    · linarith only [show z-L a b ≤ negtr z (L a b) from le_max_right _ _]
  have hg := mul_le_mul_of_nonneg_left hs h0
  have ht := mul_le_mul_of_nonneg_right hJ (show 0 ≤ negtr z (L d c) from le_max_left _ _)
  have hj : J a b ≤ (3/2)*(d-c) := by linarith [h.ad,h.bc]
  have hv := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hj 2) h.pos.le
  linarith only [hg,ht,hv,mul_le_mul_of_nonneg_left hL' h0]

private theorem Box.lowerA (h : Box a b c d x) (z : ℝ) :
    -8*x*(1+a*d) ≤ 4*a*negtr z (w a) - 4*d*negtr z (w d) +
      8*x*negtr z (-(a*d)) := by
  have h1 : 0 ≤ negtr z (w a) := le_max_left _ _
  have h2 : 0 ≤ negtr z (-(a*d)) := le_max_left _ _
  have h3 : 0 ≤ 4*a*negtr z (w a) := mul_nonneg (by linarith [h.a0]) h1
  have h4 : 0 ≤ 8*x*negtr z (-(a*d)) := mul_nonneg (by linarith [h.pos]) h2
  by_cases hz : z ≤ w d
  · rw [show negtr z (w d) = 0 from max_eq_left (sub_nonpos.mpr hz)]
    have hf := mul_nonneg h.pos.le (add_nonneg zero_le_one (mul_pos h.a0 h.d0).le)
    linarith only [h3,h4,hf]
  have hw : negtr z (w d) = z-w d := max_eq_right (sub_nonneg.mpr (not_le.mp hz).le)
  have hd : negtr z (w d) ≤ negtr z (w a) + 4*x*(a+d) := by
    rw [hw]
    have hu := (show z-w a ≤ negtr z (w a) from le_max_right _ _)
    have he : w a-w d = 4*x*(a+d) := by unfold w;rw [h.ad];ring
    linarith only [hu,he]
  have hn : negtr z (w d) + (2*d^2-1+a*d) ≤ negtr z (-(a*d)) := by
    rw [hw,w]
    linarith only [show z- -(a*d) ≤ negtr z (-(a*d)) from le_max_right _ _]
  have hb : 0 ≤ d-2*x := by linarith [h.bc,h.c0,h.bd]
  have ha : 0 ≤ (a-(d-2*x))*negtr z (w a) :=
    mul_nonneg (by linarith [h.da,h.pos]) h1
  have hu := mul_le_mul_of_nonneg_left hd hb
  have hv := mul_le_mul_of_nonneg_left hn h.pos.le
  linarith only [ha,hu,hv,mul_nonneg (sq_nonneg x) (add_pos h.a0 h.d0).le]

private theorem Box.lowerB (h : Box a b c d x) (z : ℝ) :
    -8*x*(b+c)^2 ≤ 4*b*negtr z (w b) - 4*c*negtr z (w c) +
      8*x*negtr z (-(b*c)) := by
  have hw : negtr z (w c) ≤ negtr z (w b) + 4*x*(b+c) := by
    apply max_le
    · exact add_nonneg (le_max_left _ _) (mul_nonneg (by linarith [h.pos]) (add_pos h.b0 h.c0).le)
    · have he : w b-w c = 4*x*(b+c) := by unfold w;rw [h.bc];ring
      linarith only [show z-w b ≤ negtr z (w b) from le_max_right _ _,he]
  have ha := mul_nonneg (sub_nonneg.mpr h.cb.le)
    (show 0 ≤ negtr z (w b) from le_max_left _ _)
  have hb := mul_nonneg h.pos.le (show 0 ≤ negtr z (-(b*c)) from le_max_left _ _)
  have hc := mul_nonneg h.pos.le (mul_nonneg (sub_nonneg.mpr h.cb.le) (add_pos h.b0 h.c0).le)
  linarith only [ha,hb,hc,mul_le_mul_of_nonneg_left hw h.c0.le]

private theorem Hpos {u v} (hu : u^2 ≤ 2/3) (hv : v^2 ≤ 1/3) : 0 ≤ H u v := by
  have hr := mul_pos (rpos hu) (rpos (show v^2 ≤ 2/3 by linarith))
  unfold H
  nlinarith only [hr,hu,hv,rprod hu hv]
private theorem whole {u v} (hu : u^2 ≤ 2/3) (hv : v^2 ≤ 1/3) (z : ℝ) :
    K u v * (H u v-z) - J u v * (L u v-z) = 2*(u+v)*(1-2*u*v-z) := by
  have hh := K_id hu hv
  unfold K at hh
  unfold K J H L
  linarith only [hh]

private theorem Box.total (h : Box a b c d x) (z : ℝ) :
    0 ≤ D (tr z) a b c d x - D (negtr z) a b c d x -
      (8*x*(1+a*d) + 8*x*(b+c)^2 + 9*x*(d-c)^2) := by
  have he (t) : tr z t = (t-z) + negtr z t := by
    unfold tr negtr
    rcases le_total t z with h0|h0
    · rw [max_eq_left (by linarith : t-z ≤ 0),max_eq_right (by linarith : 0 ≤ z-t)];ring
    · rw [max_eq_right (by linarith : 0 ≤ t-z),max_eq_left (by linarith : z-t ≤ 0)];ring
  have eq : D (tr z) a b c d x - D (negtr z) a b c d x =
      4*a*(w a-z) - 4*d*(w d-z) + (4*b*(w b-z)-4*c*(w c-z)) +
      4*(d+c)*(1-2*d*c-z) - 4*(a+b)*(1-2*a*b-z) +
      4*((d-b)*(b*d-z)-(a-c)*(a*c-z)) + 8*x*(-(a*d)-z + (-(b*c)-z)) := by
    simp only [D,he]
    linear_combination 2*whole h.dsq h.csq z - 2*whole h.asq h.bsq z
  rw [eq]
  unfold w
  have hd := (sub_pos.mpr (h.cb.trans h.bd))
  have hp := h.pos
  have hs := h.quad
  have ht : 0 ≤ 56*d^2+32*c^2+32*d*c-40-9*(d-c)^2 := by
    linarith only [hs,sq_nonneg (d-c),mul_nonneg h.c0.le hd.le]
  have g := mul_nonneg hp.le ht
  have g1 := mul_nonneg (sq_nonneg x) h.c0.le
  have g2 := mul_nonneg (sq_nonneg x) h.d0.le
  have g3 := pow_nonneg hp.le 3
  rw [h.ad,h.bc]
  linarith only [g,g1,g2,g3]

private theorem positive (h : Box a b c d x) {z : ℝ} (hz : z ≤ 0) :
    0 ≤ D (tr z) a b c d x := by
  have hh := h.total z
  have hn {u} (hu : 0 ≤ u) : negtr z u = 0 := max_eq_left (by linarith)
  have hs := h.lowerL z
  have ha := h.lowerA z
  have hb := h.lowerB z
  unfold D at hh ⊢
  rw [hn (Hpos h.asq h.bsq),hn (Hpos h.dsq h.csq),hn (mul_pos h.b0 h.d0).le,
    hn (mul_pos h.a0 h.c0).le] at hh
  linarith only [hh,hs,ha,hb]

private theorem dz (z t : ℝ) :
    HasDerivAt (fun y => tr y t ^ 2) (-2*tr z t) z := by
  have hd := (hinge (t-z) 0).comp z ((hasDerivAt_id' z).const_sub t)
  convert hd using 1 <;> try rfl
  unfold tr
  norm_num

private theorem dif (a b c d x z : ℝ) :
    HasDerivAt (fun y => D (fun t => tr y t ^ 2) a b c d x) (-2*D (tr z) a b c d x) z := by
  have A := ((dz z (w a)).const_mul (4*a)).sub ((dz z (w d)).const_mul (4*d))
  have B := ((dz z (w b)).const_mul (4*b)).sub ((dz z (w c)).const_mul (4*c))
  have S := (((dz z (H d c)).const_mul (K d c)).sub ((dz z (H a b)).const_mul (K a b))).const_mul 2
  have T := (((dz z (L a b)).const_mul (J a b)).sub ((dz z (L d c)).const_mul (J d c))).const_mul 2
  have P := (((dz z (b*d)).const_mul (d-b)).sub ((dz z (a*c)).const_mul (a-c))).const_mul 4
  have N := ((dz z (-(a*d))).add (dz z (-(b*c)))).const_mul (8*x)
  convert (((((A.add B).add S).add T).add P).add N) using 1 <;> try rfl
  unfold D
  ring

private theorem cmp (h : Box a b c d x) {z : ℝ} (hz : z ≤ 0) :
    D (fun t => tr 0 t ^ 2) a b c d x ≤ D (fun t => tr z t ^ 2) a b c d x := by
  let g := fun y => D (fun t => tr y t ^ 2) a b c d x
  have hm : AntitoneOn g (Set.Iic 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic _)
      (fun t _ => (dif a b c d x t).continuousAt.continuousWithinAt)
      (f' := fun y => -2*D (tr y) a b c d x)
      (fun t _ => (dif a b c d x t).hasDerivWithinAt) ?_
    intro t ht
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (positive h (interior_subset ht))
  exact hm (Set.mem_Iic.mpr hz) (Set.mem_Iic.mpr le_rfl) hz

private theorem tail {A B u} (h : centerRange A B u) (z) :
    tailDerivative A B u z = D (fun t => tr z t ^ 2) (A+u) (B+u) (B-u) (A-u) u :=
  (D_formula (cubic z) h).deriv

end

end M823

theorem verifiedM823 (hM821 : M821) (hM822 : M822) : M823 := by
  intro A B x h z hz
  have hh := hM822 A B x h 0 le_rfl
  rw [M823.tail h] at hh ⊢
  exact hh.trans (M823.cmp (M823.box h) hz)

end Sphere.Proofs
