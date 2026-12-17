import SphereTasks.Part4
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp

namespace Sphere.Proofs
open Sphere.Tasks

open scoped RealInnerProductSpace
namespace M424Work

private lemma orbit_inj {z a : ℝ} (hz : z^2 < 1) {i j : ℕ} (hi : i < 4) (hj : j < 4)
    (e : polar z (i*(Real.pi/2)+a) = polar z (j*(Real.pi/2)+a)) : i = j := by
  let u := i*(Real.pi/2)+a
  let v := j*(Real.pi/2)+a
  have h₁ : Real.sqrt (1-z^2)*Real.cos u = Real.sqrt (1-z^2)*Real.cos v :=
    congrArg (fun x : E => x 0) e
  have h₂ : Real.sqrt (1-z^2)*Real.sin u = Real.sqrt (1-z^2)*Real.sin v :=
    congrArg (fun x : E => x 1) e
  have hp := (Real.sqrt_pos.mpr (sub_pos.mpr hz)).ne'
  have he : Real.cos (u-v) = 1 := by
    rw [Real.cos_sub,mul_left_cancel₀ hp h₁,mul_left_cancel₀ hp h₂]
    nlinarith only [Real.sin_sq_add_cos_sq v]
  have hi' : (i:ℝ) < 4 := by exact_mod_cast hi
  have hj' : (j:ℝ) < 4 := by exact_mod_cast hj
  have h : u - v = 0 := by
    apply (Real.cos_eq_one_iff_of_lt_of_lt _ _).mp he
    · unfold u v
      linarith [mul_lt_mul_of_pos_right hj' Real.pi_pos,show 0 ≤ (i:ℝ)*Real.pi by positivity]
    · unfold u v
      linarith [mul_lt_mul_of_pos_right hi' Real.pi_pos,show 0 ≤ (j:ℝ)*Real.pi by positivity]
  have he' : (i:ℝ) * (Real.pi/2) = j * (Real.pi/2) := add_right_cancel (sub_eq_zero.mp h)
  exact_mod_cast mul_right_cancel₀ (show Real.pi/2 ≠ 0 by positivity) he'

private lemma unit {h : ℝ} (hl : 0 ≤ h) (hu : h ≤ 1) : UnitPoints (antiprism h) := by
  have pp (z a : ℝ) (hz : z^2 = h) : ‖polar z a‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [←real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply,Fin.sum_univ_three,RCLike.inner_apply,conj_trivial]
    let r := Real.sqrt (1-z^2)
    change r*Real.cos a*(r*Real.cos a) + r*Real.sin a*(r*Real.sin a) + z*z = _
    have hs : r^2 = 1-z^2 := Real.sq_sqrt (by linarith)
    linear_combination r^2 * Real.sin_sq_add_cos_sq a + hs
  intro i
  unfold antiprism
  split_ifs <;> apply pp <;> simp [Real.sq_sqrt hl]

private lemma configuration {h : ℝ} (hl : 0 < h) (hu : h < 1) :
    Configuration (antiprism h) := by
  refine ⟨?_,unit hl.le hu.le⟩
  intro i j e
  have hp : 0 < Real.sqrt h := Real.sqrt_pos.mpr hl
  have he := congrArg (fun x : E => x 2) e
  unfold antiprism at e he
  split_ifs at e he with hi hj
  · apply Fin.ext
    apply orbit_inj (z := Real.sqrt h) (a := 0) (by rw [Real.sq_sqrt hl.le];exact hu) hi hj
    simpa using e
  · change Real.sqrt h = -Real.sqrt h at he
    linarith
  · change -Real.sqrt h = Real.sqrt h at he
    linarith
  · have h' : i.val-4 = j.val-4 := orbit_inj (z := -Real.sqrt h) (a := Real.pi/4)
      (by rw [neg_sq,Real.sq_sqrt hl.le]; exact hu) (by omega) (by omega) e
    omega

private lemma twice (Z : Points 8) (f : ℝ → ℝ) :
    2 * Energy (dot f) Z = ∑ i, ∑ j, if i = j then 0 else f ⟪Z i,Z j⟫ := by
  let g := fun i j : Fin 8 => if i < j then f ⟪Z i,Z j⟫ else 0
  have e : Energy (dot f) Z = ∑ i, ∑ j, g i j := by
    simp only [Energy,dot,Finset.sum_filter,g]
  have rev : Energy (dot f) Z = ∑ i, ∑ j, g j i := by rw [e,Finset.sum_comm]
  rw [two_mul]
  conv_lhs => lhs; rw [e]
  conv_lhs => rhs; rw [rev]
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | rfl | h
  · simp [g,h,h.not_gt,h.ne]
  · simp [g]
  · simp [g,h,h.not_gt,h.ne',real_inner_comm (Z i) (Z j)]

private lemma moment3 {X : Points 8} (hx : UnitPoints X) :
    2 * moment X 3 = cubeNorm X - 8 := by
  rw [moment,twice]
  have eq (i j : Fin 8) :
      (if i = j then 0 else ⟪X i,X j⟫^3) = dGram X i j ^ 3 - if i = j then 1 else 0 := by
    by_cases h : i = j
    · subst j; simp [dGram,hx i]
    · simp [h,dGram]
  simp_rw [eq]
  simp [Finset.sum_sub_distrib,cubeNorm]

private noncomputable def T (X : Points 8) (a b c : Fin 3) :=
  ∑ i, X i a * X i b * X i c

private lemma cube (X : Points 8) :
    cubeNorm X = ∑ a, ∑ b, ∑ c, (T X a b c)^2 := by
  let u := fun (a b c : Fin 3) (i : Fin 8) => X i a * X i b * X i c
  have eq (i j : Fin 8) :
      dGram X i j ^ 3 = ∑ a, ∑ b, ∑ c, u a b c i * u a b c j := by
    simp only [dGram,PiLp.inner_apply,RCLike.inner_apply,conj_trivial,pow_succ,pow_zero,one_mul,
      Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    unfold u
    ring
  have move (g : Fin 8 → Fin 8 → Fin 3 → ℝ) :
      (∑ i, ∑ j, ∑ a, g i j a) = ∑ a, ∑ i, ∑ j, g i j a := by
    rw [Finset.sum_comm (s := Finset.univ (α := Fin 3))]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  unfold cubeNorm
  simp_rw [eq]
  rw [move]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [move]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [move]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [T,u,sq,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm


private lemma moments (hM416 : M416) {h : ℝ} (hl : sqMin ≤ h) (hu : h ≤ 1/3) :
    let Y := antiprism h
    moment Y 1 = -4 ∧ moment Y 3 = -4 ∧
      moment Y 4 = fourthRaw h ∧ shiftSum Y 4 = 36+fourthShift h := by
  intro Y
  have hy : UnitPoints Y := unit (le_trans (by unfold sqMin; positivity) hl) (by linarith)
  obtain ⟨hc,ht,_,he,hs⟩ := hM416.2.2.2 h hl hu
  refine ⟨?_,?_,he,hs⟩
  · have row (i : Fin 8) : (∑ j, if i = j then 0 else ⟪Y i,Y j⟫^1) = -1 := by
      have eq (j : Fin 8) : (if i = j then 0 else ⟪Y i,Y j⟫^1) =
          ⟪Y i,Y j⟫ - if i = j then 1 else 0 := by
        by_cases h : i = j
        · subst j; simp [hy i]
        · simp [h]
      change (∑ i, Y i) = 0 at hc
      simp_rw [eq]
      simp [Finset.sum_sub_distrib,←inner_sum,hc]
    have h := twice Y (fun t => t^1)
    simp only [row,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    norm_num only [Nat.cast_ofNat] at h
    unfold moment
    linarith only [h]
  · have hz : cubeNorm Y = 0 := by
      rw [cube]
      have hzero : ∀ a b c, T Y a b c = 0 := ht
      simp [hzero]
    linarith only [moment3 hy,hz]

private lemma expansion (X : Points 8) :
    shiftSum X 1 = shiftSum X 0 + moment X 1 ∧
    shiftSum X 2 = shiftSum X 0 + 2*moment X 1 + moment X 2 ∧
    shiftSum X 3 = shiftSum X 0 + 3*moment X 1 + 3*moment X 2 + moment X 3 ∧
    shiftSum X 4 = shiftSum X 0 + 4*moment X 1 + 6*moment X 2 + 4*moment X 3 + moment X 4 := by
  have e₂ (t : ℝ) : (1+t)^2 = 1+2*t+t^2 := by ring
  have e₃ (t : ℝ) : (1+t)^3 = 1+3*t+3*t^2+t^3 := by ring
  have e₄ (t : ℝ) : (1+t)^4 = 1+4*t+6*t^2+4*t^3+t^4 := by ring
  simp only [shiftSum,moment,Energy,dot,pow_zero,pow_one,e₂,e₃,e₄,
    Finset.sum_add_distrib,Finset.mul_sum,and_self]

private noncomputable def cost (a b c d e : ℝ) := fun t : ℝ =>
  a+b*(1+t)+c*(1+t)^2+d*(1+t)^3+e*(1+t)^4

private noncomputable def target (c d e h : ℝ) := 48*(c+3*d)*(h-1/3)^2 + e*fourthShift h
private noncomputable def slope (c d e h : ℝ) := e*fourthSlope h + 96*(c+3*d)*(h-1/3)

private lemma polynomial (a b c d e : ℝ) (X : Points 8) :
    Energy (dot (cost a b c d e)) X =
      a*shiftSum X 0 + b*shiftSum X 1 + c*shiftSum X 2 + d*shiftSum X 3 + e*shiftSum X 4 := by
  simp only [cost,shiftSum,Energy,dot,pow_zero,pow_one,Finset.sum_add_distrib,Finset.mul_sum,mul_one,mul_add]

private lemma values (hM416 : M416) (a b c d e : ℝ) {h : ℝ}
    (hl : sqMin ≤ h) (hu : h ≤ 1/3) :
    Energy (dot (cost a b c d e)) (antiprism h) =
      let z := shiftSum (antiprism h) 0
      a*z + b*(z-4) + c*(z-8+(68-z)/6) + d*(z-16+3*((68-z)/6)) + 36*e + target c d e h := by
  let Y := antiprism h
  obtain ⟨e₁,e₃,e₄,s₄⟩ := moments hM416 hl hu
  obtain ⟨f₁,f₂,f₃,f₄⟩ := expansion (antiprism h)
  rw [e₁,e₃,e₄,s₄,fourthShift] at f₄
  have e₂ : moment Y 2 = (68-shiftSum Y 0)/6 + 48*(h-1/3)^2 := by
    unfold Y
    linarith only [f₄]
  rw [polynomial,f₁,f₂,f₃,s₄,e₁,e₃,e₂]
  unfold target Y
  ring

private lemma derivative (t : ℝ) : HasDerivAt fourthShift (fourthSlope t) t := by
  have h := hasDerivAt_id' t
  have hraw := (((((hasDerivAt_pow 4 t).const_mul 140).sub
    ((hasDerivAt_pow 3 t).const_mul 240)).add ((hasDerivAt_pow 2 t).const_mul 168)).sub
      (h.const_mul 48)).add_const 8
  have hsq := ((h.sub_const (1/3)).pow 2).const_mul 288
  convert hraw.add hsq using 1
  · rfl
  unfold fourthSlope
  norm_num
  ring

private lemma slope_eq (c d e t : ℝ) : HasDerivAt (target c d e) (slope c d e t) t := by
  have h := (((hasDerivAt_id' t).sub_const (1/3)).pow 2).const_mul (48*(c+3*d))
  exact (h.add ((derivative t).const_mul e)).congr_deriv (by unfold slope; norm_num; ring)

private lemma root (hM416 : M416) {c d e h₀ : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 < e)
    (h₀' : fourthSlope h₀ = 0) :
    ∃ h ∈ Set.Ico h₀ (1/3), slope c d e h = 0 ∧
      (∀ r, slope c d e r = 0 → r = h) ∧ ∀ r, r ≠ h → target c d e h < target c d e r := by
  have mono : StrictMono (slope c d e) := by
    intro x y hxy
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hM416.2.2.1 hxy) he)
      (mul_le_mul_of_nonneg_left (sub_le_sub hxy.le le_rfl) (by positivity))
  have h₁ : h₀ < 1/3 := by linarith [(hM416.2.1 h₀ h₀').2]
  have hlo : slope c d e h₀ ≤ 0 := by
    rw [slope,h₀',mul_zero,zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h₁.le)
  have hhi : 0 < slope c d e (1/3) := by
    rw [slope,sub_self,mul_zero,add_zero]
    exact mul_pos he (h₀'.symm.trans_lt (hM416.2.2.1 h₁))
  have cont : Continuous (slope c d e) := by unfold slope fourthSlope; fun_prop
  obtain ⟨h,hh,heq⟩ := intermediate_value_Icc h₁.le cont.continuousOn (show
    0 ∈ Set.Icc (slope c d e h₀) (slope c d e (1/3)) from ⟨hlo,hhi.le⟩)
  refine ⟨h,⟨hh.1,mono.lt_iff_lt.mp (heq.trans_lt hhi)⟩,heq,fun r hr =>
    mono.injective (hr.trans heq.symm),fun r hr => ?_⟩
  have mvt {x y : ℝ} (hy : x < y) := exists_hasDerivAt_eq_slope (target c d e) (slope c d e) hy
    (fun x _ => (slope_eq c d e x).continuousAt.continuousWithinAt)
    (fun x _ => slope_eq c d e x)
  rcases hr.lt_or_gt with hlt | hlt
  · obtain ⟨x,hx,ex⟩ := mvt hlt
    have hneg := (mono hx.2).trans_eq heq
    rw [ex,div_lt_iff₀ (sub_pos.mpr hlt),zero_mul] at hneg
    exact sub_neg.mp hneg
  · obtain ⟨x,hx,ex⟩ := mvt hlt
    have hpos := heq.symm.trans_lt (mono hx.1)
    rw [ex,lt_div_iff₀ (sub_pos.mpr hlt),zero_mul] at hpos
    exact sub_pos.mp hpos

private lemma compare (hM423 : M423) (a : ℝ) {b c d e h₀ : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 < e)
    (h₀' : fourthSlope h₀ = 0) (hs : sqMin ≤ h₀) (X : Points 8) (hx : Configuration X) :
    let Y := antiprism (sharedH X h₀)
    let U := Energy (n := 8) (dot (cost a b c d e))
    U Y ≤ U X ∧ (U Y = U X → shape X = shape Y) := by
  intro Y U
  obtain ⟨h,h'⟩ := hM423 X h₀ h₀ hx h₀' hs le_rfl
  have h₁ := mul_le_mul_of_nonneg_left (h 1 le_rfl (by decide)) hb
  have h₂ := mul_le_mul_of_nonneg_left (h 2 (by decide) (by decide)) hc
  have h₃ := mul_le_mul_of_nonneg_left (h 3 (by decide) (by decide)) hd
  have h₄ := h 4 (by decide) le_rfl
  have z : shiftSum Y 0 = shiftSum X 0 := by simp [shiftSum,Energy,dot]
  unfold U
  rw [polynomial,polynomial,z]
  refine ⟨add_le_add (add_le_add (add_le_add (add_le_add le_rfl h₁) h₂) h₃)
    (mul_le_mul_of_nonneg_left h₄ he.le),fun eq => h'.mp ?_⟩
  apply h₄.eq_of_not_lt
  intro hlt
  have h₄' := mul_lt_mul_of_pos_left hlt he
  exact (add_lt_add_of_le_of_lt (add_le_add (add_le_add (add_le_add le_rfl h₁) h₂) h₃) h₄').ne eq

end M424Work

open M424Work

theorem verifiedM424 (hM416 : M416) (hM423 : M423) : M424 := by
  intro a b c d e h₀ hb hc hd he h₀' eqn
  obtain ⟨h,hh,eq,unique,strict⟩ := root hM416 hc hd he h₀'
  refine ⟨h,hh,eq,fun r _ => unique r,?_⟩
  have hlo : sqMin ≤ h₀ := by
    have h2 : 7/5 ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have hs : sqMin ≤ 3/10 := by
      rw [sqMin,div_le_iff₀ (by positivity)]
      linarith
    linarith [(hM416.2.1 h₀ h₀').1]
  have hpos : 0 < sqMin := by unfold sqMin; positivity
  have hy := configuration (hpos.trans_le (hlo.trans hh.1)) (by linarith [hh.2])
  let U := Energy (n := 8) (dot (cost a b c d e))
  have global (X : Points 8) (hx : Configuration X) :
      U (antiprism h) ≤ U X ∧ (U (antiprism h) = U X → shape X = shape (antiprism h)) := by
    let r := sharedH X h₀
    have rl : sqMin ≤ r := hlo.trans (le_max_left _ _)
    have ru : r ≤ 1/3 := max_le (hh.1.trans hh.2.le) (sub_le_self _ (Real.sqrt_nonneg _))
    obtain ⟨hle,heq⟩ := compare hM423 a hb hc hd he h₀' hlo X hx
    by_cases hr : r = h
    · rw [←hr]
      exact ⟨hle,heq⟩
    have lt : U (antiprism h) < U (antiprism r) := by
      have z : shiftSum (antiprism h) 0 = shiftSum (antiprism r) 0 := by simp [shiftSum,Energy,dot]
      unfold U
      rw [values hM416 a b c d e (hlo.trans hh.1) hh.2.le,values hM416 a b c d e rl ru,z]
      exact add_lt_add_right (strict r hr) _
    exact ⟨(lt.trans_le hle).le,fun e => ((lt.trans_le hle).ne e).elim⟩
  refine ⟨⟨hy,fun X hx => (global X hx).1⟩,fun X hx => ?_⟩
  exact (global X hx.1).2 ((global X hx.1).1.antisymm (hx.2 _ hy))

end Sphere.Proofs
