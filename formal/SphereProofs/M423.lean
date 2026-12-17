import SphereTasks.Part1B
import SphereTasks.Part4
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace Sphere.Proofs
open Sphere.Tasks

open scoped RealInnerProductSpace
namespace M423Work

private lemma shift1 (Z : Points 8) :
    shiftSum Z 1 = shiftSum Z 0 + moment Z 1 := by
  simp only [shiftSum,moment,Energy,dot,pow_zero,pow_one,Finset.sum_add_distrib]

private lemma shift2 (Z : Points 8) :
    shiftSum Z 2 = shiftSum Z 0 + 2 * moment Z 1 + moment Z 2 := by
  simp only [shiftSum,moment,Energy,dot,pow_zero,pow_one,add_sq,one_pow,mul_one,
    Finset.sum_add_distrib,Finset.mul_sum]

private lemma shift3 (Z : Points 8) :
    shiftSum Z 3 = shiftSum Z 0 + 3 * moment Z 1 + 3 * moment Z 2 + moment Z 3 := by
  have eq (t : ℝ) : (1+t)^3 = 1+3*t+3*t^2+t^3 := by ring
  simp only [shiftSum,moment,Energy,dot,pow_zero,pow_one,eq,
    Finset.sum_add_distrib,Finset.mul_sum]

private lemma heightUpper (X : Points 8) (l : ℝ) (hl : l ≤ 1/3) : sharedH X l ≤ 1/3 :=
  max_le hl (sub_le_self _ (Real.sqrt_nonneg _))

private lemma low (hM405 : M405) (hM416 : M416) (hM121 : M121) (hM122 : M122)
    {X : Points 8} (hx : Configuration X) {l : ℝ} (hl : sqMin ≤ l) (hu : l ≤ 1/3) :
    ∀ k : ℕ, 1 ≤ k → k ≤ 3 → shiftSum (antiprism (sharedH X l)) k ≤ shiftSum X k := by
  let h := sharedH X l
  let Y := antiprism h
  have lower : sqMin ≤ h := hl.trans (le_max_left _ _)
  have upper : h ≤ 1/3 := heightUpper X l hu
  have hy : Configuration Y :=
    (hM405.2.2.2.2 h ((by unfold sqMin; positivity : 0 < sqMin).trans_le lower)
      (by linarith)).1
  obtain ⟨hc,ht,hf,_⟩ := hM416.2.2.2 h lower upper
  change (∑ i,Y i) = 0 at hc
  change frameError Y = 96*(1/3-h)^2 at hf
  have fe : 0 ≤ frameError X := by unfold frameError; positivity
  have frame : frameError Y ≤ ‖∑ i,X i‖^2 + frameError X := by
    let A := (‖∑ i,X i‖^2 + frameError X)/96
    have hA : 0 ≤ A := by unfold A; positivity
    have hle : 1/3-Real.sqrt A ≤ h := le_max_right _ _
    have hs := pow_le_pow_left₀ (sub_nonneg.mpr upper)
      (show 1/3-h ≤ Real.sqrt A by linarith) 2
    rw [Real.sq_sqrt hA] at hs
    unfold A at hs
    rw [hf]
    linarith
  obtain ⟨ey₁,ey₂⟩ := hM122 8 Y hy.2
  obtain ⟨ex₁,ex₂⟩ := hM122 8 X hx.2
  rw [hc,norm_zero] at ey₁
  have h₁ : moment Y 1 ≤ moment X 1 := by linarith [sq_nonneg ‖∑ i,X i‖]
  have h₂ : moment Y 1 + moment Y 2 ≤ moment X 1 + moment X 2 := by linarith
  have h₃ : moment Y 3 ≤ moment X 3 := by
    have hz : tensorSq Y 3 = 0 := by
      unfold tensorSq
      refine Finset.sum_eq_zero fun a _ => ?_
      simp only [Fin.prod_univ_three]
      rw [show (∑ i,Y i (a 0)*Y i (a 1)*Y i (a 2)) = 0 from ht _ _ _,zero_pow (by decide)]
    have hn : 0 ≤ tensorSq X 3 := by unfold tensorSq; positivity
    linarith only [hz,hn,hM121 8 3 X hx.2,hM121 8 3 Y hy.2]
  have he : shiftSum Y 0 = shiftSum X 0 := by simp [shiftSum,Energy,dot]
  change ∀ k : ℕ, 1 ≤ k → k ≤ 3 → shiftSum Y k ≤ shiftSum X k
  intro k hk hk'
  have hc : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hc with rfl | rfl | rfl
  · rw [shift1,shift1,he]; linarith only [h₁]
  · rw [shift2,shift2,he]; linarith only [h₁,h₂]
  · rw [shift3,shift3,he]; linarith only [h₂,h₃]

/-- Doubled energy sums over all distinct ordered pairs and is invariant
    under a simultaneous permutation of their two indices. -/
private lemma twice (Z : Points 8) :
    2 * shiftSum Z 4 = ∑ i, ∑ j, if i = j then 0 else (1+⟪Z i,Z j⟫)^4 := by
  let g := fun i j : Fin 8 => if i < j then (1+⟪Z i,Z j⟫)^4 else 0
  have e : shiftSum Z 4 = ∑ i, ∑ j, g i j := by
    simp only [shiftSum,Energy,dot,Finset.sum_filter,g]
  have rev : shiftSum Z 4 = ∑ i, ∑ j, g j i := by rw [e,Finset.sum_comm]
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

private lemma invariant {X Y : Points 8} (he : shape X = shape Y) :
    shiftSum X 4 = shiftSum Y 4 := by
  obtain ⟨Q,σ,h⟩ := (shape_eq_iff X Y).mp he
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [twice,twice]
  refine Fintype.sum_equiv σ _ _ fun i => Fintype.sum_equiv σ _ _ fun j => ?_
  simp only [h,Q.inner_map_map,σ.injective.eq_iff]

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

private lemma decreasing (hM416 : M416) {h₀ : ℝ} (he : fourthSlope h₀ = 0) :
    StrictAntiOn fourthShift (Set.Iic h₀) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic _) (fun x _ =>
    (derivative x).continuousAt.continuousWithinAt) ?_
  rw [interior_Iic]
  intro x hx
  rw [(derivative x).deriv,←he]
  exact hM416.2.2.1 hx

private lemma identify (h : ℝ) : antiprism h = squarePair h (Real.pi/4) := by
  funext i
  unfold antiprism squarePair
  split_ifs with hi
  · rfl
  · rw [Nat.cast_sub (le_of_not_gt hi),Nat.cast_ofNat]

/-- If the lower cutoff has not moved the actual height, the only possible
    equality still forces the twist to be π/4. -/
private lemma original (hM421 : M421) (hM422 : M422) {X : Points 8} (hx : Configuration X) :
    let u := sharedH X sqMin
    shiftSum (antiprism u) 4 ≤ shiftSum X 4 ∧
    (shiftSum (antiprism u) 4 = shiftSum X 4 → shape X = shape (antiprism u)) := by
  intro u
  obtain ⟨hle,he⟩ := hM421 X hx
  refine ⟨hle,fun h => ?_⟩
  obtain ⟨θ,hθ,hθ',hs⟩ := he h
  have hp : 0 < sqMin := by unfold sqMin; positivity
  have hl : 0 < u := hp.trans_le (le_max_left _ _)
  have hm : sqMin ≤ 1/3 := by
    have h2 : (1:ℝ) < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
    rw [sqMin,div_le_iff₀ (by positivity)]
    linarith
  have hu : u ≤ 1/3 := heightUpper _ _ hm
  have eq := (hM422 u θ hl.le (by linarith)).2
  have hinv : shiftSum X 4 = shiftSum (squarePair u θ) 4 := invariant hs
  have heq : 4*(1-u)^4*Real.cos (2*θ)^2 = 0 := by
    rw [←eq,←hinv, h, sub_self]
  have hpos : 0 < 4*(1-u)^4 := by
    have : 0 < 1-u := by linarith
    positivity
  have hcos := sq_eq_zero_iff.mp ((mul_eq_zero.mp heq).resolve_left hpos.ne')
  have ht : θ = Real.pi/4 := by
    by_contra hne
    have lt := lt_of_le_of_ne hθ' hne
    have hc : 0 < Real.cos (2*θ) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith⟩
    exact hc.ne' hcos
  rw [identify,←ht]
  exact hs

end M423Work

open M423Work

theorem verifiedM423 (hM405 : M405) (hM416 : M416) (hM421 : M421) (hM422 : M422) (hM121 : M121) (hM122 : M122) : M423 := by
  intro X l h₀ hx he hl hu
  let u := sharedH X sqMin
  let v := sharedH X l
  have hroot := (hM416.2.1 h₀ he).2
  have hlim : l ≤ 1/3 := by linarith
  have upper : v ≤ 1/3 := heightUpper _ _ hlim
  have hmono : u ≤ v := max_le_max hl le_rfl
  have lower : sqMin ≤ u := le_max_left _ _
  have base := original hM421 hM422 hx
  have fourth : shiftSum (antiprism v) 4 ≤ shiftSum X 4 ∧
      (shiftSum (antiprism v) 4 = shiftSum X 4 → shape X = shape (antiprism v)) := by
    rcases hmono.eq_or_lt with h | h
    · rw [←h]; exact base
    · -- When the height moves, both heights lie on the decreasing branch.
      have ev : v = l := max_eq_left (by
        have hstar : hStar X ≤ u := le_max_right _ _
        by_contra! bad
        have ev' : v = hStar X := max_eq_right bad.le
        linarith)
      have hv : v ≤ h₀ := ev.trans_le hu
      have hd := decreasing hM416 he (Set.mem_Iic.mpr (h.le.trans hv)) (Set.mem_Iic.mpr hv) h
      have lt : shiftSum (antiprism v) 4 < shiftSum (antiprism u) 4 := by
        rw [(hM416.2.2.2 v (lower.trans h.le) upper).2.2.2.2,
          (hM416.2.2.2 u lower (h.le.trans upper)).2.2.2.2]
        exact add_lt_add_right hd _
      have strict := lt.trans_le base.1
      exact ⟨strict.le,fun e => (strict.ne e).elim⟩
  refine ⟨?_,fourth.2,fun e => (invariant e).symm⟩
  intro k hk hk'
  rcases hk'.eq_or_lt with rfl | h
  · exact fourth.1
  · exact low hM405 hM416 hM121 hM122 hx hl hlim k hk (by omega)

end Sphere.Proofs
