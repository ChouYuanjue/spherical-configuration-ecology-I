import SphereTasks.Part3
import SphereTasks.Part4

namespace Sphere.Proofs
open Sphere.Tasks

open scoped RealInnerProductSpace
namespace M426Work

private lemma identify (h : ℝ) : antiprism h = squarePair h (Real.pi/4) := by
  funext i
  unfold antiprism squarePair
  split_ifs with hi
  · rfl
  · rw [Nat.cast_sub (le_of_not_gt hi),Nat.cast_ofNat]

private lemma polar_dot (h a b : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ⟪polar (Real.sqrt h) a, polar (-Real.sqrt h) b⟫ = (1-h)*Real.cos (a-b)-h := by
  have e (x y z p q r : ℝ) : ⟪xyz x y z,xyz p q r⟫ = x*p + y*q + z*r := by
    simp only [PiLp.inner_apply,Fin.sum_univ_three,RCLike.inner_apply,conj_trivial]
    change p*x + q*y + r*z = _
    ring
  rw [polar,polar,e,neg_sq,Real.sq_sqrt h0.le,Real.cos_sub]
  have ht := Real.sq_sqrt (sub_nonneg.mpr h1.le)
  have hs := Real.sq_sqrt h0.le
  linear_combination (Real.cos a*Real.cos b+Real.sin a*Real.sin b)*ht - hs

/-- Doubling any cross-layer angle gives an odd multiple of π/2. -/
private lemma cross (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (hl : sqMin < h) :
    crossBelow h (Real.pi/4) := by
  intro i j hi hj
  let a := (i.val : ℝ) * (Real.pi/2)
  let b := ((j.val : ℝ)-4) * (Real.pi/2) + Real.pi/4
  have hcos : Real.cos (2*(a-b)) = 0 := by
    let k : ℤ := (i.val : ℤ) - j.val + 4
    have e : 2*(a-b) = k*Real.pi-Real.pi/2 := by
      dsimp [a,b,k]
      push_cast
      ring
    rw [e, Real.cos_int_mul_pi_sub, Real.cos_pi_div_two, mul_zero]
  rw [Real.cos_two_mul] at hcos
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hr := Real.sqrt_nonneg 2
  have bound : Real.cos (a-b) ≤ Real.sqrt 2 / 2 := by
    nlinarith
  unfold dGram squarePair
  rw [ite_eq_left hi,ite_eq_right (not_lt.mpr hj)]
  change ⟪polar (Real.sqrt h) a,polar (-Real.sqrt h) b⟫ < h
  rw [polar_dot h a b h0 h1]
  rw [sqMin,div_lt_iff₀ (by positivity)] at hl
  have ht := mul_lt_mul_of_pos_right hl (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2))
  have hm := mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr h1.le)
  linarith only [ht,hm,congrArg (fun t : ℝ => h*t) hs]

private lemma exclude (hM402 : M402) {X Y : Points 8} (hx : Configuration X)
    (hy : Configuration Y) (h : ∀ k : ℕ, 1 ≤ k → shiftSum Y k ≤ shiftSum X k)
    (hs : shiftSum Y 4 < shiftSum X 4) : ¬Realizable X := by
  apply hM402 8 1 X 0 (fun _ => Y) (fun _ => 1) hx
    (by intro i; simp) (fun _ => ⟨hy,zero_le_one⟩)
  · intro k
    simp only [combinedTest,edgePowerD,edgeD,Pi.zero_apply,inner_zero_left,inner_zero_right,
      add_zero,mul_zero,Finset.sum_const_zero,Fin.sum_univ_one,one_mul,zero_add]
    exact div_nonneg (sub_nonneg.mpr (h _ (Nat.succ_pos k))) (by positivity)
  · refine ⟨3,?_⟩
    simp only [combinedTest,edgePowerD,edgeD,Pi.zero_apply,inner_zero_left,inner_zero_right,
      add_zero,mul_zero,Finset.sum_const_zero,Fin.sum_univ_one,one_mul,zero_add]
    exact div_pos (sub_pos.mpr hs) (by positivity)

end M426Work

theorem verifiedM426 (hM348 : M348) (hM402 : M402) (hM405 : M405) (hM416 : M416) (hM423 : M423) : M426 := by
  intro X u hx hb
  have hmin : 0 < sqMin := by unfold sqMin; positivity
  have avoid (h : ℝ) (hl : sqMin < h) (hu : h < 1) :
      shape X ≠ shape (antiprism h) := by
    intro he
    rw [M426Work.identify] at he
    have hf : (fixed X u).Nonempty := by
      by_contra bad
      have hz := Set.not_nonempty_iff_eq_empty.mp bad
      rcases hb.2 with ⟨h4,_⟩ | ⟨h2,_⟩ <;> simp [hz] at *
    obtain ⟨_,n,hv⟩ := hM348 X h (Real.pi/4) u hx (hmin.trans hl) hu
      (by positivity) le_rfl (M426Work.cross h (hmin.trans hl) hu hl) he hb.1 hf
    rcases hb.2 with ⟨h4,_⟩ | ⟨_,hn⟩
    · omega
    · exact hn hv
  refine ⟨avoid,?_⟩
  intro l hl hu htail
  obtain ⟨h₀,he,_⟩ := hM416.1
  have hroot := hM416.2.1 h₀ he
  have hlow : sqMin < sharedH X l := hl.trans_le (le_max_left _ _)
  have hupp : sharedH X l < 1 := by
    apply max_lt (by linarith)
    unfold hStar
    linarith [Real.sqrt_nonneg ((‖∑ i, X i‖^2+frameError X)/96)]
  have hy := (hM405.2.2.2.2 _ (hmin.trans hlow) hupp).1
  obtain ⟨hfirst,heq⟩ := hM423 X l h₀ hx he hl.le (by linarith)
  have hs := lt_of_le_of_ne (hfirst 4 (by decide) le_rfl)
    (fun e => avoid _ hlow hupp (heq.mp e))
  apply M426Work.exclude hM402 hx hy _ hs
  intro k hk
  by_cases h : k ≤ 4
  · exact hfirst k hk h
  · exact htail k (by omega)

end Sphere.Proofs
