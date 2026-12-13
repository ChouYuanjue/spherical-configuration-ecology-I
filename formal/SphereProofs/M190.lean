import SphereTasks.Part1TamCases
import SphereTasks.Part5

namespace Sphere.Proofs
open Sphere.Tasks Sphere.Tasks.Coding
open scoped RealInnerProductSpace

namespace M190Work

private lemma inner_xyz (x y z u v w : ℝ) :
    ⟪xyz x y z, xyz u v w⟫ = x*u + y*v + z*w := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  change u*x + v*y + w*z = _
  ring

private lemma polar_inner (s t a c : ℝ) :
    ⟪polar s a, polar t c⟫ =
    Real.sqrt (1-s^2) * Real.sqrt (1-t^2) * Real.cos (a-c) + s*t := by
  unfold polar
  rw [inner_xyz, Real.cos_sub]
  ring

-- The defining cubic gives the lower triangle. The gap equation gives
-- the cross-ring contacts after checking the signs of both square roots.
private lemma depth {m : ℝ} (hm : isCodeRoot m) :
    let b := gapDepth m (2*Real.pi/3)
    (3*b^2-1)/2 = m ∧
    Real.sqrt (1-m^2) * Real.sqrt (1-b^2) / 2 = m*(1+b) := by
  obtain ⟨hl, hu, hp⟩ := hm
  have hm₀ : 0 < m := by linarith
  have hm₁ : m < 1/4 := by linarith
  have hm₂ : m^2 ≤ 1/16 := by nlinarith
  let b := gapDepth m (2*Real.pi/3)
  have hd : 0 < 1 + 3*m^2 := by positivity
  have hb : b * (1+3*m^2) = 1-5*m^2 := by
    apply (eq_div_iff hd.ne').mp
    dsimp only [b, gapDepth]
    rw [show 2*Real.pi/3/2 = Real.pi/3 by ring, Real.cos_pi_div_three]
    apply (div_eq_div_iff (by nlinarith) hd.ne').mpr
    ring
  have hb₀ : 0 ≤ b := by
    by_contra! hn
    linarith only [mul_neg_of_neg_of_pos hn hd, hb, hm₂]
  have hb₂ : 3*b^2 = 1 + 2*m := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hd.ne')
    calc
      3*b^2 * (1+3*m^2)^2 = 3*(b*(1+3*m^2))^2 := by ring
      _ = (1+2*m)*(1+3*m^2)^2 - 2*(m-1)*(3*m+1)*(3*m^3-9*m^2-3*m+1) := by
        rw [hb]
        ring
      _ = (1+2*m)*(1+3*m^2)^2 := by rw [hp]; ring
  change (3*b^2-1)/2 = m ∧ Real.sqrt (1-m^2) * Real.sqrt (1-b^2) / 2 = m*(1+b)
  refine ⟨by linarith, ?_⟩
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 1-m^2),
    Real.sq_sqrt (by linarith : 0 ≤ 1-b^2)]
  linarith only [congrArg (fun t => t * (1+b)) hb]

private lemma cos_third_turn : Real.cos (2*Real.pi/3) = -(1/2) := by
  rw [show 2*Real.pi/3 = Real.pi - Real.pi/3 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three]

end M190Work
open M190Work

theorem verifiedM190 (hM517 : M517) : M190 := by
  let a := 2*Real.pi/3
  let b := gapDepth codeM a
  let X : Points 7 :=
    ![xyz 0 0 1, polar codeM 0, polar (-b) (a/2),
      polar codeM a, polar (-b) (a+a/2), polar codeM (a+a), polar (-b) (a+a+a/2)]
  have hx : optSeven = X := by simp [optSeven, gapPoints, X, b, a]
  have hb : (3*b^2-1)/2 = codeM := (depth hM517.1).1
  have hc : Real.sqrt (1-codeM^2) * Real.sqrt (1-b^2) / 2 = codeM*(1+b) :=
    (depth hM517.1).2
  have north (s : ℝ) : ⟪xyz 0 0 1, polar codeM s⟫ = codeM := by
    simp [polar, inner_xyz]
  have cross (s t : ℝ) (h : Real.cos (s-t) = 1/2) :
      ⟪polar codeM s, polar (-b) t⟫ = codeM := by
    rw [polar_inner, h, neg_sq]
    linarith only [hc]
  have lower (s t : ℝ) (h : Real.cos (s-t) = -(1/2)) :
      ⟪polar (-b) s, polar (-b) t⟫ = codeM := by
    have hu : codeM < 1 := by linarith [hM517.1.2.1]
    rw [polar_inner, h, neg_sq, ← sq, Real.sq_sqrt (by linarith : 0 ≤ 1-b^2)]
    linarith only [hb]
  have half (t : ℝ) (h : t = -(Real.pi/3)) : Real.cos t = 1/2 := by
    rw [h, Real.cos_neg, Real.cos_pi_div_three]
  have third (t : ℝ) (h : t = -(2*Real.pi/3)) : Real.cos t = -(1/2) := by
    rw [h, Real.cos_neg, cos_third_turn]
  change sevenPattern optSeven
  rw [hx]
  intro e he
  simp only [sevenCodeEdges, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact north 0
  · exact north a
  · exact north (a+a)
  · exact cross 0 (a/2) (half _ (by dsimp [a]; ring))
  · rw [real_inner_comm]
    exact cross a (a/2) (by rw [show a-a/2 = Real.pi/3 by dsimp [a]; ring, Real.cos_pi_div_three])
  · exact cross a (a+a/2) (half _ (by dsimp [a]; ring))
  · rw [real_inner_comm]
    apply cross (a+a) (a+a/2)
    rw [show a+a-(a+a/2) = Real.pi/3 by dsimp [a]; ring, Real.cos_pi_div_three]
  · exact cross (a+a) (a+a+a/2) (half _ (by dsimp [a]; ring))
  · apply cross 0 (a+a+a/2)
    rw [show 0-(a+a+a/2) = Real.pi/3 - 2*Real.pi by dsimp [a]; ring,
      Real.cos_sub_two_pi, Real.cos_pi_div_three]
  · exact lower (a/2) (a+a/2) (third _ (by dsimp [a]; ring))
  · exact lower (a+a/2) (a+a+a/2) (third _ (by dsimp [a]; ring))
  · apply lower (a/2) (a+a+a/2)
    rw [show a/2-(a+a+a/2) = 2*Real.pi/3 - 2*Real.pi by dsimp [a]; ring,
      Real.cos_sub_two_pi, cos_third_turn]

end Sphere.Proofs
