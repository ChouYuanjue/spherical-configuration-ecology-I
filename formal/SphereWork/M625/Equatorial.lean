/-
Adapted for M625 by @inertia42 from the author's M618 (PR #834).
Source at 7332da86fa5c0746ad774e0751fe37cf3533492d, formal/SphereWork/M618/Equatorial.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/834
CC BY-NC 4.0, see LICENSE and NOTICE.md. This module is relocated to M625.
-/
import SphereWork.M625.Directional

/- Adapted from SphereWork/M615/Equatorial.lean at 153f82e, @qq290637843 (PR #809), CC BY-NC 4.0.
   Local version for the parameter-dependent M618 response. -/
namespace Sphere.Proofs.M625

open Sphere Sphere.Tasks Filter Real
open scoped RealInnerProductSpace Topology BigOperators

noncomputable section
variable {f : ℝ → ℝ}

def θ (j : ℕ) : ℝ := (j : ℝ) * step

def height (v : E) : ℝ := v 2

theorem dotCoordinates (u v : E) :
    ⟪u,v⟫ = u 0*v 0 + u 1*v 1 + u 2*v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem ring_θ_mod (j : ℕ) : θ j = θ (j%5) + ((j/5 : ℕ) : ℝ)*(2*π) := by
  have e : j = j%5 + (j/5)*5 := by omega
  have er : (j:ℝ) = (↑(j%5):ℝ) + (↑(j/5):ℝ)*5 := by exact_mod_cast e
  unfold θ step
  linear_combination (2*π/5)*er

theorem ringIndex_not_pole (j : ℕ) : ¬(pentRingIndex j).val < 2 := by
  change ¬2 + j%5 < 2
  omega

theorem ringIndex_ne_zero (j : ℕ) : pentRingIndex j ≠ 0 := by
  intro h
  have e := congrArg Fin.val h
  change 2 + j%5 = 0 at e
  omega

theorem ringIndex_ne_one (j : ℕ) : pentRingIndex j ≠ 1 := by
  intro h
  have e := congrArg Fin.val h
  change 2 + j%5 = 1 at e
  omega

theorem ringPoint (j : ℕ) :
    bipyramid (pentRingIndex j) = xyz (cos (θ j)) (sin (θ j)) 0 := by
  have n0 : (pentRingIndex j).val ≠ 0 := by
    change 2 + j%5 ≠ 0
    omega
  have n1 : (pentRingIndex j).val ≠ 1 := by
    change 2 + j%5 ≠ 1
    omega
  rw [bipyramid, ite_eq_right n0, ite_eq_right n1, ring_θ_mod]
  simp [pentRingIndex, polar,θ,step,cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi]

theorem modePoint (z : ℝ × ℝ) (j : ℕ) :
    criticalMode z (pentRingIndex j) = xyz 0 0 (z.1*cos (2*θ j)+z.2*sin (2*θ j)) := by
  have nj := ringIndex_not_pole j
  have he : 2*θ j = 2*θ (j%5) + (↑(2*(j/5) : ℕ) : ℝ)*(2*π) := by
    rw [ring_θ_mod j]
    push_cast
    ring
  rw [criticalMode, ite_eq_right nj, he, cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi]
  have hindex : (pentRingIndex j).val - 2 = j%5 := by
    change 2+j%5-2 = j%5
    omega
  rw [hindex]; rfl

theorem spinIndex_succ (j : ℕ) :
    spinIndex (pentRingIndex (j+1)) = pentRingIndex j := by
  let i := pentRingIndex (j+1)
  have hn : ¬i.val < 2 := ringIndex_not_pole (j+1)
  change (if i.val < 2 then i else pentRingIndex (i.val-2+4)) = pentRingIndex j
  rw [ite_eq_right hn]
  have hindex : i.val - 2 = (j+1)%5 := by
    change 2+(j+1)%5-2 = (j+1)%5
    omega
  rw [hindex]
  apply Fin.ext
  change 2 + (((j+1)%5+4)%5) = 2+j%5
  have hm := Nat.add_mod (j+1) 4 5
  norm_num at hm
  omega

theorem phaseTurn_add (a b : ℝ) (z : ℝ × ℝ) :
    phaseTurn a (phaseTurn b z) = phaseTurn (a+b) z := by
  apply Prod.ext <;> simp [phaseTurn, cos_add, sin_add] <;> ring

@[simp] theorem phaseTurn_zero (z : ℝ × ℝ) : phaseTurn 0 z = z := by
  cases z
  simp [phaseTurn]

theorem angularPair (L : ℕ → E → ℝ) (trans : ∀ j e, L (j+1) (spinIso e) = L j e)
    {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ} (h : reducedPent f W P)
    (n j : ℕ) (z : ℝ × ℝ) :
    L j (jet W n z (pentRingIndex j)) =
      L 0 (jet W n (phaseTurn (-2*θ j) z) (pentRingIndex 0)) := by
  induction j generalizing z with
  | zero => simp [θ]
  | succ j ih =>
    have hh := WSpinJet h n (phaseTurn (-(2*step)) z)
    rw [phaseTurn_add, add_neg_cancel, phaseTurn_zero] at hh
    have ev := congrFun hh (pentRingIndex (j+1))
    rw [diagonalAction_apply, spinIndex_succ] at ev
    rw [ev, trans, ih, phaseTurn_add]
    rw [show -2*θ j + -(2*step) = -2*θ (j+1) by simp [θ,Nat.cast_add,add_mul]; ring]

theorem ringHeightJet {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h : reducedPent f W P) (n j : ℕ) (z : ℝ × ℝ) :
    height (jet W n z (pentRingIndex j)) =
      height (jet W n (phaseTurn (-2*θ j) z) (pentRingIndex 0)) := by
  apply angularPair (fun _ => height) _ h n j z
  intro j v
  simp [height,spinIso_apply,turn,xyz]

end

end Sphere.Proofs.M625
