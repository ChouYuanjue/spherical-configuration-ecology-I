import SphereWork.M564.Geometry
import SphereWork.M564.Dimension
import SphereWork.M564.Action
import SphereWork.M564.Circle

noncomputable section
namespace Sphere.Proofs.M564Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open Real

def B := antiprism (1/3)
abbrev V := sectionSpace B

def twist (t : ℝ) := squarePair (1/3) (π/4 + t)

lemma twist_zero : twist 0 = B := by
  rw [twist,add_zero,B,Geo.identify]

private lemma z_sq : (√((1:ℝ)/3))^2 = 1/3 := Real.sq_sqrt (by norm_num)
private lemma z_pos : 0 < √((1:ℝ)/3) := Real.sqrt_pos.mpr (by norm_num)

lemma top (t : ℝ) (i : Fin 4) :
    twist t (Fin.castAdd 4 i) = polar (√(1/3)) (i.val*(π/2)) := by
  simp only [twist,squarePair,Fin.val_castAdd,ite_eq_left i.isLt]

lemma bottom (t : ℝ) (i : Fin 4) :
    twist t (Fin.natAdd 4 i) = polar (-√(1/3)) (i.val*(π/2)+(π/4+t)) := by
  rw [twist,squarePair,ite_eq_right (by simp)]
  simp

private lemma polar_unit {z : ℝ} (hz : z^2 = 1/3) (a : ℝ) :
    ‖polar z a‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq,Geo.ip]
  let r := √(1-z^2)
  change r*cos a*(r*cos a) + r*sin a*(r*sin a) + z*z = _
  have e : r^2 = 1-z^2 := Real.sq_sqrt (by linarith)
  linear_combination r^2 * Real.cos_sq_add_sin_sq a + e

lemma twist_unit (t : ℝ) : UnitPoints (twist t) := by
  intro i
  refine Fin.addCases (motive := fun j : Fin (4+4) => ‖twist t j‖ = 1) ?_ ?_ i
  · intro j; rw [top]; exact polar_unit z_sq _
  · intro j; rw [bottom]; exact polar_unit (by rw [neg_sq,z_sq]) _

private lemma polar_inj {z : ℝ} (hz : z^2 = 1/3) (δ : ℝ) (i j : Fin 4)
    (e : polar z (i.val*(π/2)+δ) = polar z (j.val*(π/2)+δ)) : i = j := by
  let a := i.val*(π/2)+δ
  let b := j.val*(π/2)+δ
  have h : √(1-z^2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have ec : cos a = cos b := mul_left_cancel₀ h (congrArg (fun p : E => p 0) e)
  have es : sin a = sin b := mul_left_cancel₀ h (congrArg (fun p : E => p 1) e)
  have c : cos (a-b) = 1 := by rw [cos_sub,ec,es,← sq,← sq,cos_sq_add_sin_sq]
  have bnd (l : Fin 4) : (l.val:ℝ)*(π/2) < 2*π := by
    have u : (l.val:ℝ) < 4 := by exact_mod_cast l.isLt
    nlinarith [pi_pos]
  have p (l : Fin 4) : 0 ≤ (l.val:ℝ)*(π/2) := by positivity
  have z := (cos_eq_one_iff_of_lt_of_lt (x := a-b)
    (by unfold a b; linarith [p i,bnd j]) (by unfold a b; linarith [p j,bnd i])).mp c
  have k := mul_right_cancel₀ (by positivity : π/2 ≠ 0) (add_right_cancel (sub_eq_zero.mp z))
  exact Fin.ext (by exact_mod_cast k)

lemma twist_config (t : ℝ) : Configuration (twist t) := by
  refine ⟨?_,twist_unit t⟩
  have ne (i j : Fin 4) : twist t (Fin.castAdd 4 i) ≠ twist t (Fin.natAdd 4 j) := by
    rw [top,bottom]
    intro e
    have : √((1:ℝ)/3) = -√(1/3) := congrArg (fun p : E => p 2) e
    linarith [z_pos]
  intro i j
  refine Fin.addCases (motive := fun k : Fin (4+4) => twist t k = twist t j → k = j) ?_ ?_ i
  · intro a
    refine Fin.addCases (motive := fun k : Fin (4+4) =>
      twist t (Fin.castAdd 4 a) = twist t k → Fin.castAdd 4 a = k) ?_ ?_ j
    · intro b h
      rw [top,top] at h
      exact congrArg _ (polar_inj z_sq 0 a b (by simpa using h))
    · exact fun b h => (ne a b h).elim
  · intro a
    refine Fin.addCases (motive := fun k : Fin (4+4) =>
      twist t (Fin.natAdd 4 a) = twist t k → Fin.natAdd 4 a = k) ?_ ?_ j
    · exact fun b h => (ne b a h.symm).elim
    · intro b h
      rw [bottom,bottom] at h
      exact congrArg _ (polar_inj (z := -√(1/3)) (by rw [neg_sq,z_sq]) _ a b h)

lemma configured : Configuration B := twist_zero ▸ twist_config 0

lemma twist_reg : ContDiff ℝ 2 twist := by
  apply contDiff_pi.mpr
  intro i
  refine Fin.addCases (motive := fun k : Fin (4+4) =>
    ContDiff ℝ 2 (fun t => twist t k)) ?_ ?_ i
  · intro j; simp only [top]; exact contDiff_const
  · intro j
    let u := xyz 1 0 0
    let v := xyz 0 1 0
    let w := xyz 0 0 1
    have e (x y z : ℝ) : xyz x y z = x • u + y • v + z • w := by
      ext i
      fin_cases i <;> simp [xyz,u,v,w]
    simp only [bottom,polar,e]
    fun_prop

end Sphere.Proofs.M564Work
