import SphereWork.M618.First
import SphereWork.M618.Separation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv

noncomputable section
namespace Sphere.Proofs.M618Work
open Sphere.Tasks Filter Real
open scoped RealInnerProductSpace Topology

variable {f : ℝ → ℝ} {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}

/-- The two Fourier frequencies are distinct. A linear intertwiner from
the second harmonic to the horizontal plane of a pole must vanish. -/
lemma north_zero (h : reducedPent f W P) (z : ℝ × ℝ) :
    jet W 1 z 0 = 0 := by
  let T := phaseTurn (2*step)
  have he (u) : jet W 1 (T u) 0 = spinIso (jet W 1 u 0) := by
    rw [show T = phaseTurn (2*step) from rfl,WSpinJet h]
    rfl
  have eq : T (T z) + z = (2*cos (2*step)) • T z := by
    apply Prod.ext <;> simp [T,phaseTurn]
    · linear_combination -z.1 * sin_sq_add_cos_sq (2*step)
    · linear_combination -z.2 * sin_sq_add_cos_sq (2*step)
  have aux : spinIso (spinIso (jet W 1 z 0)) + jet W 1 z 0 =
      (2*cos (2*step)) • spinIso (jet W 1 z 0) := by
    rw [← he,← he,jetOneLinear,jetOneLinear,jetOneLinear,
      ← Pi.add_apply,← map_add,eq,map_smul,Pi.smul_apply]
  let x := jet W 1 z 0
  have c : cos (2*step) < cos step :=
    cos_lt_cos_of_nonneg_of_le_pi (by unfold step; positivity)
      (by unfold step; linarith [Real.pi_pos]) (by unfold step; linarith [Real.pi_pos])
  have d : cos (2*step) < 1 := c.trans_le (cos_le_one _)
  have plane (k : Fin 3) (hk : k ≠ 2) :
      spinIso (spinIso x) k + x k = 2*cos step * spinIso x k := by
    fin_cases k <;> try exact (hk rfl).elim
    · simp [turn,xyz]; linear_combination -x 0 * sin_sq_add_cos_sq step
    · simp [turn,xyz]; linear_combination -x 1 * sin_sq_add_cos_sq step
  have hv : spinIso x = 0 := by
    apply PiLp.ext
    intro k
    have e : spinIso (spinIso x) k + x k = 2*cos (2*step)*spinIso x k :=
      congrArg (fun v : E => v k) aux
    change spinIso x k = 0
    by_cases hk : k = 2
    · subst k
      have e' : 2 * spinIso x 2 = 2*cos (2*step)*spinIso x 2 := by
        have ez (u : E) : spinIso u 2 = u 2 := by simp [turn,xyz]
        rw [ez,ez] at e
        rw [ez, two_mul (x 2)]
        exact e
      exact (mul_eq_zero.mp (show (2-2*cos (2*step))*spinIso x 2 = 0 by
        linear_combination e')).resolve_left (by linarith)
    · rw [plane k hk] at e
      exact (mul_eq_zero.mp (show (2*cos step-2*cos (2*step))*spinIso x k = 0 by
        linear_combination e)).resolve_left (by linarith)
  exact spinIso.injective (hv.trans (map_zero spinIso).symm)

def ray (W : ℝ × ℝ → Points 7) (r : ℝ) := pentChart (0,r) (W (0,r))

lemma ray_zero (h : reducedPent f W P) : ray W 0 = bipyramid := by
  funext i
  have hz : criticalMode 0 i = 0 := by
    simp only [criticalMode]
    split
    · rfl
    · apply PiLp.ext; intro j; fin_cases j <;> simp [xyz]
  simp [ray,pentChart,show ((0,0) : ℝ × ℝ) = 0 from rfl,h.1,hz]

lemma ray_deriv (h : reducedPent f W P) (i : Fin 7) (hi : i ≠ 1) :
    HasDerivAt (fun r => ray W r i) ((2:ℝ) • criticalMode (0,1) i) 0 := by
  let z : ℝ × ℝ := (0,1)
  have hj : jet W 1 z i = 0 := by
    by_cases h0 : i = 0
    · subst i; exact north_zero h z
    have he : i = pentRingIndex (i.val-2) := by
      have h1 : i.val ≠ 1 := fun he => hi (Fin.ext he)
      have h2 : i.val ≠ 0 := fun he => h0 (Fin.ext he)
      apply Fin.ext
      change i.val = 2 + (i.val-2)%5
      omega
    rw [he]
    exact PiLp.ext fun k => equatorFirstZero h z _ k
  have dw : HasDerivAt (fun r : ℝ => W (0,r) i) 0 0 := by
    have dz : HasDerivAt (fun r : ℝ => ((0,r) : ℝ × ℝ)) z 0 := by
      have e : (fun r : ℝ => ((0,r) : ℝ × ℝ)) = fun r : ℝ => r • z := by
        funext r; simp [z]
      rw [e]
      simpa using (hasDerivAt_id' (0:ℝ)).smul_const z
    have hd := ((pointCLM i).hasFDerivAt.comp 0 h.2.1.differentiableAt.hasFDerivAt).comp_hasDerivAt 0
      dz
    rw [jetOneLinear] at hj
    rw [← hj]; exact hd
  let u := fun r : ℝ => criticalMode (0,r) i + W (0,r) i
  have hc : (fun r : ℝ => criticalMode (0,r) i) = fun r : ℝ => r • criticalMode (0,1) i := by
    funext r
    unfold criticalMode
    split
    · simp
    · apply PiLp.ext; intro k; fin_cases k <;> simp [xyz]
  have du : HasDerivAt u (criticalMode (0,1) i) 0 := by
    have hcm : HasDerivAt (fun r : ℝ => criticalMode (0,r) i) (criticalMode (0,1) i) 0 := by
      rw [hc]; simpa using (hasDerivAt_id' (0:ℝ)).smul_const (criticalMode (0,1) i)
    simpa only [add_zero] using!
      (hcm.add dw)
  have hu : u 0 = 0 := by
    have e := congrFun hc 0
    unfold u; rw [e]; simp [show ((0,0) : ℝ × ℝ) = 0 from rfl,h.1]
  have dn : HasDerivAt (fun r => ‖u r‖^2) 0 0 := by simpa [hu] using du.norm_sq
  have dv := ((dn.const_add 1).inv (by simp [hu])).smul
    (((dn.const_sub 1).smul_const (bipyramid i)).add (du.const_smul (2:ℝ)))
  change HasDerivAt (fun r => (1+‖u r‖^2)⁻¹ • ((1-‖u r‖^2) • bipyramid i + (2:ℝ) • u r)) _ _
  simp only [Pi.inv_apply,hu,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero,zero_div,neg_zero,zero_smul,zero_add,inv_one,one_smul] at dv
  exact dv

end Sphere.Proofs.M618Work
