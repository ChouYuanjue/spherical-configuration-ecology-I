import SphereWork.M613.Pole

noncomputable section
namespace Sphere.Proofs.M613Work
open Sphere Sphere.Tasks Filter Real
open scoped Topology RealInnerProductSpace BigOperators

/-- The vertical mirror at the ray (r,0), distinct from the horizontal mirror
that exchanges the two poles. -/
def meridPhase : (ℝ × ℝ) ≃ (ℝ × ℝ) where
  toFun z := (z.1,-z.2)
  invFun z := (z.1,-z.2)
  left_inv z := by simp
  right_inv z := by simp

def meridPhaseCLM : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp] theorem meridPhaseCLM_apply (z : ℝ × ℝ) : meridPhaseCLM z = meridPhase z := rfl

def meridIso : O := turnIsometry 0 (-1) 1 (Or.inr rfl) (Or.inl rfl)

@[simp] theorem meridIso_apply (x : E) : meridIso x = turn 0 (-1) 1 x := rfl

def meridIndex : Equiv.Perm (Fin 7) where
  toFun i := if i.val < 2 then i else pentRingIndex (5-(i.val-2))
  invFun i := if i.val < 2 then i else pentRingIndex (5-(i.val-2))
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private lemma meridAngle (i : Fin 7) (hi : ¬ i.val < 2) :
    ∃ m : ℕ, (((meridIndex i).val-2 : ℕ) : ℝ)*step =
      -(↑(i.val-2)*step) + (m:ℝ)*(2*π) := by
  refine ⟨if i.val = 2 then 0 else 1,?_⟩
  fin_cases i <;> (norm_num at hi) <;>
    norm_num [meridIndex,pentRingIndex,step] <;> ring

private lemma meridRing (i : Fin 7) (hi : ¬ i.val < 2) : ¬ (meridIndex i).val < 2 := by
  change ¬ (if i.val < 2 then i else pentRingIndex (5-(i.val-2))).val < 2
  rw [if_neg hi]
  change ¬ 2+(5-(i.val-2))%5 < 2
  omega

private lemma meridFix : diagonalAction meridIso meridIndex bipyramid = bipyramid := by
  funext i
  rw [diagonalAction_apply]
  by_cases h : i.val < 2
  · fin_cases i <;> (norm_num at h) <;> apply PiLp.ext <;> intro j <;> fin_cases j <;>
      norm_num [meridIso_apply, meridIndex, bipyramid, turn,xyz]
  · have h' := meridRing i h
    have n0 : i.val ≠ 0 := by omega
    have n1 : i.val ≠ 1 := by omega
    have n0' : (meridIndex i).val ≠ 0 := by omega
    have n1' : (meridIndex i).val ≠ 1 := by omega
    obtain ⟨m,e⟩ := meridAngle i h
    simp only [meridIso_apply,bipyramid,n0,n1,n0',n1',if_false]
    change turn 0 (-1) 1 (polar 0 ((((meridIndex i).val-2 : ℕ) : ℝ)*step)) =
      polar 0 (((i.val-2 : ℕ) : ℝ)*step)
    rw [e]
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [turn,polar,xyz,cos_add_nat_mul_two_pi,sin_add_nat_mul_two_pi]

private lemma meridCritical (z : ℝ × ℝ) :
    diagonalAction meridIso meridIndex (criticalMode z) = criticalMode (meridPhase z) := by
  funext i
  rw [diagonalAction_apply]
  by_cases h : i.val < 2
  · have hi : meridIndex i = i := by
      change (if i.val < 2 then i else pentRingIndex (5-(i.val-2))) = i
      exact if_pos h
    rw [hi]
    simpa only [criticalMode,if_pos h] using meridIso.map_zero
  · obtain ⟨m,e⟩ := meridAngle i h
    have h' := meridRing i h
    have e2 : 2*((((meridIndex i).val-2 : ℕ) : ℝ)*step) =
        -(2*(((i.val-2 : ℕ) : ℝ)*step)) + ((2*m:ℕ) : ℝ)*(2*π) := by
      push_cast
      linear_combination 2*e
    simp only [meridIso_apply,criticalMode,h,h',if_false]
    change turn 0 (-1) 1 (xyz 0 0
      (z.1*cos (2*((((meridIndex i).val-2 : ℕ) : ℝ)*step))+
       z.2*sin (2*((((meridIndex i).val-2 : ℕ) : ℝ)*step)))) = _
    rw [e2, cos_add_nat_mul_two_pi,sin_add_nat_mul_two_pi,cos_neg,sin_neg]
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [turn,xyz,meridPhase,step] <;> ring

theorem WMeridJet {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h : reducedPent invOne W P) (n : ℕ) (z : ℝ × ℝ) :
    jet W n (meridPhase z) = diagonalAction meridIso meridIndex (jet W n z) := by
  have h0 : meridPhase 0 = 0 := by rw [← meridPhaseCLM_apply]; exact map_zero _
  have hfun : (⇑meridPhaseCLM : (ℝ × ℝ) → (ℝ × ℝ)) = ⇑meridPhase :=
    funext meridPhaseCLM_apply
  have hc : ContinuousAt meridPhase 0 := by
    rw [← hfun]
    exact meridPhaseCLM.continuous.continuousAt
  have H := localGeometricEqv h meridPhase h0 hc meridFix meridCritical
  have H' : (W ∘ meridPhaseCLM) =ᶠ[𝓝 (0 : ℝ × ℝ)]
      (diagonalCLM meridIso meridIndex ∘ W) := by
    filter_upwards [H] with y hy
    simpa only [Function.comp_apply, meridPhaseCLM_apply, diagonalCLM_apply] using hy
  have J := jetCongr H' n z
  rw [jetIn h.2.1,jetOut h.2.1] at J
  simpa only [meridPhaseCLM_apply,diagonalCLM_apply] using J

end Sphere.Proofs.M613Work
