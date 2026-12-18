import SphereWork.M615.First
import SphereWork.M615.Quadratic

namespace Sphere.Proofs.M615Work

open Sphere Sphere.Tasks Filter Real
open scoped RealInnerProductSpace Topology BigOperators

noncomputable section

def responseCoefficient : ℝ := -45/26

private theorem sine_four (j : ℕ) : sin (4*θ j) = -sin (θ j) := by
  rw [show 4*θ j = -θ j + (j : ℝ)*(2*π) by unfold θ step; ring]
  rw [sin_add_nat_mul_two_pi, sin_neg]

private theorem baseRingResponse {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (hM613 : M613) (h : reducedPent invOne W P) (j : ℕ) :
    xyTangential j (jet W 2 (1,0) (pentRingIndex j)) =
      2*responseCoefficient*sin (θ j) := by
  have v (a : Fin 3) :
      jet W 2 (1,0) (pentRingIndex j) a =
        2*quarticResponse responseCoefficient (-25/13) 1 (pentRingIndex j) a := by
    rw [← WCoordLine h 2 (1,0) (pentRingIndex j) a]
    simpa [responseCoefficient] using (hM613.2 W P h).2 (pentRingIndex j) a
  have j2 := ringIndex_not_pole j
  have e : quarticResponse responseCoefficient (-25/13) 1 (pentRingIndex j) =
      (responseCoefficient * sin (θ j)) • xyz (-sin (θ j)) (cos (θ j)) 0 := by
    rw [quarticResponse, if_neg j2, ring_θ_mod j]
    simp [pentRingIndex, θ, step, cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi]
  rw [xyTangential,v 0,v 1,e]
  simp [xyz]
  linear_combination (2*responseCoefficient*sin (θ j)) * sin_sq_add_cos_sq (θ j)

private theorem angZero (v : E) : xyTangential 0 v = v 1 := by simp [xyTangential,θ]

private theorem directionUp (a : ℝ) : phaseTurn a (1,0) = (cos a,sin a) := by
  simp [phaseTurn]

private theorem seedAngular {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (hM613 : M613) (h : reducedPent invOne W P) (x y : ℝ) :
    xyTangential 0 (jet W 2 (x,y) (pentRingIndex 0)) = 4*responseCoefficient*x*y := by
  let f := componentCLM (pentRingIndex 0) 1 ∘ W
  let B := iteratedFDeriv ℝ 2 f 0
  let a := B ![(1,0),(1,0)]
  let b := B ![(1,0),(0,1)] + B ![(0,1),(1,0)]
  let c := B ![(0,1),(0,1)]
  have form (s t : ℝ) : xyTangential 0 (jet W 2 (s,t) (pentRingIndex 0)) =
      a*s^2 + b*s*t + c*t^2 := by
    rw [angZero,← componentCLM_apply, ← jetOut h.2.1]
    change (B (fun _ => (s,t))) = _
    rw [show (fun _ : Fin 2 => (s,t)) = ![(s,t),(s,t)] by
      funext i
      fin_cases i <;> rfl]
    exact diagonalForm B s t
  let u := cos (2*step)
  let v := sin (2*step)
  have hv : 0 < v := by
    apply sin_pos_of_pos_of_lt_pi <;> unfold step <;> linarith [pi_pos]
  have hu : u ≠ 0 := by
    have he : 2*step = π - π/5 := by unfold step; ring
    have hc : 0 < cos (π/5) :=
      cos_pos_of_mem_Ioo (by constructor <;> linarith [pi_pos])
    change cos (2*step) ≠ 0
    rw [he, cos_pi_sub]
    exact neg_ne_zero.mpr hc.ne'
  have s0 := baseRingResponse hM613 h 0
  rw [form] at s0
  have fa : a = 0 := by simpa [θ] using s0
  have s1 := baseRingResponse hM613 h 1
  have s4 := baseRingResponse hM613 h 4
  have o1 := ringAngularJet h 2 1 (1,0)
  have o4 := ringAngularJet h 2 4 (1,0)
  have stu : sin step = - (2*sin (2*step)*cos (2*step)) := by
    have hS := sine_four 1
    rw [show 4*θ 1 = 2*(2*step) by simp [θ]; ring, sin_two_mul] at hS
    simpa [θ] using (show sin (θ 1) = -(2*sin (2*step)*cos (2*step)) by linarith)
  have o4' : phaseTurn (-2*θ 4) (1,0) = (u,v) := by
    rw [directionUp, show -2*θ 4 = 2*step + ((-2:ℤ) : ℝ)*(2*π) by
      simp [θ,step] <;> ring, cos_add_int_mul_two_pi,sin_add_int_mul_two_pi] <;> rfl
  have o1' : phaseTurn (-2*θ 1) (1,0) = (u,-v) := by
    rw [directionUp,show -2*θ 1 = -(2*step) by simp [θ] <;> ring,
      cos_neg,sin_neg] <;> rfl
  rw [o1',form,s1] at o1
  rw [o4',form,s4] at o4
  have hplus : a*u^2 + b*u*v + c*v^2 = 2*(2*responseCoefficient)*u*v := by
    have e : sin (θ 4) = -sin step := by simpa [θ] using sine_four 1
    rw [e,stu] at o4
    dsimp only [u,v]
    linarith only [o4]
  have hminus : a*u^2 + b*u*(-v) + c*(-v)^2 = 2*(2*responseCoefficient)*u*(-v) := by
    rw [show θ 1 = step by simp [θ], stu] at o1
    dsimp only [u,v]
    linarith only [o1]
  rw [form, quadFromThree a b c (2*responseCoefficient) u v hu hv.ne' fa hplus hminus]
  ring

private theorem phaseTurnCircle (a φ : ℝ) :
    phaseTurn a (cos φ,sin φ) = (cos (φ+a),sin (φ+a)) := by
  apply Prod.ext
  · change cos a*cos φ - sin a*sin φ = cos (φ+a)
    rw [cos_add]
    ring
  · change sin a*cos φ + cos a*sin φ = sin (φ+a)
    rw [sin_add]
    ring

theorem ringSecondAngular {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (hM613 : M613) (h : reducedPent invOne W P) (j : ℕ) (φ : ℝ) :
    xyTangential j (jet W 2 (cos φ,sin φ) (pentRingIndex j)) =
      2*responseCoefficient*sin (2*φ - 4*θ j) := by
  have hr := phaseTurnCircle (-2*θ j) φ
  rw [show φ + -2*θ j = φ-2*θ j by ring] at hr
  rw [ringAngularJet h, hr, seedAngular hM613 h,
    show 2*φ-4*θ j = 2*(φ-2*θ j) by ring, sin_two_mul]
  ring

theorem ringSecondVector {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (hM613 : M613) (h : reducedPent invOne W P) (j : ℕ) (φ : ℝ) :
    jet W 2 (cos φ,sin φ) (pentRingIndex j) =
      (2*responseCoefficient*sin (2*φ-4*θ j)) • xyz (-sin (θ j)) (cos (θ j)) 0 := by
  let E := jet W 2 (cos φ,sin φ) (pentRingIndex j)
  have ah := ringSecondAngular hM613 h j φ
  have rh := jetRadialZero h 1 (cos φ,sin φ) j
  have vh := verticalSecondZero h (cos φ,sin φ) j
  change xyTangential j E = _ at ah
  change xyRadial j E = 0 at rh
  change E 2 = 0 at vh
  apply PiLp.ext
  intro i
  fin_cases i
  · simp [xyz]
    unfold xyTangential at ah
    unfold xyRadial at rh
    linear_combination (cos (θ j))*rh - sin (θ j)*ah -
      E 0 * sin_sq_add_cos_sq (θ j)
  · simp [xyz]
    unfold xyTangential at ah
    unfold xyRadial at rh
    linear_combination (sin (θ j))*rh + cos (θ j)*ah -
      E 1 * sin_sq_add_cos_sq (θ j)
  · simpa [xyz] using vh

end

end Sphere.Proofs.M615Work
