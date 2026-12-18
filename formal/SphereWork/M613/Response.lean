import SphereWork.M613.Mirror
import SphereWork.M613.Quadratic

noncomputable section
namespace Sphere.Proofs.M613Work
open Sphere Sphere.Tasks Filter Real
open scoped RealInnerProductSpace Topology BigOperators

private theorem angZero (v : E) : xyTangential 0 v = v 1 :=
  by simp [xyTangential,θ]

private theorem sineFour (j : ℕ) : sin (4*θ j) = -sin (θ j) := by
  rw [show 4*θ j = -θ j + (j : ℝ)*(2*π) by unfold θ step; ring]
  rw [sin_add_nat_mul_two_pi,sin_neg]

private theorem seedAngularForm {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h : reducedPent invOne W P) :
    ∃ p : ℝ, ∀ x y : ℝ,
      xyTangential 0 (jet W 2 (x,y) (pentRingIndex 0)) = 4*p*x*y := by
  let f := componentCLM (pentRingIndex 0) 1 ∘ W
  let B := iteratedFDeriv ℝ 2 f 0
  let a := B ![(1,0),(1,0)]
  let b := B ![(1,0),(0,1)] + B ![(0,1),(1,0)]
  let c := B ![(0,1),(0,1)]
  have form (s t : ℝ) : xyTangential 0 (jet W 2 (s,t) (pentRingIndex 0)) =
      a*s^2 + b*s*t + c*t^2 := by
    rw [angZero,← componentCLM_apply,← jetOut h.2.1]
    change (B (fun _ => (s,t))) = _
    rw [show (fun _ : Fin 2 => (s,t)) = ![(s,t),(s,t)] by
      funext i; fin_cases i <;> rfl]
    exact diagonalForm B s t
  have idx : meridIndex (pentRingIndex 0) = pentRingIndex 0 := rfl
  have odd (x y : ℝ) :
      xyTangential 0 (jet W 2 (x,-y) (pentRingIndex 0)) =
        -xyTangential 0 (jet W 2 (x,y) (pentRingIndex 0)) := by
    have e := congrArg (fun X : Points 7 => X (pentRingIndex 0) 1)
      (WMeridJet h 2 (x,y))
    simpa [angZero,meridPhase,idx,turn,xyz] using e
  have fa : a = 0 := by
    have E := odd 1 0
    rw [form,form] at E
    norm_num at E
    linarith
  have fc : c = 0 := by
    have E := odd 0 1
    rw [form,form] at E
    norm_num at E
    linarith
  refine ⟨b/4,fun x y => ?_⟩
  rw [form,fa,fc]
  ring

private theorem turnRealRay (j : ℕ) :
    phaseTurn (-2*θ j) (1,0) = (cos (2*θ j),-sin (2*θ j)) := by
  change (cos (-2*θ j) * 1 - sin (-2*θ j) * 0,
    sin (-2*θ j) * 1 + cos (-2*θ j) * 0) = _
  have e : -2*θ j = -(2*θ j) := by ring
  rw [e] <;> simp only [mul_one,mul_zero,sub_zero,add_zero,cos_neg,sin_neg]

private theorem ringTangentVector (v : E) (j : ℕ) (q : ℝ)
    (ha : xyTangential j v = q) (hr : xyRadial j v = 0) (hv : v 2 = 0) :
    v = q • xyz (-sin (θ j)) (cos (θ j)) 0 := by
  have hss := sin_sq_add_cos_sq (θ j)
  unfold xyTangential at ha
  unfold xyRadial at hr
  apply PiLp.ext
  intro k
  fin_cases k
  · change v 0 = q * (-sin (θ j))
    linear_combination (cos (θ j))*hr - sin (θ j)*ha - v 0*hss
  · change v 1 = q * cos (θ j)
    linear_combination (sin (θ j))*hr + cos (θ j)*ha - v 1*hss
  · change v 2 = q * 0
    simpa using hv

private theorem ringAngularScalar {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h : reducedPent invOne W P) (p : ℝ)
    (hp : ∀ x y : ℝ, xyTangential 0 (jet W 2 (x,y) (pentRingIndex 0)) = 4*p*x*y)
    (j : ℕ) :
    xyTangential j (jet W 2 (1,0) (pentRingIndex j)) = 2*p*sin (θ j) := by
  calc
    _ = xyTangential 0 (jet W 2 (phaseTurn (-2*θ j) (1,0)) (pentRingIndex 0)) :=
      ringAngularJet h 2 j (1,0)
    _ = 4*p*cos (2*θ j)*(-sin (2*θ j)) := by
      rw [turnRealRay j]
      exact hp _ _
    _ = _ := by
      have hs := sineFour j
      rw [show 4*θ j = 2*(2*θ j) by ring,sin_two_mul] at hs
      linear_combination -2*p*hs

private theorem ringResponseVector {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h : reducedPent invOne W P) (p : ℝ)
    (hp : ∀ x y : ℝ, xyTangential 0 (jet W 2 (x,y) (pentRingIndex 0)) = 4*p*x*y)
    (j : ℕ) :
    jet W 2 (1,0) (pentRingIndex j) = (2*p*sin (θ j)) • xyz (-sin (θ j)) (cos (θ j)) 0 := by
  exact ringTangentVector _ j _ (ringAngularScalar h p hp j)
    (jetRadialZero h 1 (1,0) j) (verticalSecondZero h (1,0) j)

theorem responseRing (p A r : ℝ) (j : ℕ) :
    quarticResponse p A r (pentRingIndex j) =
      (p*r^2*sin (θ j)) • xyz (-sin (θ j)) (cos (θ j)) 0 := by
  rw [quarticResponse,if_neg (ringIndex_not_pole j)]
  have hj : (pentRingIndex j).val-2 = j%5 := by
    change 2+j%5-2 = j%5
    omega
  change (p*r^2*sin (θ ((pentRingIndex j).val-2))) •
    xyz (-sin (θ ((pentRingIndex j).val-2))) (cos (θ ((pentRingIndex j).val-2))) 0 = _
  rw [hj,ring_θ_mod j,sin_add_nat_mul_two_pi,cos_add_nat_mul_two_pi]

private theorem jetTwoEven (W : ℝ × ℝ → Points 7) (z : ℝ × ℝ) :
    jet W 2 (phaseNeg z) = jet W 2 z := by
  simp only [show phaseNeg z = -z from rfl,jet]
  have h := (iteratedFDeriv ℝ 2 W 0).map_smul_univ (fun _ => (-1:ℝ)) (fun _ => z)
  simpa using h

private theorem poleHorizontal (h : reducedPent invOne W P) (i : Fin 7) (hi : i.val < 2) :
    jet W 2 (1,0) i 1 = 0 ∧ jet W 2 (1,0) i 2 = 0 := by
  have hs : meridIndex i = i := by
    change (if i.val < 2 then i else pentRingIndex (5-(i.val-2))) = i
    exact if_pos hi
  have hr := congrArg (fun X : Points 7 => X i 1) (WMeridJet h 2 (1,0))
  have fix : meridPhase (1,0) = (1,0) := by simp [meridPhase]
  rw [fix] at hr
  have h1 : jet W 2 (1,0) i 1 = 0 := by
    simp [hs,turn,xyz] at hr
    linarith
  have ht := jetTangent h 1 (1,0) i
  have hh : i = 0 ∨ i = 1 := by
    rcases i with ⟨k,hk⟩
    norm_num at hi
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;> simp
  refine ⟨h1,?_⟩
  rcases hh with rfl|rfl <;> simpa [bipyramid,xyz,dotCoordinates] using ht

private theorem equatorIndex (i : Fin 7) (hi : ¬ i.val < 2) : i = pentRingIndex (i.val-2) := by
  apply Fin.ext
  change i.val = 2+(i.val-2)%5
  omega

theorem firstResponseZero {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h : reducedPent invOne W P) (z : ℝ × ℝ) : jet W 1 z = 0 := by
  funext i
  by_cases hi : i.val < 2
  · exact poleFirstZero h z i hi
  · rw [equatorIndex i hi]
    apply PiLp.ext
    intro k
    exact equatorFirstZero h z (i.val-2) k

/-- Symmetry restricts the second jet on the real ray to the two free
parameters in the paper's quartic response; no use is made of M613 itself. -/
theorem secondResponseForm {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h : reducedPent invOne W P) :
    ∃ p A : ℝ, jet W 2 (1,0) = (2:ℝ) • quarticResponse p A 1 := by
  obtain ⟨p,hp⟩ := seedAngularForm h
  let A := jet W 2 (1,0) 0 0 / 2
  have pole_x : jet W 2 (1,0) 1 0 = jet W 2 (1,0) 0 0 := by
    have e := congrArg (fun X : Points 7 => X 0 0) (WReflectJet h 2 (1,0))
    rw [jetTwoEven] at e
    simpa [reflectIndex,turn,xyz] using e.symm
  refine ⟨p,A,?_⟩
  funext i
  by_cases hi : i.val < 2
  · have h0 : jet W 2 (1,0) i 0 = 2*A := by
      have hh : i = 0 ∨ i = 1 := by
        rcases i with ⟨k,hk⟩
        norm_num at hi
        rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;> simp
      rcases hh with rfl|rfl
      · dsimp [A]; ring
      · rw [pole_x]; dsimp [A]; ring
    obtain ⟨h1,h2⟩ := poleHorizontal h i hi
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [quarticResponse,hi,xyz,h0,h1,h2]
  · rw [equatorIndex i hi]
    let j := i.val-2
    change jet W 2 (1,0) (pentRingIndex j) = (2:ℝ) • quarticResponse p A 1 (pentRingIndex j)
    rw [ringResponseVector h p hp j,responseRing,smul_smul]
    have e : 2*p*sin (θ j) = 2*(p*(1:ℝ)^2*sin (θ j)) := by ring
    rw [e]

end Sphere.Proofs.M613Work
