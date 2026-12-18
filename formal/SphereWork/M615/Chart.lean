import SphereWork.M615.Second
import SphereWork.M615.ScalarJet

namespace Sphere.Proofs.M615Work

open Sphere Sphere.Tasks Filter Real
open scoped RealInnerProductSpace Topology BigOperators

noncomputable section

def phaseLine (φ t : ℝ) : ℝ × ℝ := (t*cos φ,t*sin φ)

def ringRate (j : ℕ) (φ : ℝ) : ℝ := cos (2*θ j-φ)

def eqNormal : E := xyz 0 0 1

def ringTangent (j : ℕ) : E := xyz (-sin (θ j)) (cos (θ j)) 0

def ringAcc (j : ℕ) (φ : ℝ) : E :=
  (2*responseCoefficient*sin (2*φ-4*θ j)) • ringTangent j

private theorem line_as_smul (φ t : ℝ) :
    phaseLine φ t = t • (cos φ,sin φ) := rfl

private theorem ScalarJet_linear (a : ℝ) : ScalarJet (fun t => t*a) 0 a 0 := by
  have Ha : deriv (fun t : ℝ => t*a) = fun _ => a := by
    funext t
    simpa using ((hasDerivAt_id t).mul_const a).deriv
  refine ⟨analyticAt_id.mul analyticAt_const, by simp, ?_, ?_⟩ <;> simp [Ha]

private theorem modeLine (φ t : ℝ) (j : ℕ) :
    criticalMode (phaseLine φ t) (pentRingIndex j) =
      (t*ringRate j φ) • eqNormal := by
  rw [modePoint]
  apply PiLp.ext
  intro k
  fin_cases k <;> simp [phaseLine, ringRate, eqNormal, xyz, cos_sub] <;> ring

private theorem modeComponentJet (φ : ℝ) (j : ℕ) (k : Fin 3) :
    ScalarJet (fun t => criticalMode (phaseLine φ t) (pentRingIndex j) k)
      0 (ringRate j φ*eqNormal k) 0 := by
  have J := ScalarJet_linear (ringRate j φ*eqNormal k)
  convert J using 1
  funext t
  rw [modeLine]
  simp [mul_assoc]

private theorem responseComponentJet {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (hM613 : M613) (h : reducedPent invOne W P) (φ : ℝ) (j : ℕ) (k : Fin 3) :
    ScalarJet (fun t => W (phaseLine φ t) (pentRingIndex j) k) 0 0 (ringAcc j φ k) := by
  let A : ℝ →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight (cos φ,sin φ)
  let B := componentCLM (pentRingIndex j) k
  have han : AnalyticAt ℝ (fun t => W (phaseLine φ t) (pentRingIndex j) k) 0 := by
    have h₀ : AnalyticAt ℝ W (A 0) := by simpa using h.2.1
    have hout : AnalyticAt ℝ (⇑B) (W (A 0)) := B.analyticAt (W (A 0))
    have hc : AnalyticAt ℝ ((B ∘ W) ∘ A) 0 := (hout.comp h₀).comp (A.analyticAt 0)
    have he : ((B ∘ W) ∘ A) = (fun t => W (phaseLine φ t) (pentRingIndex j) k) := by
      funext t
      rfl
    rwa [← he]
  have e1 := WCoordLine h 1 (cos φ,sin φ) (pentRingIndex j) k
  have e2 := WCoordLine h 2 (cos φ,sin φ) (pentRingIndex j) k
  have hz : phaseLine φ 0 = 0 := by
    change ((0:ℝ)*cos φ,(0:ℝ)*sin φ) = (0,0)
    simp
  refine ⟨han,?_,?_,?_⟩
  · change W (phaseLine φ 0) (pentRingIndex j) k = 0
    rw [hz,h.1] <;> simp
  · rw [← iteratedDeriv_one]
    simpa only [line_as_smul] using e1.trans (equatorFirstZero h (cos φ,sin φ) j k)
  · rw [← second_eq_iterated]
    simpa only [line_as_smul, ringAcc, ringTangent] using
      e2.trans (congrArg (fun e : E => e k) (ringSecondVector hM613 h j φ))

private def chartInput (W : ℝ × ℝ → Points 7) (φ t : ℝ) (j : ℕ) : E :=
  criticalMode (phaseLine φ t) (pentRingIndex j) + W (phaseLine φ t) (pentRingIndex j)

private theorem inputComponentJet {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (hM613 : M613) (h : reducedPent invOne W P) (φ : ℝ) (j : ℕ) (k : Fin 3) :
    ScalarJet (fun t => chartInput W φ t j k) 0 (ringRate j φ*eqNormal k) (ringAcc j φ k) := by
  simpa [chartInput] using (modeComponentJet φ j k).add (responseComponentJet hM613 h φ j k)

private theorem inputQuadJet {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (hM613 : M613) (h : reducedPent invOne W P) (φ : ℝ) (j : ℕ) :
    ScalarJet (fun t => ‖chartInput W φ t j‖^2) 0 0 (2*(ringRate j φ)^2) := by
  let H := inputComponentJet hM613 h φ j
  have t0 := (H 0).mul (H 0)
  have t1 := (H 1).mul (H 1)
  have t2 := (H 2).mul (H 2)
  have out := (t0.add t1).add t2
  have expand (t : ℝ) : ‖chartInput W φ t j‖^2 =
      chartInput W φ t j 0*chartInput W φ t j 0 +
      chartInput W φ t j 1*chartInput W φ t j 1 +
      chartInput W φ t j 2*chartInput W φ t j 2 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
    simp [Real.norm_eq_abs,sq_abs,sq]
  convert out using 1 <;> simp [expand,eqNormal,xyz] <;> ring

def chartAcc (j : ℕ) (φ : ℝ) : E :=
  (-4*(ringRate j φ)^2) • bipyramid (pentRingIndex j) + (2 : ℝ) • ringAcc j φ

theorem chartComponentJet {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (hM613 : M613) (h : reducedPent invOne W P) (φ : ℝ) (j : ℕ) (k : Fin 3) :
    ScalarJet (fun t => pentChart (phaseLine φ t) (W (phaseLine φ t)) (pentRingIndex j) k)
      (bipyramid (pentRingIndex j) k) (2*ringRate j φ*eqNormal k) (chartAcc j φ k) := by
  have out := scalarChart (inputQuadJet hM613 h φ j) (inputComponentJet hM613 h φ j k)
    (c := bipyramid (pentRingIndex j) k)
  have hcurve :
      (fun t => pentChart (phaseLine φ t) (W (phaseLine φ t)) (pentRingIndex j) k) =
        (fun t => (1+‖chartInput W φ t j‖^2)⁻¹ *
          ((1-‖chartInput W φ t j‖^2)*bipyramid (pentRingIndex j) k +
            2*chartInput W φ t j k)) := by
    funext t
    simp [pentChart,chartInput] <;> ring
  have hvel : 2*ringRate j φ*eqNormal k = 2*(ringRate j φ*eqNormal k) := by ring
  have hacc : chartAcc j φ k =
      -2*(2*ringRate j φ^2)*bipyramid (pentRingIndex j) k+2*ringAcc j φ k := by
    change (-4*(ringRate j φ)^2)*bipyramid (pentRingIndex j) k + 2*ringAcc j φ k = _
    ring
  rw [hcurve,hvel,hacc]
  exact out

theorem chartEdgeSecond {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (hM613 : M613) (h : reducedPent invOne W P) (φ : ℝ) (i j : ℕ) :
    iteratedDeriv 2 (fun t : ℝ =>
      ⟪pentChart (phaseLine φ t) (W (phaseLine φ t)) (pentRingIndex i),
        pentChart (phaseLine φ t) (W (phaseLine φ t)) (pentRingIndex j)⟫) 0 =
      ⟪chartAcc i φ,bipyramid (pentRingIndex j)⟫ +
        8*ringRate i φ*ringRate j φ + ⟪bipyramid (pentRingIndex i),chartAcc j φ⟫ := by
  let H := chartComponentJet hM613 h φ
  have t0 := (H i 0).mul (H j 0)
  have t1 := (H i 1).mul (H j 1)
  have t2 := (H i 2).mul (H j 2)
  have all := ((t0.add t1).add t2).second
  simp_rw [dotCoordinates]
  rw [second_eq_iterated,all]
  simp [eqNormal,xyz]
  ring

end

end Sphere.Proofs.M615Work
