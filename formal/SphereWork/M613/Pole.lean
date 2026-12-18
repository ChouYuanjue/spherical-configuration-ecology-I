import SphereWork.M613.First
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace Sphere.Proofs.M613Work
open Sphere Sphere.Tasks Filter Real
open scoped RealInnerProductSpace Topology BigOperators

theorem jetTangent {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h : reducedPent invOne W P) (n : ℕ) (z : ℝ × ℝ) :
    Tangent bipyramid (jet W (n+1) z) := by
  intro i
  let B : Points 7 →L[ℝ] ℝ := (innerSL ℝ (bipyramid i)).comp (pointCLM i)
  have H : (B ∘ W) =ᶠ[𝓝 (0 : ℝ × ℝ)] (fun _ => 0) := by
    filter_upwards [stableNear h] with y hy
    exact hy.1.1 i
  have e := jetCongr H (n+1) z
  rw [jetOut h.2.1] at e
  simpa [B, pointCLM, jet, iteratedFDeriv_succ_const] using e

theorem jetRotationalOrthogonal {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h : reducedPent invOne W P) (n : ℕ) (z : ℝ × ℝ)
    (v : Points 7) (hv : Rotational bipyramid v) :
    (∑ i : Fin 7, ⟪jet W (n+1) z i,v i⟫) = 0 := by
  let B : Points 7 →L[ℝ] ℝ := ∑ i : Fin 7, (innerSL ℝ (v i)).comp (pointCLM i)
  have eB (X : Points 7) : B X = ∑ i : Fin 7, ⟪X i,v i⟫ := by
    simp [B, pointCLM, real_inner_comm]
  have H : (B ∘ W) =ᶠ[𝓝 (0 : ℝ × ℝ)] (fun _ => 0) := by
    filter_upwards [stableNear h] with y hy
    exact (eB _).trans (hy.1.2 v hv)
  have e := jetCongr H (n+1) z
  rw [jetOut h.2.1,eB] at e
  simpa [jet] using e

theorem fullStableJet {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h : reducedPent invOne W P) (n : ℕ) (z : ℝ × ℝ) :
    inStableBlock (jet W (n+1) z) :=
  ⟨⟨jetTangent h n z,fun v hv => jetRotationalOrthogonal h n z v hv⟩,stableJet h n z⟩

private theorem phaseTrace (a : ℝ) (z : ℝ × ℝ) :
    phaseTurn a (phaseTurn a z) + z = (2*cos a) • phaseTurn a z := by
  apply Prod.ext
  · simp [phaseTurn]
    linear_combination -z.1 * cos_sq_add_sin_sq a
  · simp [phaseTurn]
    linear_combination -z.2 * cos_sq_add_sin_sq a

private theorem spinTraceX (v : E) :
    (spinIso (spinIso v)) 0 + v 0 = (2*cos step) * (spinIso v) 0 := by
  simp [turn,xyz]
  linear_combination -(v 0) * cos_sq_add_sin_sq step

private theorem spinTraceY (v : E) :
    (spinIso (spinIso v)) 1 + v 1 = (2*cos step) * (spinIso v) 1 := by
  simp [turn,xyz]
  linear_combination -(v 1) * cos_sq_add_sin_sq step

private theorem cosWeightNe : cos (2*step) - cos step ≠ 0 := by
  apply ne_of_lt
  have h : cos (2*step) < cos step := by
    apply cos_lt_cos_of_nonneg_of_le_pi
    · unfold step; positivity
    · unfold step; linarith [pi_pos]
    · unfold step; linarith [pi_pos]
  linarith

/-- There is no nonzero first-order linear intertwiner from the second
harmonic on the parameter plane to the first harmonic on either pole. -/
theorem poleFirstZero {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h : reducedPent invOne W P) (z : ℝ × ℝ) (i : Fin 7) (hi : i.val < 2) :
    jet W 1 z i = 0 := by
  let R := phaseTurn (2*step)
  let v := jet W 1 z i
  have hs : spinIndex i = i := by
    change (if i.val < 2 then i else pentRingIndex (i.val-2+4)) = i
    exact if_pos hi
  have hs' (q : ℝ × ℝ) : jet W 1 (R q) i = spinIso (jet W 1 q i) := by
    have e := congrArg (fun a : Points 7 => a i) (WSpinJet h 1 q)
    simpa only [diagonalAction_apply,hs] using e
  have htrace : jet W 1 (R (R z)) i + jet W 1 z i =
      (2*cos (2*step)) • jet W 1 (R z) i := by
    have e := congrArg (fun q : ℝ × ℝ => fderiv ℝ W 0 q i) (phaseTrace (2*step) z)
    simpa [R,jetOneLinear] using e
  rw [hs',hs'] at htrace
  change spinIso (spinIso v) + v = (2*cos (2*step)) • spinIso v at htrace
  have hx := congrArg (fun a : E => a 0) htrace
  have hy := congrArg (fun a : E => a 1) htrace
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at hx hy
  have hzeroX : (cos (2*step)-cos step)*(spinIso v) 0 = 0 := by
    have H := spinTraceX v
    linear_combination (H-hx)/2
  have hzeroY : (cos (2*step)-cos step)*(spinIso v) 1 = 0 := by
    have H := spinTraceY v
    linear_combination (H-hy)/2
  have hz : v 2 = 0 := by
    have ht := jetTangent h 0 z i
    change ⟪bipyramid i,v⟫ = 0 at ht
    have hh : i = 0 ∨ i = 1 := by
      rcases i with ⟨k,hk⟩
      norm_num at hi
      rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;> simp
    rcases hh with rfl|rfl <;> simpa [bipyramid,xyz,dotCoordinates] using ht
  have hzero : spinIso v = 0 := by
    apply PiLp.ext
    intro j
    fin_cases j
    · exact (mul_eq_zero.mp hzeroX).resolve_left cosWeightNe
    · exact (mul_eq_zero.mp hzeroY).resolve_left cosWeightNe
    · simpa [turn,xyz] using hz
  exact spinIso.injective (hzero.trans spinIso.map_zero.symm)

end Sphere.Proofs.M613Work
