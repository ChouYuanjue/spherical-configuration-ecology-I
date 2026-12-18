/- Shared noncircular slice/jet lemmas adapted from the M615 collaborator
   (GPT-6.2 Astra / ultra, source cdb883f). Repository license CC BY-NC 4.0. -/
import SphereWork.M613.Equatorial

namespace Sphere.Proofs.M613Work

open Sphere Sphere.Tasks Filter Real
open scoped RealInnerProductSpace Topology BigOperators

noncomputable section

theorem stableNear {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h : reducedPent invOne W P) : ∀ᶠ z in 𝓝 0, inStableBlock (W z) := by
  obtain ⟨_,_,_,d,hd,hm⟩ := h
  exact Metric.eventually_nhds_iff.mpr
    ⟨d,hd,fun z hz => (hm z (by simpa only [dist_zero_right] using hz)).1⟩

theorem jetRadialZero {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h : reducedPent invOne W P) (n : ℕ) (z : ℝ × ℝ) (j : ℕ) :
    xyRadial j (jet W (n+1) z (pentRingIndex j)) = 0 := by
  let B : Points 7 →L[ℝ] ℝ :=
    (innerSL ℝ (bipyramid (pentRingIndex j))).comp (pointCLM (pentRingIndex j))
  have H : (B ∘ W) =ᶠ[𝓝 (0 : ℝ × ℝ)] (fun _ => 0) := by
    filter_upwards [stableNear h] with y hy
    exact hy.1.1 (pentRingIndex j)
  have e := jetCongr H (n+1) z
  rw [jetOut h.2.1] at e
  simp only [jet,iteratedFDeriv_succ_const,ContinuousMultilinearMap.zero_apply] at e
  change ⟪bipyramid (pentRingIndex j),jet W (n+1) z (pentRingIndex j)⟫ = 0 at e
  simpa [ringPoint, dotCoordinates, xyRadial, xyz] using e

theorem stableJet {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h : reducedPent invOne W P) (n : ℕ) (z u : ℝ × ℝ) :
    (∑ i : Fin 7, ⟪jet W (n+1) z i,criticalMode u i⟫) = 0 := by
  let B : Points 7 →L[ℝ] ℝ := ∑ i : Fin 7,
    (innerSL ℝ (criticalMode u i)).comp (pointCLM i)
  have eB (X : Points 7) : B X = ∑ i : Fin 7, ⟪X i,criticalMode u i⟫ := by
    simp [B, pointCLM, real_inner_comm]
  have H : (B ∘ W) =ᶠ[𝓝 (0 : ℝ × ℝ)] (fun _ => 0) := by
    filter_upwards [stableNear h] with z hz
    exact (eB _).trans (hz.2 u)
  have e := jetCongr H (n+1) z
  rw [jetOut h.2.1,eB] at e
  simpa [jet] using e

theorem jetOneLinear (W : ℝ × ℝ → Points 7) (z : ℝ × ℝ) :
    jet W 1 z = fderiv ℝ W 0 z := by
  simp [jet, iteratedFDeriv_one_apply]

private theorem phaseNeg' (z : ℝ × ℝ) : phaseNeg z = -z := rfl

private theorem jetEven {W : ℝ × ℝ → Points 7} (z : ℝ × ℝ) :
    jet W 2 (phaseNeg z) = jet W 2 z := by
  simp only [phaseNeg',jet]
  have h := (iteratedFDeriv ℝ 2 W 0).map_smul_univ
    (fun _ => (-1:ℝ)) (fun _ => z)
  simpa using h

theorem horizontalFirstZero {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h : reducedPent invOne W P) (z : ℝ × ℝ) (j : ℕ) (k : Fin 3) (hk : k ≠ 2) :
    jet W 1 z (pentRingIndex j) k = 0 := by
  have hs := WReflectJet h 1 z
  have n0 := ringIndex_ne_zero j
  have n1 := ringIndex_ne_one j
  have he := congrArg (fun v => v (pentRingIndex j) k) hs
  rw [phaseNeg', jetOneLinear, map_neg] at he
  fin_cases k <;> try exact (hk rfl).elim
  all_goals
    simp [reflectIso_apply, reflectIndex, diagonalAction_apply, n0,n1,turn,xyz,
      Equiv.swap_apply_of_ne_of_ne, jetOneLinear] at he ⊢ <;> linarith

theorem verticalSecondZero {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h : reducedPent invOne W P) (z : ℝ × ℝ) (j : ℕ) :
    height (jet W 2 z (pentRingIndex j)) = 0 := by
  have n0 := ringIndex_ne_zero j
  have n1 := ringIndex_ne_one j
  have ev := congrArg (fun v : Points 7 => height (v (pentRingIndex j))) (WReflectJet h 2 z)
  rw [jetEven] at ev
  simp [height, reflectIso_apply, reflectIndex, diagonalAction_apply, n0,n1,turn,xyz,
    Equiv.swap_apply_of_ne_of_ne] at ev
  simpa [height] using (show jet W 2 z (pentRingIndex j) 2 = 0 by linarith)

end

end Sphere.Proofs.M613Work
