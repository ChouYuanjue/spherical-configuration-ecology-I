/-
Adapted for M625 by @inertia42 from the author's M618 (PR #834).
Source at 7332da86fa5c0746ad774e0751fe37cf3533492d, formal/SphereWork/M618/Stable.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/834
CC BY-NC 4.0, see LICENSE and NOTICE.md. This module is relocated to M625.
-/
import SphereWork.M625.Equatorial

/- Adapted from SphereWork/M615/Stable.lean at 153f82e, @qq290637843 (PR #809), CC BY-NC 4.0.
   Local version for the parameter-dependent M618 response. -/
namespace Sphere.Proofs.M625

open Sphere Sphere.Tasks Filter Real
open scoped RealInnerProductSpace Topology BigOperators

noncomputable section
variable {f : ℝ → ℝ}

theorem stableNear {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h : reducedPent f W P) : ∀ᶠ z in 𝓝 0, inStableBlock (W z) := by
  obtain ⟨_,_,_,d,hd,hm⟩ := h
  exact Metric.eventually_nhds_iff.mpr
    ⟨d,hd,fun z hz => (hm z (by simpa only [dist_zero_right] using hz)).1⟩

theorem stableJet {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h : reducedPent f W P) (n : ℕ) (z u : ℝ × ℝ) :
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

theorem horizontalFirstZero {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h : reducedPent f W P) (z : ℝ × ℝ) (j : ℕ) (k : Fin 3) (hk : k ≠ 2) :
    jet W 1 z (pentRingIndex j) k = 0 := by
  have hs := WReflectJet h 1 z
  have n0 := ringIndex_ne_zero j
  have n1 := ringIndex_ne_one j
  have he := congrArg (fun v => v (pentRingIndex j) k) hs
  rw [phaseNeg', jetOneLinear, map_neg] at he
  fin_cases k <;> try exact (hk rfl).elim
  all_goals
    simp [reflectIso_apply, reflectIndex, diagonalAction_apply, n0,n1,turn,xyz,
      Equiv.swap_apply_of_ne_of_ne, jetOneLinear] at he ⊢; linarith

end
end Sphere.Proofs.M625
