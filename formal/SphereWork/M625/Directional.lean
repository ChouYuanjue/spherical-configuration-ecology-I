/-
Adapted for M625 by @inertia42 from the author's M618 (PR #834).
Source at 7332da86fa5c0746ad774e0751fe37cf3533492d, formal/SphereWork/M618/Directional.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/834
CC BY-NC 4.0, see LICENSE and NOTICE.md. This module is relocated to M625.
-/
import SphereWork.M625.Symmetry
import SphereWork.M625.Jet

/- Adapted from SphereWork/M615/Directional.lean at 153f82e, @qq290637843 (PR #809), CC BY-NC 4.0.
   Local version for the parameter-dependent M618 response. -/
namespace Sphere.Proofs.M625

open Sphere Sphere.Tasks Filter Real
open scoped Topology

noncomputable section
variable {f : ℝ → ℝ}

def pointCLM (i : Fin 7) : Points 7 →L[ℝ] E :=
  ContinuousLinearMap.proj i

def diagonalCLM (Q : O) (σ : Equiv.Perm (Fin 7)) : Points 7 →L[ℝ] Points 7 :=
  ContinuousLinearMap.pi fun i =>
    Q.toContinuousLinearEquiv.toContinuousLinearMap.comp (pointCLM (σ i))

@[simp] theorem diagonalCLM_apply (Q : O) (σ : Equiv.Perm (Fin 7)) (X : Points 7) :
    diagonalCLM Q σ X = diagonalAction Q σ X := rfl

def phaseCLM (a : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let p := ContinuousLinearMap.fst ℝ ℝ ℝ
  let q := ContinuousLinearMap.snd ℝ ℝ ℝ
  ((cos a) • p - (sin a) • q).prod ((sin a) • p + (cos a) • q)

@[simp] theorem phaseCLM_apply (a : ℝ) (z : ℝ × ℝ) :
    phaseCLM a z = phaseTurn a z := rfl

def phaseNegCLM : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  -ContinuousLinearMap.id ℝ (ℝ × ℝ)

@[simp] theorem phaseNegCLM_apply (z : ℝ × ℝ) : phaseNegCLM z = phaseNeg z := rfl

theorem WSpinJet {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h : reducedPent f W P) (n : ℕ) (z : ℝ × ℝ) :
    jet W n (phaseTurn (2*step) z) = diagonalAction spinIso spinIndex (jet W n z) := by
  have h0 : phaseTurn (2*step) 0 = 0 := by
    rw [← phaseCLM_apply]
    exact map_zero _
  have hfun : (⇑(phaseCLM (2*step)) : (ℝ × ℝ) → (ℝ × ℝ)) =
      ⇑(phaseTurn (2*step)) := funext (phaseCLM_apply (2*step))
  have hc : ContinuousAt (phaseTurn (2*step)) 0 := by
    rw [← hfun]
    exact (phaseCLM (2*step)).continuous.continuousAt
  have H := localGeometricEqv h (phaseTurn (2*step)) h0 hc spinFix spinCritical
  have H' : (W ∘ phaseCLM (2*step)) =ᶠ[𝓝 (0 : ℝ × ℝ)]
      (diagonalCLM spinIso spinIndex ∘ W) := by
    filter_upwards [H] with y hy
    simpa only [Function.comp_apply, phaseCLM_apply, diagonalCLM_apply] using hy
  have J := jetCongr H' n z
  rw [jetIn h.2.1,jetOut h.2.1] at J
  simpa only [phaseCLM_apply,diagonalCLM_apply] using J

theorem WReflectJet {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (h : reducedPent f W P) (n : ℕ) (z : ℝ × ℝ) :
    jet W n (phaseNeg z) = diagonalAction reflectIso reflectIndex (jet W n z) := by
  have h0 : phaseNeg 0 = 0 := by
    rw [← phaseNegCLM_apply]
    exact map_zero _
  have hfun : (⇑phaseNegCLM : (ℝ × ℝ) → (ℝ × ℝ)) = ⇑phaseNeg :=
    funext phaseNegCLM_apply
  have hc : ContinuousAt phaseNeg 0 := by
    rw [← hfun]
    exact phaseNegCLM.continuous.continuousAt
  have H := localGeometricEqv h phaseNeg h0 hc reflectFix reflectCritical
  have H' : (W ∘ phaseNegCLM) =ᶠ[𝓝 (0 : ℝ × ℝ)] (diagonalCLM reflectIso reflectIndex ∘ W) := by
    filter_upwards [H] with y hy
    simpa only [Function.comp_apply, phaseNegCLM_apply, diagonalCLM_apply] using hy
  have J := jetCongr H' n z
  rw [jetIn h.2.1,jetOut h.2.1] at J
  simpa only [phaseNegCLM_apply,diagonalCLM_apply] using J

end
end Sphere.Proofs.M625
