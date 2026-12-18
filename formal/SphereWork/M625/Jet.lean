/-
Adapted for M625 by @inertia42 from the author's M618 (PR #834).
Source at 7332da86fa5c0746ad774e0751fe37cf3533492d, formal/SphereWork/M618/Jet.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/834
CC BY-NC 4.0, see LICENSE and NOTICE.md. This module is relocated to M625.
-/
import SphereWork.M625.Local
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/- Adapted from SphereWork/M615/Jet.lean at 153f82e, @qq290637843 (PR #809), CC BY-NC 4.0.
   Local version for the parameter-dependent M618 response. -/
namespace Sphere.Proofs.M625

open Filter
open scoped Topology

noncomputable section

variable {V U F G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A directional higher differential of an analytic germ at the origin. -/
def jet (f : V → F) (n : ℕ) (v : V) : F := (iteratedFDeriv ℝ n f 0) (fun _ => v)

theorem jetCongr {f g : V → F} (h : f =ᶠ[𝓝 (0:V)] g) (n : ℕ) (v : V) :
    jet f n v = jet g n v := by
  unfold jet
  rw [(h.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds]

theorem jetIn [CompleteSpace F] {f : V → F} (ha : AnalyticAt ℝ f 0)
    (A : U →L[ℝ] V) (n : ℕ) (u : U) :
    jet (f ∘ A) n u = jet f n (A u) := by
  obtain ⟨p,hp⟩ := ha
  have hA : HasFPowerSeriesAt f p (A (0:U)) := by simpa using hp
  obtain ⟨r,hr⟩ := hA.compContinuousLinearMap (u := A)
  obtain ⟨s,hs⟩ := hp
  unfold jet
  rw [← hr.factorial_smul u n, ← hs.factorial_smul (A u) n]; rfl

theorem jetOut [CompleteSpace F] {f : V → F} (ha : AnalyticAt ℝ f 0)
    (B : F →L[ℝ] G) (n : ℕ) (v : V) :
    jet (B ∘ f) n v = B (jet f n v) := by
  unfold jet
  rw [B.iteratedFDeriv_comp_left (ha.contDiffAt (n := n)) (by rfl : (n : WithTop ℕ∞) ≤ n)]; rfl

end

end Sphere.Proofs.M625
