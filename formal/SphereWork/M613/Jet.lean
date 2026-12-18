/- Shared noncircular slice/jet lemmas adapted from the M615 collaborator
   (GPT-6.2 Astra / ultra, source cdb883f). Repository license CC BY-NC 4.0. -/
import SphereWork.M613.Local
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

namespace Sphere.Proofs.M613Work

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
  rw [← hr.factorial_smul u n, ← hs.factorial_smul (A u) n] <;> rfl

theorem jetOut [CompleteSpace F] {f : V → F} (ha : AnalyticAt ℝ f 0)
    (B : F →L[ℝ] G) (n : ℕ) (v : V) :
    jet (B ∘ f) n v = B (jet f n v) := by
  unfold jet
  rw [B.iteratedFDeriv_comp_left (ha.contDiffAt (n := n)) (by rfl : (n : WithTop ℕ∞) ≤ n)] <;> rfl

/-- The scalar parameter along a line and the vector differential agree. -/
theorem lineJet [CompleteSpace F] {f : V → F} (ha : AnalyticAt ℝ f 0)
    (n : ℕ) (v : V) :
    iteratedDeriv n (fun (r : ℝ) => f (r • v)) 0 = jet f n v := by
  let A : ℝ →L[ℝ] V := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hA (r : ℝ) : A r = r • v := rfl
  rw [iteratedDeriv_eq_iteratedFDeriv]
  change jet (f ∘ A) n 1 = jet f n v
  rw [jetIn ha]
  simp [hA]

end

end Sphere.Proofs.M613Work
