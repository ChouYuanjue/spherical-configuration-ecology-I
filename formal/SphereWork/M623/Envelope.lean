/-
Adapted for M623 by @inertia42 from the author's M622 (PR #852).
Source at 7a5cc2d39c88a6b812c0f5310a567fbaccf1192c, formal/SphereWork/M622/Envelope.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/852
CC BY-NC 4.0, see LICENSE and NOTICE.md. The envelope formula is extended to arbitrary derivative order.
-/
import SphereWork.M623.Origin

/-!
# First-order envelope identity

Differentiating the minimized energy with respect to λ leaves only the
explicit perturbation. The derivative of the stable variable pairs with
the vanishing stable gradient.
-/

namespace Sphere.Proofs.M623
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

def rayValue (hm : M610) (u : Plane) (x : Param × ℝ) := value hm (rayKey u x)

def rayJet (hm : M610) (u : Plane) := radial 10 (rayValue hm u)

theorem rayValue_smooth (hm : M610) (u : Plane) :
    ContDiffAt ℝ ∞ (rayValue hm u) 0 := by
  have hv : ContDiffAt ℝ ∞ (value hm) (rayKey u 0) := by rw [rayKey_zero]; exact value_smooth hm
  exact hv.comp _ (rayKey_smooth u).contDiffAt

set_option maxHeartbeats 550000 in
private theorem envelope_at (hm : M610) (z : Plane)
    (hs : force ((0,z),branch hm (0,z)) = 0)
    (hd : DifferentiableAt ℝ scaled ((0,z),branch hm (0,z)))
    (hb : DifferentiableAt ℝ (branch hm) (0,z))
    (he : DifferentiableAt ℝ extra ((0,z),branch hm (0,z))) :
    HasDerivAt (fun a : ℝ => value hm ((0,a),z))
      (extra ((0,z),branch hm (0,z))) 0 := by
  let v := fun a : ℝ => branch hm ((0,a),z)
  have hv : DifferentiableAt ℝ v 0 :=
    hb.comp 0 (show DifferentiableAt ℝ (fun a : ℝ => (((0:ℝ),a),z)) 0 by fun_prop)
  have hcore : HasDerivAt (fun a => core ((0,z),v a)) 0 0 := by
    have h₁ := force_deriv hd
    rw [hs] at h₁
    have h₂ := h₁.comp_hasDerivAt 0 (f := v) hv.hasDerivAt
    change HasDerivAt (fun a => core ((0,z),v a) + 0 * extra ((0,z),v a)) 0 0 at h₂
    simpa only [zero_mul,add_zero] using h₂
  have hc : DifferentiableAt ℝ (fun a => (((0:ℝ),z),v a)) 0 := by fun_prop
  have he' : DifferentiableAt ℝ extra (((0:ℝ),z),v 0) := he
  have hextra := he'.comp 0 (f := fun a => (((0:ℝ),z),v a)) hc
  have hsum := hcore.add ((hasDerivAt_id' 0).mul hextra.hasDerivAt)
  simp only [zero_mul,add_zero,one_mul,zero_add] at hsum
  exact hsum

theorem envelope (hm : M610) :
    ∀ᶠ z in 𝓝 (0 : Plane), HasDerivAt (fun a : ℝ => value hm ((0,a),z))
      (extra ((0,z),branch hm (0,z))) 0 := by
  have ht : Tendsto (fun z : Plane => ((0:Param),z)) (𝓝 0) (𝓝 (0:Key)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hproj : Tendsto project (𝓝 0) (𝓝 0) :=
    (show Continuous project by unfold project; fun_prop).tendsto 0
  have hb : ContDiffAt ℝ 1 (branch hm) 0 := (branch_smooth hm).of_le (by simp)
  have he : ContDiffAt ℝ 1 extra 0 := extra_smooth.of_le (by simp)
  have hg := (graph_limit hm).comp ht
  filter_upwards [ht.eventually (branch_stationary hm),hg.eventually scaled_diff,
    ht.eventually (hb.eventually (by simp)),(hproj.comp hg).eventually (he.eventually (by simp))]
    with z hs hd hb he
  exact envelope_at hm z hs hd (hb.differentiableAt one_ne_zero) (he.differentiableAt one_ne_zero)

theorem jet_response (hm : M610) (u : Plane) (k : ℕ) :
    HasDerivAt (fun a : ℝ => radial k (rayValue hm u) (0,a))
      (iteratedDeriv k (fun r : ℝ => extra (rayChart hm u (0,r))) 0) 0 := by
  let p := fun t : ℝ × ℝ => (((0:ℝ),t.1),t.2)
  have hf : ContDiffAt ℝ ∞ (rayValue hm u) (p 0) := rayValue_smooth hm u
  have hg : ContDiffAt ℝ ∞ (rayValue hm u ∘ p) (0,0) :=
    hf.comp _ (show ContDiffAt ℝ ∞ p 0 by unfold p; fun_prop)
  have h := radial_deriv k hg
  have he : (fun r => deriv (fun a => (rayValue hm u ∘ p) (a,r)) 0) =ᶠ[𝓝 0]
      (fun r => extra (rayChart hm u (0,r))) := by
    have ht : Tendsto (fun r : ℝ => r • u) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous fun r : ℝ => r • u by fun_prop).tendsto 0
    filter_upwards [ht.eventually (envelope hm)] with r hr using hr.deriv
  rw [he.iteratedDeriv_eq k] at h
  exact h

end
end Sphere.Proofs.M623
