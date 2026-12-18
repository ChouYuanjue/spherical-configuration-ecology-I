/-
Adapted for M623 by @inertia42 from the author's M622 (PR #852).
Source at 7a5cc2d39c88a6b812c0f5310a567fbaccf1192c, formal/SphereWork/M622/Origin.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/852
CC BY-NC 4.0, see LICENSE and NOTICE.md. The namespace and imports have been relocated.
-/
import SphereWork.M623.Rays

/-! # Identification of the quadratic limit on the ring -/

namespace Sphere.Proofs.M623
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

theorem no_tuning (L : ℝ) : tunedPent L 0 0 = invOne := by
  funext u
  simp [tunedPent,balancePent]

theorem zero_param_limit : Tendsto (fun h : ℝ => param h 0) (𝓝[>] 0) (𝓝 0) := by
  have h := (show Continuous fun t : ℝ => param t 0 by unfold param; fun_prop).tendsto 0
  rw [show param 0 0 = 0 by simp [param]] at h
  exact h.mono_left nhdsWithin_le_nhds

theorem ring_origin (hm : M610) (hsplit : M615)
    {W₀ : Plane → V} {P₀ : Plane → ℝ} (hw : reducedPent invOne W₀ P₀)
    (i : Fin 5) (k : ℕ) (hk : k = 1 ∨ k = 2) (φ : ℝ) :
    radial 2 (lineSecond hm (axis φ) (pentRingIndex i.val)
      (pentRingIndex (i.val+k))) 0 = 2*ringSecond i.val k φ := by
  let j := pentRingIndex i.val
  let l := pentRingIndex (i.val+k)
  have he := ring_agreement hm (axis φ) (i := j) (j := l) (Nat.le_add_right _ _)
    (Nat.le_add_right _ _)
  have hlim := (ring_continuous hm (axis φ) j l).tendsto.comp zero_param_limit
  apply tendsto_nhds_unique hlim
  apply tendsto_const_nhds.congr'
  filter_upwards [zero_param_limit.eventually he,self_mem_nhdsWithin] with h hh hp
  have hu : 0 < h := hp
  have hr : reducedPent (tunedPent (h^2)⁻¹ 0 0) W₀ P₀ := by rw [no_tuning]; exact hw
  have hsame : iteratedDeriv 2 (alongEdge W₀ (axis φ) j l) 0 = 2*ringSecond i.val k φ :=
    hsplit.2.2 W₀ P₀ hw i k hk φ
  exact hsame.symm.trans (hh h 0 hu.ne' rfl W₀ P₀ hr)

theorem ring_germ (hm : M610) (hsplit : M615)
    {W₀ : Plane → V} {P₀ : Plane → ℝ} (hw : reducedPent invOne W₀ P₀)
    (i : Fin 5) (k : ℕ) (hk : k = 1 ∨ k = 2) (φ : ℝ) :
    ∀ᶠ r in 𝓝 (0 : ℝ), lineSecond hm (axis φ) (pentRingIndex i.val)
      (pentRingIndex (i.val+k)) (0,r) = ringSecond i.val k φ * r^2 := by
  let j := pentRingIndex i.val
  let l := pentRingIndex (i.val+k)
  obtain ⟨A,hA⟩ := flat_quadratic hm (axis φ) j l
  have he : (fun r => lineSecond hm (axis φ) j l (0,r)) =ᶠ[𝓝 0]
      fun r => A * r^2 := hA
  have h₁ := ring_origin hm hsplit hw i k hk φ
  change iteratedDeriv 2 (fun r => lineSecond hm (axis φ) j l (0,r)) 0 =
    2*ringSecond i.val k φ at h₁
  rw [he.iteratedDeriv_eq 2,iteratedDeriv_const_mul_field,iteratedDeriv_fun_pow_zero] at h₁
  norm_num [Nat.factorial] at h₁
  have ha : A = ringSecond i.val k φ := by linarith
  rw [← ha]
  exact he

end
end Sphere.Proofs.M623
