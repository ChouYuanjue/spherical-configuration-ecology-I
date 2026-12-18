/-
Adapted for M623 by @inertia42 from the author's M622 (PR #852).
Source at 7a5cc2d39c88a6b812c0f5310a567fbaccf1192c, formal/SphereWork/M622/Rays.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/852
CC BY-NC 4.0, see LICENSE and NOTICE.md. The namespace and imports have been relocated.
-/
import SphereWork.M623.FlatBranch
import SphereWork.M623.Partial
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

/-! # Ring coefficients as continuous functions of (h, λ) -/

namespace Sphere.Proofs.M623
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

def axis (φ : ℝ) : Plane := (Real.cos φ,Real.sin φ)

def rayKey (u : Plane) (x : Param × ℝ) : Key := (x.1,x.2 • u)

def rayChart (hm : M610) (u : Plane) (x : Param × ℝ) : Chart :=
  ((x.1.1,x.2 • u),branch hm (rayKey u x))

def lineSecond (hm : M610) (u : Plane) (i j : I) (x : Param × ℝ) :=
  second (rayChart hm u x) i j

def alongEdge (W : Plane → V) (u : Plane) (i j : I) (r : ℝ) :=
  let X := pentChart (r • u) (W (r • u))
  ⟪X i,X j⟫

theorem rayKey_zero (u : Plane) : rayKey u 0 = 0 := by simp [rayKey]

theorem rayKey_smooth (u : Plane) : ContDiff ℝ ∞ (rayKey u) := by unfold rayKey; fun_prop

theorem rayChart_zero (hm : M610) (u : Plane) : rayChart hm u 0 = 0 := by
  simp [rayChart,rayKey_zero,branch_zero]

theorem rayChart_smooth (hm : M610) (u : Plane) : ContDiffAt ℝ ∞ (rayChart hm u) 0 := by
  have hb : ContDiffAt ℝ ∞ (branch hm) (rayKey u 0) := by rw [rayKey_zero]; exact branch_smooth hm
  exact (show ContDiffAt ℝ ∞ (fun x : Param × ℝ => (x.1.1,x.2 • u)) 0 by fun_prop).prodMk
    (hb.comp _ (rayKey_smooth u).contDiffAt)

theorem lineSecond_smooth (hm : M610) (u : Plane) (i j : I) :
    ContDiffAt ℝ ∞ (lineSecond hm u i j) 0 :=
  (second_smooth i j).contDiffAt.comp 0 (rayChart_smooth hm u)

theorem ring_continuous (hm : M610) (u : Plane) (i j : I) :
    ContinuousAt (radial 2 (lineSecond hm u i j)) 0 :=
  (radial_smooth 2 (x := (0 : Param)) (lineSecond_smooth hm u i j)).continuousAt

private theorem pullback_second {F G : ℝ → ℝ} {h b : ℝ} (hh : h ≠ 0)
    (hf : ContDiffAt ℝ 2 F 0)
    (he : G =ᶠ[𝓝 0] fun r => b + h^2*F (r/h)) :
    iteratedDeriv 2 G 0 = iteratedDeriv 2 F 0 := by
  let g (r : ℝ) := r/h
  have h0 : g 0 = 0 := zero_div _
  have hg : ContDiffAt ℝ 2 g 0 := by unfold g; simp only [div_eq_mul_inv]; fun_prop
  have hd : deriv g 0 = h⁻¹ := by simp [g,div_eq_mul_inv]
  have h₂ : iteratedDeriv 2 g 0 = 0 := by
    unfold g
    rw [iteratedDeriv_div_const,iteratedDeriv_fun_id_zero]
    norm_num
  have ht : ContDiffAt ℝ 2 F (g 0) := by rw [h0]; exact hf
  rw [he.iteratedDeriv_eq 2,iteratedDeriv_const_add (by decide : 0 < 2),
    iteratedDeriv_const_mul_field]
  change h^2 * iteratedDeriv 2 (F ∘ g) 0 = _
  rw [iteratedDeriv_comp_two ht hg,h₂,hd,h0]
  field_simp
  ring

theorem ring_agreement (hm : M610) (u : Plane) {i j : I} (hi : 2 ≤ i.val) (hj : 2 ≤ j.val) :
    ∀ᶠ p in 𝓝 (0 : Param), ∀ h c : ℝ, h ≠ 0 → p = param h c →
    ∀ W P, reducedPent (tunedPent (h^2)⁻¹ c 0) W P →
      iteratedDeriv 2 (alongEdge W u i j) 0 = radial 2 (lineSecond hm u i j) p := by
  have hf : ContDiffAt ℝ 2 (lineSecond hm u i j) (0,0) :=
    (lineSecond_smooth hm u i j).of_le (by simp)
  have ht : Tendsto (fun p : Param => (p,(0:ℝ))) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ready_near hm,ht.eventually (hf.eventually (by simp))] with p hp hsm h c hh he W P hw
  subst p
  have h₁ : ContDiffAt ℝ 2 (fun r => lineSecond hm u i j (param h c,r)) 0 :=
    hsm.comp 0 (show ContDiffAt ℝ 2 (fun r : ℝ => (param h c,r)) 0 by fun_prop)
  apply pullback_second (b := ⟪bipyramid i,bipyramid j⟫) hh h₁
  have h₂ : Tendsto (fun r : ℝ => (r/h) • u) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun r : ℝ => (r/h) • u) by fun_prop).tendsto 0
  filter_upwards [h₂.eventually (agreement hm hh hp hw)] with r hr
  let x := rayChart hm u (param h c,r/h)
  have hy : point x = pentChart (r • u) (W (r • u)) := by
    change pentChart (h • (r/h) • u) (h^2 • (branch hm (param h c,(r/h) • u) : V)) = _
    rw [hr.1,smul_smul,mul_div_cancel₀ _ hh]
  have hsplit := edge_split x i j
  rw [first_ring x hi hj,zero_add,← mul_assoc,← sq] at hsplit
  change ⟪pentChart (r • u) (W (r • u)) i,pentChart (r • u) (W (r • u)) j⟫ = _
  rw [← hy]
  exact sub_eq_iff_eq_add'.mp hsplit

end
end Sphere.Proofs.M623
