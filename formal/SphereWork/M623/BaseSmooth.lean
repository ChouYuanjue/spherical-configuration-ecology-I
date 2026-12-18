/-
Adapted for M623 by @inertia42 from the author's M622 (PR #852).
Source at 7a5cc2d39c88a6b812c0f5310a567fbaccf1192c, formal/SphereWork/M622/BaseSmooth.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/852
CC BY-NC 4.0, see LICENSE and NOTICE.md. The namespace and imports have been relocated.
-/
import SphereWork.M623.Geometry

/-! # Regularity and the vertical Hessian of the divided base energy -/

namespace Sphere.Proofs.M623
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

def core (x : Chart) : ℝ :=
  edgeSum (scaledEdge x.1.1 (leading x) (correction x) (point x))

theorem at_base (i j : I) : edge 0 i j = ⟪bipyramid i,bipyramid j⟫ :=
  edge_zero 0 0 i j

theorem edges_small :
    ∀ᶠ x in 𝓝 (0 : Chart), ∀ i j : I, i < j → edge x i j < 1 := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : i < j
  · have h₀ : edge 0 i j < 1 := by rw [at_base]; exact (edge_le h).trans_lt c1_lt
    exact (((edge_smooth i j).continuous.tendsto 0).eventually (gt_mem_nhds h₀)).mono
      (fun _ hx _ => hx)
  · exact Eventually.of_forall fun _ hij => (h hij).elim

theorem core_exact (hm : M610) :
    ∀ᶠ x in 𝓝 (0 : Chart), Energy (dot invOne) (point x) - Energy (dot invOne) bipyramid =
      x.1.1^4 * core x := by
  filter_upwards [edges_small] with x hx
  exact exact_quotient hm (point_unit x) hx (point_eq x)

theorem core_vertical (v : S) : core (0,v) =
    secondVar invOne bipyramid ((2:ℝ) • (v : V)) / 2 := by
  have hc : correction (0,v) = (2:ℝ) • (v : V) := by
    funext i
    simp [correction,velocity,mode_zero]
  unfold core
  rw [hc,show point (0,v) = bipyramid from point_zero 0 v,
    show leading (0,v) = 0 by simp [leading,mode_zero]]
  exact scaled_zero _

attribute [local fun_prop] ContDiff.inner ContDiffAt.inner

private def shapeTerm (i j : I) (x : ℝ × V × V × ℝ) : ℝ :=
  let u := ⟪bipyramid i,bipyramid j⟫
  let Z := x.2.1
  let w := x.2.2.1
  tailTerm (deriv invOne u) (iteratedDeriv 2 invOne u) (invOne u^4)
    (invOne u^4*x.2.2.2)
    (edgeD bipyramid Z i j) (secondEdge bipyramid Z w i j) (crossEdge Z w i j)
    ⟪w i,w j⟫ (q bipyramid w i j) x.1

private theorem shapeTerm_smooth (i j : I) : ContDiff ℝ ∞ (shapeTerm i j) := by
  unfold shapeTerm tailTerm secondEdge crossEdge q edgeD
  simp only [← real_inner_self_eq_norm_sq,div_eq_mul_inv]
  fun_prop

set_option maxHeartbeats 600000 in
theorem core_smooth : ContDiffAt ℝ ∞ core 0 := by
  unfold core edgeSum
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j hj => ?_
  have h : i < j := (Finset.mem_filter.mp hj).2
  have h₀ : edge 0 i j < 1 := by rw [at_base]; exact (edge_le h).trans_lt c1_lt
  have hi : ContDiffAt ℝ ∞ (fun x => invOne (edge x i j)) 0 := by
    unfold invOne
    simp only [one_div]
    have hden : ContDiffAt ℝ ∞ (fun x => 1-edge x i j) 0 :=
      contDiffAt_const.sub (edge_smooth i j).contDiffAt
    exact hden.inv (sub_ne_zero.mpr h₀.ne')
  let p (x : Chart) := (x.1.1,leading x,correction x,invOne (edge x i j))
  have hp : ContDiffAt ℝ ∞ p 0 := by
    unfold p
    exact (show ContDiffAt ℝ ∞ (fun x : Chart => x.1.1) 0 by fun_prop).prodMk
      (leading_smooth.contDiffAt.prodMk (correction_smooth.contDiffAt.prodMk hi))
  change ContDiffAt ℝ ∞ (shapeTerm i j ∘ p) 0
  exact (shapeTerm_smooth i j).contDiffAt.comp 0 hp

end
end Sphere.Proofs.M623
