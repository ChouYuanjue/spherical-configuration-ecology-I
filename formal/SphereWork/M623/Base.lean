/-
Adapted for M623 by @inertia42 from the author's M622 (PR #852).
Source at 7a5cc2d39c88a6b812c0f5310a567fbaccf1192c, formal/SphereWork/M622/Base.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/852
CC BY-NC 4.0, see LICENSE and NOTICE.md. The namespace and imports have been relocated.
-/
/-
Adapted by @inertia42 from the same author's M624, PR #847, commit
f5edba43636fdfc01f2112b239112d0ee94006fa, formal/SphereWork/M624/.
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/847
CC BY-NC 4.0, see LICENSE and NOTICE.md in the repository root.
This file combines the secant expansion in Expansion.lean and the exact inverse-kernel
remainder in Kernel.lean. Only the unperturbed kernel is used here.
-/
import SphereWork.M623.Stable

/-!
# Exact fourth-order division for the inverse potential

Use the sphere equations and the vanishing of the degree two and three
sums. The resulting expression is smooth at zero scale and gives the
stable Hessian without taking limits of difference quotients.
-/

namespace Sphere.Proofs.M623
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

def secant (r : ℝ) (Z w : V) := r • (Z + r • w)

private def step (P v : V) : V := fun i => v i + (‖v i‖^2/2) • P i

private theorem step_tangent {P v : V} (hP : UnitPoints P) (hv : UnitPoints (P+v)) :
    Tangent P (step P v) := by
  intro i
  have h := norm_add_sq_real (P i) (v i)
  rw [show ‖P i + v i‖ = 1 from hv i,hP i] at h
  simp only [step,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hP i]
  linarith

theorem secant_dot (P Z w : V) (r : ℝ) (i j : I) :
    ⟪(P+secant r Z w) i,(P+secant r Z w) j⟫ - ⟪P i,P j⟫ =
      r * (edgeD P Z i j + r * (secondEdge P Z w i j +
        r * (crossEdge Z w i j + r * ⟪w i,w j⟫))) := by
  simp only [secant,Pi.add_apply,Pi.smul_apply,edgeD,secondEdge,crossEdge,
    inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  ring

private theorem secant_step (P Z w : V) (r : ℝ) (i j : I) :
    ⟪(P+secant r Z w) i,(P+secant r Z w) j⟫ - ⟪P i,P j⟫ =
      edgeD P (step P (secant r Z w)) i j + r^2 * q P Z i j +
        r^3 * (crossEdge Z w i j - ⟪P i,P j⟫ * (⟪w i,Z i⟫ + ⟪w j,Z j⟫)) +
        r^4 * q P w i j := by
  simp only [secant,step,q,crossEdge,Pi.add_apply,Pi.smul_apply,edgeD,
    ← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right]
  rw [real_inner_comm (w i) (Z i),real_inner_comm (w j) (Z j)]
  ring

def tailTerm (d g e K a b c v q r : ℝ) : ℝ :=
  let b' := b + r*(c + r*v)
  d*q + g*(a*(c+r*v) + b'^2/2) + e*b'*(3*a^2 + 3*r*a*b' + r^2*b'^2) +
    K*(a+r*b')^4

private theorem separate (d g e K a b c v p s q t r δ : ℝ)
    (h1 : δ = t + r^2*p + r^3*s + r^4*q)
    (h2 : δ = r * (a + r * (b + r * (c + r*v)))) :
    d*δ + g*δ^2/2 + e*δ^3 + K*δ^4 =
      d*t + r^2*(d*p+g*a^2/2) + r^3*(d*s+g*a*b+e*a^3) +
        r^4*tailTerm d g e K a b c v q r := by
  rw [show d * δ = d * (t + r^2*p + r^3*s + r^4*q) from congrArg (d * ·) h1,h2]
  unfold tailTerm
  ring

private theorem reciprocal_increment {u v : ℝ} (hu : u < 1) (hv : v < 1) :
    invOne v - invOne u =
      deriv invOne u * (v-u) + iteratedDeriv 2 invOne u * (v-u)^2/2 +
      invOne u^4 * (v-u)^3 + invOne u^4 * invOne v * (v-u)^4 := by
  rw [deriv_invOne hu.ne,deriv2_invOne hu]
  have h1 := sub_pos.mpr hu
  have h2 := sub_pos.mpr hv
  unfold invOne
  field_simp
  ring

def scaledEdge (r : ℝ) (Z w Y : V) (i j : I) : ℝ :=
  let u := ⟪bipyramid i,bipyramid j⟫
  tailTerm (deriv invOne u) (iteratedDeriv 2 invOne u) (invOne u^4)
    (invOne u^4*invOne ⟪Y i,Y j⟫)
    (edgeD bipyramid Z i j) (secondEdge bipyramid Z w i j) (crossEdge Z w i j)
    ⟪w i,w j⟫ (q bipyramid w i j) r

theorem scaled_zero (v : V) :
    edgeSum (scaledEdge 0 0 v bipyramid) = secondVar invOne bipyramid v / 2 := by
  simp only [secondVar,edgeSum,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [scaledEdge,tailTerm,secondEdge,crossEdge,q,edgeD]
  ring

theorem exact_quotient (hm : M610) {r : ℝ} {z : Plane} {w Y : V}
    (hy : UnitPoints Y) (hh : ∀ i j, i < j → ⟪Y i,Y j⟫ < 1)
    (he : Y = bipyramid + secant r (criticalMode z) w) :
    Energy (dot invOne) Y - Energy (dot invOne) bipyramid =
      r^4 * edgeSum (scaledEdge r (criticalMode z) w Y) := by
  let Z := criticalMode z
  let v := step bipyramid (secant r Z w)
  have ht : Tangent bipyramid v := step_tangent unit_P (he ▸ hy)
  have hzero : firstVar invOne bipyramid v = 0 := stationary_all invOne v ht
  have hq : edgeSum (quad invOne bipyramid Z) = 0 := by
    rw [quad_sum invOne z,hm.2.1,mul_zero,zero_mul]
  have h3 : edgeSum (third invOne (fun u => invOne u^4) bipyramid Z w) = 0 := by
    rw [third_sum invOne _ z,hm.2.1,mul_zero,zero_mul]
  conv_rhs =>
    rw [← zero_add (r^4 * _),
      show (0:ℝ) = firstVar invOne bipyramid v + r^2 * edgeSum (quad invOne bipyramid Z) +
        r^3 * edgeSum (third invOne (fun u => invOne u^4) bipyramid Z w)
        by rw [hzero,hq,h3]; ring]
  simp only [edgeSum,firstVar,Energy,dot,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  have hij : i < j := (Finset.mem_filter.mp hj).2
  rw [reciprocal_increment ((edge_le hij).trans_lt c1_lt) (hh i j hij),he]
  let u := ⟪bipyramid i,bipyramid j⟫
  let t := ⟪(bipyramid+secant r Z w) i,(bipyramid+secant r Z w) j⟫
  exact separate (deriv invOne u) (iteratedDeriv 2 invOne u) (invOne u^4) (invOne u^4*invOne t)
    (edgeD bipyramid Z i j) (secondEdge bipyramid Z w i j) (crossEdge Z w i j)
    ⟪w i,w j⟫ (q bipyramid Z i j)
    (crossEdge Z w i j - u * (⟪w i,Z i⟫ + ⟪w j,Z j⟫)) (q bipyramid w i j)
    (edgeD bipyramid v i j) r (t-u)
    (secant_step bipyramid Z w r i j) (secant_dot bipyramid Z w r i j)

end
end Sphere.Proofs.M623
