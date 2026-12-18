/-
Adapted for M623 by @inertia42 from the author's M622 (PR #852).
Source at 7a5cc2d39c88a6b812c0f5310a567fbaccf1192c, formal/SphereWork/M622/Mixed.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/852
CC BY-NC 4.0, see LICENSE and NOTICE.md. The namespace and imports have been relocated.
-/
/-
Adapted by @inertia42 from the same author's M624, PR #847, commit
f5edba43636fdfc01f2112b239112d0ee94006fa, formal/SphereWork/M624/.
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/847
CC BY-NC 4.0, see LICENSE and NOTICE.md in the repository root.
This file keeps the two vanishing coefficients and drops the fourth coefficient.
-/
import SphereWork.M623.Coordinates

/-!
# Coefficients along a two-scale secant

Write the displacement as `r • Z + r^2 • w`, with `Z` in the critical mode.
The second and third coefficients vanish when the critical coefficient is zero.
The calculations use the same coordinates as the linear algebra in M610.
-/

namespace Sphere.Proofs.M623
open Sphere.Tasks
open scoped RealInnerProductSpace
noncomputable section

abbrev I := Fin 7
abbrev V := Points 7

def edgeSum (p : I → I → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), p i j

def q (P w : V) (i j : I) : ℝ :=
  ⟪w i,w j⟫ - ⟪P i,P j⟫ * (‖w i‖^2 + ‖w j‖^2) / 2

def quad (f : ℝ → ℝ) (P Z : V) (i j : I) : ℝ :=
  deriv f ⟪P i,P j⟫ * q P Z i j + iteratedDeriv 2 f ⟪P i,P j⟫ * edgeD P Z i j ^ 2 / 2

def secondEdge (P Z w : V) (i j : I) : ℝ := edgeD P w i j + ⟪Z i,Z j⟫

def crossEdge (Z w : V) (i j : I) : ℝ := ⟪Z i,w j⟫ + ⟪w i,Z j⟫

def third (f e : ℝ → ℝ) (P Z w : V) (i j : I) : ℝ :=
  deriv f ⟪P i,P j⟫ * (crossEdge Z w i j - ⟪P i,P j⟫ * (⟪w i,Z i⟫ + ⟪w j,Z j⟫)) +
  iteratedDeriv 2 f ⟪P i,P j⟫ * edgeD P Z i j * secondEdge P Z w i j +
  e ⟪P i,P j⟫ * edgeD P Z i j ^ 3

set_option maxHeartbeats 1200000 in
theorem quad_sum (f : ℝ → ℝ) (z : ℝ × ℝ) :
    edgeSum (quad f bipyramid (criticalMode z)) =
      5/2 * criticalD f * (z.1^2 + z.2^2) := by
  obtain ⟨x,y⟩ := z
  unfold quad q
  rw [bip_eq,cm_eq]
  simp only [edgeSum, Finset.sum_filter, Fin.sum_univ_seven, Fin.isValue, Fin.reduceLT,
    ↓reduceIte, ipB_0_1, ipB_0_2, ipB_0_3, ipB_0_4, ipB_0_5, ipB_0_6, ipB_1_2, ipB_1_3, ipB_1_4, ipB_1_5, ipB_1_6, ipB_2_3, ipB_2_4, ipB_2_5, ipB_2_6, ipB_3_4, ipB_3_5, ipB_3_6, ipB_4_5, ipB_4_6, ipB_5_6,criticalD, show Real.sqrt 5 = r5 from rfl, show pentCos = c1 from rfl, show pentFar = c2 from rfl]
  generalize deriv f c1 = dC
  generalize deriv f c2 = dD
  generalize iteratedDeriv 2 f 0 = gB
  simp only [edgeD,B,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
    ← real_inner_self_eq_norm_sq,ip,xyz_apply0,xyz_apply1,xyz_apply2,PiLp.zero_apply]
  simp only [c1,c2,s2]
  linear_combination (- dC*r5^2*y^2/64 - dC*r5*x^2/16 - dC*r5*y^2/32 - 5*dC*y^2/64 + dD*r5^2*y^2/64
       + dD*r5*x^2/16 + dD*r5*y^2/32 + 5*dD*y^2/64 + gB*r5*y^2/16 + gB*x^2/4 + 3*gB*y^2/16) * r5_sq
       + (- dC*r5^3*y^2/8 + 3*dC*r5^2*y^2/8 - 15*dC*r5*y^2/8 + 5*dC*y^2/8 + dD*r5^3*y^2/8 - 3*dD*r5^2*y^2/8
       + 15*dD*r5*y^2/8 - 5*dD*y^2/8 + gB*r5^2*y^2/2 - gB*r5*y^2 + 5*gB*y^2/2) * s1_sq

set_option maxHeartbeats 1200000 in
theorem third_sum (f e : ℝ → ℝ) (z : ℝ × ℝ) (w : V) :
    edgeSum (third f e bipyramid (criticalMode z) w) =
      2 * criticalD f * ∑ i, ⟪criticalMode z i,w i⟫ := by
  obtain ⟨x,y⟩ := z
  unfold third secondEdge crossEdge
  rw [bip_eq,cm_eq]
  simp only [edgeSum, Finset.sum_filter, Fin.sum_univ_seven, Fin.isValue, Fin.reduceLT,
    ↓reduceIte, ipB_0_1, ipB_0_2, ipB_0_3, ipB_0_4, ipB_0_5, ipB_0_6, ipB_1_2, ipB_1_3, ipB_1_4, ipB_1_5, ipB_1_6, ipB_2_3, ipB_2_4, ipB_2_5, ipB_2_6, ipB_3_4, ipB_3_5, ipB_3_6, ipB_4_5, ipB_4_6, ipB_5_6,criticalD, show Real.sqrt 5 = r5 from rfl, show pentCos = c1 from rfl, show pentFar = c2 from rfl]
  generalize deriv f c1 = dC
  generalize deriv f c2 = dD
  generalize iteratedDeriv 2 f 0 = gB
  simp only [edgeD,B,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
    ip,xyz_apply0,xyz_apply1,xyz_apply2,PiLp.zero_apply]
  simp only [c1,c2,s2]
  linear_combination (- (w 0 0)*gB*x/4 + (w 1 0)*gB*x/4 + (w 3 2)*dC*s1*y/4 - (w 3 2)*dC*x/8
       - (w 3 2)*dD*s1*y/4 + (w 3 2)*dD*x/8 + (w 4 2)*dC*x/8 - (w 4 2)*dD*x/8 + (w 5 2)*dC*x/8
       - (w 5 2)*dD*x/8 - (w 6 2)*dC*s1*y/4 - (w 6 2)*dC*x/8 + (w 6 2)*dD*s1*y/4 + (w 6 2)*dD*x/8) * r5_sq
       + (0) * s1_sq

end
end Sphere.Proofs.M623
