/-
Adapted for M625 by @inertia42 from the author's M624 (PR #847).
Source at f5edba43636fdfc01f2112b239112d0ee94006fa, formal/SphereWork/M624/Mode.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/847
CC BY-NC 4.0, see LICENSE and NOTICE.md. Only coordinate identities are required here.
-/
import SphereWork.M625.Coordinates

/-! # Orthogonal projection to the critical mode -/

namespace Sphere.Proofs.M625
open Sphere.Tasks
open scoped RealInnerProductSpace
noncomputable section

abbrev I := Fin 7
abbrev V := Points 7

def bracket (v w : V) : ℝ := ∑ i, ⟪v i,w i⟫

theorem bracket_cont (w : V) : Continuous fun v => bracket v w := by
  unfold bracket
  fun_prop

theorem bracket_sub (u v w : V) : bracket (u-v) w = bracket u w - bracket v w := by
  simp [bracket,inner_sub_left,Finset.sum_sub_distrib]

theorem bracket_smul (a : ℝ) (v w : V) : bracket (a • v) w = a * bracket v w := by
  simp [bracket,real_inner_smul_left,Finset.mul_sum]

theorem mode_linear (z : ℝ × ℝ) :
    criticalMode z = z.1 • criticalMode (1,0) + z.2 • criticalMode (0,1) := by
  funext i
  simp only [criticalMode,Pi.add_apply,Pi.smul_apply]
  split_ifs
  · simp
  · apply ext3 <;> simp [xyz_apply0,xyz_apply1,xyz_apply2]

theorem mode_cont : Continuous criticalMode := by
  rw [show criticalMode = fun z : ℝ × ℝ =>
    z.1 • criticalMode (1,0) + z.2 • criticalMode (0,1) from funext mode_linear]
  fun_prop

theorem mode_smul (a : ℝ) (z : ℝ × ℝ) :
    criticalMode (a • z) = a • criticalMode z := by
  rw [mode_linear (a • z),mode_linear z]
  simp [smul_add,smul_smul]

theorem mode_zero : criticalMode 0 = 0 := by rw [mode_linear]; simp

theorem mode_tangent (z : ℝ × ℝ) : Tangent bipyramid (criticalMode z) := by
  rw [bip_eq,cm_eq]
  intro i
  fin_cases i <;> simp [B,inner_xyz]

theorem mode_dot (z u : ℝ × ℝ) :
    bracket (criticalMode z) (criticalMode u) = 5/2 * (z.1*u.1 + z.2*u.2) := by
  obtain ⟨x,y⟩ := z
  obtain ⟨u,v⟩ := u
  simp only [bracket,cm_eq,Fin.sum_univ_seven,Fin.isValue,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val,inner_zero_left,inner_xyz,c1,c2,s2]
  linear_combination (r5*v*y/16 + u*x/4 + 3*v*y/16) * r5_sq + (r5^2*v*y/2 - r5*v*y + 5*v*y/2) * s1_sq

def modePart (v : V) : ℝ × ℝ :=
  (2/5 * bracket v (criticalMode (1,0)), 2/5 * bracket v (criticalMode (0,1)))

theorem modePart_cont : Continuous modePart :=
  (continuous_const.mul (bracket_cont _)).prodMk (continuous_const.mul (bracket_cont _))

theorem modePart_zero : modePart 0 = 0 := by simp [modePart,bracket]

theorem residual_mode (v : V) (z : ℝ × ℝ) :
    bracket (v - criticalMode (modePart v)) (criticalMode z) = 0 := by
  have he : bracket v (criticalMode z) =
      z.1 * bracket v (criticalMode (1,0)) + z.2 * bracket v (criticalMode (0,1)) := by
    rw [mode_linear z]
    simp [bracket,inner_add_right,real_inner_smul_right,Finset.sum_add_distrib,Finset.mul_sum]
  rw [bracket_sub,mode_dot,he]
  unfold modePart
  ring

def ex : E := xyz 1 0 0
def ey : E := xyz 0 1 0
def ez : E := xyz 0 0 1

theorem planar (a b : ℝ) : xyz a b 0 = a • ex + b • ey := by
  apply ext3 <;> simp [ex,ey,xyz_apply0,xyz_apply1,xyz_apply2]

theorem mode_rot (z : ℝ × ℝ) (v : V) (hv : Rotational bipyramid v) :
    bracket (criticalMode z) v = 0 := by
  obtain ⟨x,y⟩ := z
  obtain ⟨A,_,hv⟩ := hv
  have col (a b : ℝ) : A (xyz a b 0) = a • A ex + b • A ey := by
    rw [planar,map_add,map_smul,map_smul]
  simp only [bracket,hv,bip_eq,cm_eq,Fin.sum_univ_seven,Fin.isValue,B,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val,PiLp.zero_apply,col,ip,xyz_apply0,xyz_apply1,xyz_apply2,
    PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,c1,c2,s2]
  generalize A ex 2 = u
  generalize A ey 2 = v
  linear_combination (- u*x/4) * r5_sq

end
end Sphere.Proofs.M625
