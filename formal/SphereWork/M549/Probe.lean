import SphereWork.M549.Parity
import SphereWork.M549.Position

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

namespace Contact
open Lift

/-- Two height velocities and a horizontal velocity of point 1. -/
def read : Points 8 →L[ℝ] Coord := LinearMap.toContinuousLinearMap
  { toFun v := (v 0 2,v 1 2,v 1 0)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

def fixAngle : Points 8 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun v := v 0 1
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

private lemma zero_vec {v : E} (x : v 0 = 0) (y : v 1 = 0) (z : v 2 = 0) : v = 0 := by
  apply PiLp.ext
  intro i
  fin_cases i <;> assumption

private lemma kill {a b r s x y : ℝ} {v : E} (ha : a ≠ 0) (hr : r ≠ 0)
    (hs : s ≠ 0) (xy : x^2+y^2 = 1)
    (i : ⟪xyz (r*x) (r*y) a,v⟫ = 0)
    (j : ⟪xyz (-(r*x)) (-(r*y)) a,v⟫ = 0)
    (k : ⟪xyz (-(s*y)) (s*x) b,v⟫ = 0) : v = 0 := by
  simp only [ip,xyz_apply0,xyz_apply1,xyz_apply2] at i j k
  have z : v 2 = 0 := (mul_eq_zero.mp (show a*v 2 = 0 by linarith)).resolve_left ha
  have u : x*v 0 + y*v 1 = 0 := (mul_eq_zero.mp
    (show r*(x*v 0 + y*v 1) = 0 by linear_combination i - a*z)).resolve_left hr
  have w : -y*v 0 + x*v 1 = 0 := (mul_eq_zero.mp
    (show s*(-y*v 0 + x*v 1) = 0 by linear_combination k - b*z)).resolve_left hs
  exact zero_vec (by linear_combination x*u - y*w - (v 0)*xy)
    (by linear_combination y*u + x*w - (v 1)*xy) z

variable {a b h e c s : ℝ}
private lemma kill_first (g : Good a b h e c s) {v : Points 8}
    (t : Tangent (ring8 a b h e c s) v) (r : read v = 0) (f : fixAngle v = 0) :
    v 0 = 0 ∧ v 1 = 0 := by
  have z0 : v 0 2 = 0 := congrArg Prod.fst r
  have z1 : v 1 2 = 0 := congrArg (fun u : Coord => u.2.1) r
  have x1 : v 1 0 = 0 := congrArg (fun u : Coord => u.2.2) r
  change v 0 1 = 0 at f
  have t0 := t 0
  have t1 := t 1
  simp only [ring8_0,ring8_1,ip,xyz_apply0,xyz_apply1,xyz_apply2,z0,z1,f,x1,
    mul_zero,zero_add,add_zero] at t0 t1
  exact ⟨zero_vec ((mul_eq_zero.mp t0).resolve_left g.Ra.ne') f z0,
    zero_vec x1 ((mul_eq_zero.mp t1).resolve_left (mul_pos g.Rb g.ps).ne') z1⟩

lemma read_injective (g : Good a b h e c s) {v : Points 8}
    (t : Tangent (ring8 a b h e c s) v) (u : bars (ring8 a b h e c s) v)
    (p : paired v) (r : read v = 0) (f : fixAngle v = 0) : v = 0 := by
  let X := ring8 a b h e c s
  obtain ⟨x,y⟩ := kill_first g t r f
  have next (i : Fin 8) (z : v i = 0) :
      ⟪X i,v (i+2)⟫ = 0 ∧ ⟪X (i+4),v (i+2)⟫ = 0 := by
    have q := u i
    have q' := u (i+2)
    rw [edgeD,z,inner_zero_left,zero_add] at q
    rw [edgeD,add_assoc,show (2:Fin 8)+2 = 4 by rfl,p i,z,map_zero,
      inner_zero_right,add_zero,real_inner_comm] at q'
    exact ⟨q,q'⟩
  have x' : v 2 = 0 := by
    refine kill (a := a) (b := h) (r := R a) (s := R h) (x := 1) (y := 0)
      g.pa.ne' g.Ra.ne' g.Rh.ne' (by norm_num) ?_ ?_ ?_
    · rw [mul_one,mul_zero]; exact (next 0 x).1
    · rw [mul_one,mul_zero,neg_zero]; exact (next 0 x).2
    · rw [mul_one,mul_zero,neg_zero]; exact t 2
  have y' : v 3 = 0 := kill (a := -b) (b := -e) (r := R b) (s := R e)
    (neg_ne_zero.mpr g.pb.ne') g.Rb.ne' g.Re.ne' g.cs (next 1 y).1 (next 1 y).2 (t 3)
  have zero (i : Fin 8) (h : v i = 0) : v (i+4) = 0 := by rw [p i,h,map_zero]
  funext i
  fin_cases i
  · exact x
  · exact y
  · exact x'
  · exact y'
  · exact zero 0 x
  · exact zero 1 y
  · exact zero 2 x'
  · exact zero 3 y'

end Contact

end Sphere.Proofs.M549Work
