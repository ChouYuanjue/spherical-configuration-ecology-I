import SphereWork.M549.Profiles
import SphereWork.M549.Chain

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

namespace Family.Chart
open Contact
variable {ℓ : ℝ} {P : Family ℓ} (C : P.Chart)

/-- On a chart the weighted cost has just two affine corrections.
The weights are held fixed at z, while t is allowed to move. -/
def affine (β : Vec 8) (δ : ℝ) (z t : Coord) : ℝ :=
  (P.J δ 0 0 0 + (∑ i, β i*cap δ) + 2*C.mx δ z*cap δ + 2*C.my δ z*cap δ) +
  radius δ^4 * (C.cost δ t + C.lambdaX δ z * (t.1-1) + C.lambdaY δ z * (t.2.1-1))

private lemma face_price (δ u x r : ℝ) (h : x = cap δ + factor δ * (r-1) ∨ u = 0) :
    splitScale δ*u*(x+x) =
      2*(splitScale δ*u)*cap δ + radius δ^4*(u*(r-1)) := by
  rcases h with h|h
  · rw [h,← split_exact]
    ring
  · simp [h]

variable {C} {δ : ℝ} {z : Coord}

lemma Critical.affine_eq (c : C.Critical δ z) (d : 0 < δ)
    (k : Jet.A (P.J δ) = 2*ℓ*radius δ^2)
    (b : ∀ᶠ t in 𝓝 z, C.Profile δ t) (β : Vec 8) :
    C.affine β δ z =ᶠ[𝓝 z] fun t =>
      Contact.cost (P.g δ) (coeff β (C.mx δ z) (C.my δ z)) (C.view δ t) := by
  filter_upwards [b] with t bt
  have e : Energy (dot (P.g δ)) (C.view δ t) = P.J δ 0 0 0 + radius δ^4*C.cost δ t :=
    P.exact_cost k _
  have r : C.ip δ t 6 7 = C.ip δ t 2 3 := T_inner (C.view_paired _ _) 2 3
  have s : C.ip δ t 5 6 = C.ip δ t 1 2 := T_inner (C.view_paired _ _) 1 2
  have bar (i) : C.ip δ t i (i+2) = cap δ := bt.locked i
  have x := face_price δ (C.lambdaX δ z) (C.ip δ t 2 3) t.1
    ((em (P.p = 1)).imp bt.rawX (fun h => ((C.mx_active d c).2 h).2))
  have y := face_price δ (C.lambdaY δ z) (C.ip δ t 1 2) t.2.1
    ((em (P.q = 1)).imp bt.rawY (fun h => ((C.my_active d c).2 h).2))
  rw [Contact.cost_eq,e]
  erw [coeff_sum β (C.mx δ z) (C.my δ z) (C.ip δ t) (fun _ _ => real_inner_comm _ _)]
  simp only [affine,r,s,bar,mx,my,x,y]
  ring

lemma Critical.affine_smooth (c : C.Critical δ z) (β : Vec 8) :
    ContDiffAt ℝ 2 (C.affine β δ z) z :=
  contDiffAt_const.add (contDiffAt_const.mul ((c.smooth.add (by fun_prop)).add (by fun_prop)))

def slopeAt (C : P.Chart) (δ : ℝ) (z w : Coord) (s : ℝ) :=
  radius δ^4 * (fderiv ℝ (C.cost δ) (z+s•w) w + C.lambdaX δ z * w.1 +
    C.lambdaY δ z * w.2.1)

lemma Critical.affine_line (c : C.Critical δ z) (β : Vec 8) (w : Coord) :
    ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt (fun t => C.affine β δ z (z+t•w)) (C.slopeAt δ z w s) s := by
  filter_upwards [Lift.line_eventually (w := w) c.smooth] with s hs
  exact (((hs.add (((Model.dx z w s).sub_const 1).const_mul _)).add
    (((Model.dy z w s).sub_const 1).const_mul _)).const_mul _).const_add _

lemma Critical.affine_stationary (c : C.Critical δ z) (β : Vec 8) (w : Coord) :
    fderiv ℝ (C.affine β δ z) z w = 0 := by
  rw [Lift.fderiv_eq ((c.affine_smooth β).differentiableAt (by norm_num))
    (c.affine_line β w).self_of_nhds,slopeAt,zero_smul,add_zero,
    lambdaX,lambdaY,dual_eq c.flat w,mul_zero]

lemma Critical.affine_hess (c : C.Critical δ z) (β : Vec 8) (w : Coord) :
    hessAt (C.affine β δ z) z w = radius δ^4 * hessAt (C.cost δ) z w :=
  Lift.hess_eq (c.affine_smooth β) (c.affine_line β w)
    ((((Lift.line_second c.smooth).add_const _).add_const _).const_mul _)

end Family.Chart

end Sphere.Proofs.M549Work
