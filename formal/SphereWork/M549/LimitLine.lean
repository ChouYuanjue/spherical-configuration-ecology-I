import SphereWork.M549.Chart
import SphereWork.M549.LiftDeriv

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

def eX : Coord := (1,0,0)
def eY : Coord := (0,1,0)

namespace Model
def vx (z w : Coord) := 2*z.1*w.1
def vy (z w : Coord) := 2*z.2.1*w.2.1
def correction (k : ℝ) (z w : Coord) := w.2.2 + k*(vx z w-vy z w)
def first (ℓ a b : ℝ) (z w : Coord) :=
  grad ℓ a b (z.1^2) (z.2.1^2) * vx z w + grad ℓ a b (z.2.1^2) (z.1^2) * vy z w
def second (ℓ a b : ℝ) (z w : Coord) :=
  2*grad ℓ a b (z.1^2) (z.2.1^2)*w.1^2 + 2*grad ℓ a b (z.2.1^2) (z.1^2)*w.2.1^2 +
    2*a*((vx z w)^2+(vy z w)^2) + 2*b*vx z w*vy z w

variable (ℓ a b : ℝ) (z w : Coord)

lemma dx (t : ℝ) : HasDerivAt (fun s : ℝ => (z+s•w).1) w.1 t := by
  simpa using ((hasDerivAt_id' t).mul_const w.1).const_add z.1
lemma dy (t : ℝ) : HasDerivAt (fun s : ℝ => (z+s•w).2.1) w.2.1 t := by
  simpa using ((hasDerivAt_id' t).mul_const w.2.1).const_add z.2.1
lemma dw (t : ℝ) : HasDerivAt (fun s : ℝ => (z+s•w).2.2) w.2.2 t := by
  simpa using ((hasDerivAt_id' t).mul_const w.2.2).const_add z.2.2

lemma dp (t : ℝ) : HasDerivAt (fun s : ℝ => (z+s•w).1^2) (vx (z+t•w) w) t := by
  refine ((dx z w t).fun_pow 2).congr_deriv ?_
  norm_num [vx]
lemma dq (t : ℝ) : HasDerivAt (fun s : ℝ => (z+s•w).2.1^2) (vy (z+t•w) w) t := by
  refine ((dy z w t).fun_pow 2).congr_deriv ?_
  norm_num [vy]

lemma first_calc (t : ℝ) :
    HasDerivAt (fun s : ℝ => squareCost ℓ a b ((z+s•w).1^2) ((z+s•w).2.1^2))
      (first ℓ a b (z+t•w) w) t := by
  have p := dp z w t
  have q := dq z w t
  refine ((((p.add q).const_mul ℓ).add (((p.fun_pow 2).add (q.fun_pow 2)).const_mul a)).add
    ((p.const_mul b).fun_mul q)).congr_deriv ?_
  unfold first grad
  ring

lemma second_calc :
    HasDerivAt (fun s : ℝ => first ℓ a b (z+s•w) w) (second ℓ a b z w) 0 := by
  have p := dp z w 0
  have q := dq z w 0
  have g := ((p.const_mul (2*a)).const_add ℓ).add (q.const_mul b)
  have k := ((q.const_mul (2*a)).const_add ℓ).add (p.const_mul b)
  have h := ((dx z w 0).const_mul 2).mul_const w.1
  have i := ((dy z w 0).const_mul 2).mul_const w.2.1
  refine ((g.fun_mul h).add (k.fun_mul i)).congr_deriv ?_
  simp only [Pi.add_apply,zero_smul,add_zero,second,grad,vx,vy]
  ring

end Model

namespace Family
open Model
variable {ℓ : ℝ} (P : Family ℓ)
def slope (z w : Coord) := first ℓ P.a P.b z w + 2*P.d*P.adjust z*correction P.tcoef z w

lemma adjust_line (z w : Coord) (t : ℝ) :
    HasDerivAt (fun s : ℝ => P.adjust (z+s•w)) (correction P.tcoef (z+t•w) w) t :=
  (dw z w t).add (((dp z w t).sub (dq z w t)).const_mul P.tcoef)

lemma limit_line (z w : Coord) (t : ℝ) :
    HasDerivAt (fun s : ℝ => P.limitCost (z+s•w)) (P.slope (z+t•w) w) t := by
  refine ((first_calc ℓ P.a P.b z w t).add
    (((P.adjust_line z w t).fun_pow 2).const_mul P.d)).congr_deriv ?_
  unfold slope
  ring

lemma slope_line (h : P.strict) (w : Coord) :
    HasDerivAt (fun s : ℝ => P.slope (P.center+s•w) w)
      (second ℓ P.a P.b P.center w + 2*P.d * (correction P.tcoef P.center w)^2) 0 := by
  have hx := ((dx P.center w 0).const_mul 2).mul_const w.1
  have hy := ((dy P.center w 0).const_mul 2).mul_const w.2.1
  have dc := ((hx.sub hy).const_mul P.tcoef).const_add w.2.2
  refine ((second_calc ℓ P.a P.b P.center w).add
    (((P.adjust_line _ w 0).const_mul (2*P.d)).fun_mul dc)).congr_deriv ?_
  simp only [Pi.sub_apply,zero_smul,add_zero,P.center_adjust h,correction,vx,vy]
  ring

lemma initial_gradient (h : P.strict) (w : Coord) :
    fderiv ℝ P.limitCost P.center w = first ℓ P.a P.b P.center w := by
  have d : DifferentiableAt ℝ P.limitCost P.center := by
    unfold limitCost squareCost adjust
    fun_prop
  apply Lift.fderiv_eq d
  simpa [slope,P.center_adjust h] using P.limit_line P.center w 0

lemma initial_hessian (h : P.strict) (w : Coord) :
    hessAt P.limitCost P.center w =
      second ℓ P.a P.b P.center w + 2*P.d * (correction P.tcoef P.center w)^2 := by
  have d : ContDiffAt ℝ 2 P.limitCost P.center := by
    unfold limitCost squareCost adjust
    fun_prop
  exact Lift.hess_eq d (Eventually.of_forall (P.limit_line P.center w)) (P.slope_line h w)

end Family

end Sphere.Proofs.M549Work
