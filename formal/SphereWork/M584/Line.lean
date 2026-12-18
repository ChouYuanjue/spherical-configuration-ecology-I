import SphereWork.M584.Energy

noncomputable section
namespace Sphere.Proofs.M584Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

variable {n : ℕ} {X : Points n} {f g : ℝ → ℝ}

def accel (X v : Points n) (i j : Fin n) : ℝ :=
  2 * ⟪v i,v j⟫ - ⟪X i,X j⟫ * (‖v i‖^2 + ‖v j‖^2)

lemma accel_sum (cx : UnitPoints X) (sx : Centered X) (v : Points n) :
    ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), accel X v i j = ‖∑ i, v i‖^2 := by
  let e (i j : Fin n) := if i < j then accel X v i j else 0
  have he (i j) : accel X v i j = e i j + e j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [e,h,h.not_gt]
    · subst j
      simp only [e,accel,lt_self_iff_false,ite_false,real_inner_self_eq_norm_sq,cx i]
      ring
    · simp [e,h,h.not_gt,accel,real_inner_comm (X i) (X j),
        real_inner_comm (v i) (v j),add_comm]
  have double : ∑ i, ∑ j, accel X v i j = (∑ i, ∑ j, e i j) + (∑ i, ∑ j, e i j) := by
    simp only [he,Finset.sum_add_distrib]
    exact congrArg ((∑ i, ∑ j, e i j) + ·) Finset.sum_comm
  have z : ∑ i, X i = 0 := sx
  have s₁ : ∑ i, ∑ j, ⟪X i,X j⟫ * ‖v i‖^2 = 0 := by
    simp only [← Finset.sum_mul,← inner_sum,z,inner_zero_right,zero_mul,Finset.sum_const_zero]
  have s₂ : ∑ i, ∑ j, ⟪X i,X j⟫ * ‖v j‖^2 = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,← sum_inner,z,inner_zero_left,zero_mul,Finset.sum_const_zero]
  have total : ∑ i, ∑ j, accel X v i j = 2 * ‖∑ i, v i‖^2 := by
    simp only [accel,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      ← Finset.mul_sum,s₁,s₂,← inner_sum,← sum_inner,real_inner_self_eq_norm_sq]
    ring
  rw [double] at total
  simp only [Finset.sum_filter]
  change (∑ i, ∑ j, e i j) = _
  linarith

lemma second_line (hf : ContDiff ℝ 3 f) (cx : UnitPoints X) (sx : Centered X)
    (D : ℝ) (v : Points n) :
    secondVar (addLine f D) X v = secondVar f X v + D*‖∑ i, v i‖^2 := by
  have d : deriv (addLine f D) = fun t => deriv f t + D := by
    funext t
    have e : HasDerivAt (fun x : ℝ => D*x) D t := by
      simpa using (hasDerivAt_id' t).const_mul D
    exact (((hf.differentiable (by decide) t).hasDerivAt).fun_add e).deriv
  have dd (t) : iteratedDeriv 2 (addLine f D) t = iteratedDeriv 2 f t := by
    simp only [iteratedDeriv_succ,iteratedDeriv_zero,d]
    exact deriv_add_const D
  rw [← accel_sum cx sx]
  simp only [secondVar,d,dd,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold accel
  ring

lemma second_smul (f : ℝ → ℝ) (X v : Points n) (a : ℝ) :
    secondVar f X (a • v) = a^2 * secondVar f X v := by
  simp only [secondVar,edgeD,Pi.smul_apply,real_inner_smul_left,real_inner_smul_right,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma shift_second (hf : ContDiff ℝ 3 f) (cx : UnitPoints X) (sx : Centered X)
    (D B : ℝ) (v : Points n) (h : D ≤ B) :
    secondVar (addLine f D) X v ≤ secondVar (addLine f B) X v := by
  rw [second_line hf cx sx,second_line hf cx sx]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h (sq_nonneg _))

lemma third_second (eg : ∀ t : ℝ, Real.exp t - (1+t) = t^2 * g t)
    {B : ℝ} (b : 0 < B) (X v : Points n) :
    secondVar (third f B) X v = secondVar (addLine (smoothPart f g B⁻¹) B) X v := by
  have e : third f B = fun t => addLine (smoothPart f g B⁻¹) B t + B/(1/B^2) :=
    funext (scalar_identity eg b)
  simp only [secondVar,e,iteratedDeriv_succ,iteratedDeriv_zero,deriv_add_const',deriv_add_const]

end Sphere.Proofs.M584Work
