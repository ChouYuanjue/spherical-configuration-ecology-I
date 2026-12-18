import SphereWork.M624.Mixed
import SphereWork.M624.Kernel

/-!
# The energy lower bound along a secant

The sphere equation converts the first variation of the displacement into
an exact quadratic expression. After the two vanishing coefficients have
been removed, the bound has a continuous quotient by the fourth power.
-/

namespace Sphere.Proofs.M624
open Sphere.Tasks
open scoped RealInnerProductSpace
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

private theorem secant_dot (P Z w : V) (r : ℝ) (i j : I) :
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

def remainder (L c r : ℝ) (Z w Y : V) (i j : I) : ℝ :=
  let u := ⟪bipyramid i,bipyramid j⟫
  let f := tunedPent L c 0
  tailTerm (deriv f u) (iteratedDeriv 2 f u) (cubic L c u) (invOne u^4*invOne ⟪Y i,Y j⟫)
    (edgeD bipyramid Z i j) (secondEdge bipyramid Z w i j) (crossEdge Z w i j)
    ⟪w i,w j⟫ (q bipyramid w i j) r

private theorem edge_lt {Y : V} (hy : Configuration Y) {i j : I} (hij : i < j) :
    ⟪Y i,Y j⟫ < 1 := by
  have h := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hy.1.ne hij.ne)))
  rw [norm_sub_sq_real,hy.2 i,hy.2 j] at h
  linarith

theorem energy_bound {L c r : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hb : 0 < balancePent L c) (hd : criticalD (tunedPent L c 0) = 0)
    (hp : Configuration bipyramid) {z : ℝ × ℝ} {w Y : V}
    (hy : Configuration Y) (he : Y = bipyramid + secant r (criticalMode z) w) :
    r^4 * edgeSum (remainder L c r (criticalMode z) w Y) ≤
      Energy (dot (tunedPent L c 0)) Y - Energy (dot (tunedPent L c 0)) bipyramid := by
  let Z := criticalMode z
  let f := tunedPent L c 0
  let v := step bipyramid (secant r Z w)
  have ht : Tangent bipyramid v := step_tangent hp.2 (he ▸ hy.2)
  have hzero : firstVar f bipyramid v = 0 := stationary_all f v ht
  have hq : edgeSum (quad f bipyramid Z) = 0 := by
    rw [quad_sum f z,show criticalD f = 0 from hd,mul_zero,zero_mul]
  have h3 : edgeSum (third f (cubic L c) bipyramid Z w) = 0 := by
    rw [third_sum f (cubic L c) z,show criticalD f = 0 from hd,mul_zero,zero_mul]
  conv_lhs =>
    rw [← zero_add (r^4 * _),
      show (0:ℝ) = firstVar f bipyramid v + r^2 * edgeSum (quad f bipyramid Z) +
        r^3 * edgeSum (third f (cubic L c) bipyramid Z w) by rw [hzero,hq,h3]; ring]
  simp only [edgeSum,firstVar,Energy,dot,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
  have hij : i < j := (Finset.mem_filter.mp hj).2
  refine le_trans ?_ (kernel_bound hL hc hb (edge_lt hp hij) (edge_lt hy hij))
  apply le_of_eq
  rw [he]
  let u := ⟪bipyramid i,bipyramid j⟫
  let t := ⟪(bipyramid+secant r Z w) i,(bipyramid+secant r Z w) j⟫
  exact (separate (deriv f u) (iteratedDeriv 2 f u) (cubic L c u) (invOne u^4*invOne t)
    (edgeD bipyramid Z i j) (secondEdge bipyramid Z w i j) (crossEdge Z w i j)
    ⟪w i,w j⟫ (q bipyramid Z i j)
    (crossEdge Z w i j - u * (⟪w i,Z i⟫ + ⟪w j,Z j⟫)) (q bipyramid w i j)
    (edgeD bipyramid v i j) r (t-u)
    (secant_step bipyramid Z w r i j) (secant_dot bipyramid Z w r i j)).symm

end
end Sphere.Proofs.M624
