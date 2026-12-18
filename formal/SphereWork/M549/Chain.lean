import SphereWork.M549.Variation
import SphereWork.M549.D2
import SphereWork.M549.Scaling

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

namespace Contact
open Lift

variable {φ : Coord → Points 8} {y : Coord}

lemma along (y w : Coord) : Tendsto (fun s : ℝ => y+s•w) (𝓝 0) (𝓝 y) := by
  simpa using (line_deriv y w 0).continuousAt.tendsto

lemma velocity (c : DifferentiableAt ℝ φ y) (w : Coord) :
    HasDerivAt (fun s : ℝ => φ (y+s•w)) (fderiv ℝ φ y w) 0 := by
  have d : DifferentiableAt ℝ φ (y+(0:ℝ)•w) := by rwa [zero_smul,add_zero]
  simpa using line_gen d

lemma edge_velocity (c : DifferentiableAt ℝ φ y) (w : Coord) (i j : Fin 8) :
    HasDerivAt (fun s : ℝ => ⟪φ (y+s•w) i,φ (y+s•w) j⟫)
      (edgeD (φ y) (fderiv ℝ φ y w) i j) 0 := by
  have v := velocity c w
  simpa only [edgeD,zero_smul,add_zero,add_comm] using (hasDerivAt_point v i).inner ℝ (hasDerivAt_point v j)

lemma const_edge (c : DifferentiableAt ℝ φ y) (w : Coord) {i j : Fin 8} {M : ℝ}
    (e : ∀ᶠ t in 𝓝 y, ⟪φ t i,φ t j⟫ = M) :
    edgeD (φ y) (fderiv ℝ φ y w) i j = 0 :=
  (edge_velocity c w i j).unique ((hasDerivAt_const (0:ℝ) M).congr_of_eventuallyEq
    ((along y w).eventually e))

lemma velocity_tangent (c : DifferentiableAt ℝ φ y) (w : Coord)
    (h : ∀ᶠ t in 𝓝 y, UnitPoints (φ t)) :
    Tangent (φ y) (fderiv ℝ φ y w) := by
  intro i
  have v := const_edge c w (i := i) (j := i) (M := 1) (h.mono fun _ ht =>
    by rw [real_inner_self_eq_norm_sq,ht i,one_pow])
  rw [edgeD,real_inner_comm (φ y i)] at v
  exact (add_self_eq_zero.mp v)

def tangentAcc (X v a : Points 8) := fun i => a i + ‖v i‖^2 • X i

lemma acceleration (c : ContDiffAt ℝ 2 φ y) (w : Coord) (h : ∀ᶠ t in 𝓝 y, UnitPoints (φ t)) :
    Tangent (φ y) (tangentAcc (φ y) (fderiv ℝ φ y w) (fderiv ℝ (fderiv ℝ φ) y w w)) := by
  intro i
  have v := velocity (c.differentiableAt (by norm_num)) w
  have a := accel_deriv c w
  have e : (fun t : ℝ => ⟪φ (y+t•w) i,fderiv ℝ φ (y+t•w) w i⟫) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [line_eventually_diff c w,(along y w).eventually h.eventually_nhds] with t d u
    exact velocity_tangent d w u i
  have k := ((hasDerivAt_point v i).inner ℝ (hasDerivAt_point a i)).unique
    ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq e)
  simp only [zero_smul,add_zero,real_inner_self_eq_norm_sq] at k
  rw [tangentAcc,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,h.self_of_nhds i]
  linarith

variable {f : ℝ → ℝ} {W : Weights} {g : Coord → ℝ}

lemma along_D (df : Differentiable ℝ f) (W : Weights) (c : ContDiffAt ℝ 2 φ y) (w : Coord) :
    ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt (fun t : ℝ => cost f W (φ (y+t•w)))
      (D f W (φ (y+s•w)) (fderiv ℝ φ (y+s•w) w)) s := by
  filter_upwards [line_eventually_diff c w] with s d
  apply hasDerivAt_pairSum (F := fun i j t => f t + W i j*t)
    (F1 := fun i j t => deriv f t + W i j) _ (line_gen d)
  intro i j t
  exact (df t).hasDerivAt.add (((hasDerivAt_id' t).const_mul _).congr_deriv (mul_one _))

lemma transfer_D (df : Differentiable ℝ f) (c : ContDiffAt ℝ 2 φ y)
    (dg : DifferentiableAt ℝ g y) (e : g =ᶠ[𝓝 y] fun z => cost f W (φ z)) (w : Coord) :
    D f W (φ y) (fderiv ℝ φ y w) = fderiv ℝ g y w := by
  apply Eq.symm
  apply fderiv_eq dg
  have a := (along_D df W c w).self_of_nhds
  rw [zero_smul,add_zero] at a
  exact a.congr_of_eventuallyEq ((along y w).eventually e)

lemma second_eq (X v a : Points 8) :
    secondTerm (fun i j t => deriv f t + W i j) (fun _ _ t => iteratedDeriv 2 f t) X v a =
      Q f W X v + D f W X (tangentAcc X v a) := by
  simp only [Q,D,LinearMap.coe_mk,AddHom.coe_mk,sumE,secondTerm,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [accel,edgeD,tangentAcc,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right]
  ring

lemma transfer_Q (df : Differentiable ℝ f) (df' : Differentiable ℝ (deriv f))
    (c : ContDiffAt ℝ 2 φ y) (h : ∀ᶠ t in 𝓝 y, UnitPoints (φ t))
    (dg : ContDiffAt ℝ 2 g y) (e : g =ᶠ[𝓝 y] fun z => cost f W (φ z))
    (stat : Stationary f W (φ y)) (w : Coord) :
    Q f W (φ y) (fderiv ℝ φ y w) = hessAt g y w := by
  have v : HasDerivAt (fun s : ℝ => φ (y+s•w)) (fderiv ℝ φ (y+(0:ℝ)•w) w) 0 :=
    line_gen (by rw [zero_smul,add_zero]; exact c.differentiableAt (by norm_num))
  have aux (i j t) : HasDerivAt (fun t => deriv f t + W i j) (iteratedDeriv 2 f t) t := by
    rw [iteratedDeriv_succ,iteratedDeriv_one]
    exact (df' t).hasDerivAt.add_const _
  have a := hasDerivAt_firstTerm (F1 := fun i j t => deriv f t + W i j)
    (F2 := fun _ _ t => iteratedDeriv 2 f t) aux v (accel_deriv c w)
  have u := hess_eq (w := w) dg (D1 := fun t : ℝ =>
    D f W (φ (y+t•w)) (fderiv ℝ φ (y+t•w) w))
    (by
      filter_upwards [along_D df W c w,((along y w).eventually e).eventually_nhds] with s hs he
      exact hs.congr_of_eventuallyEq he) a
  rw [zero_smul,add_zero,second_eq,stat _ (acceleration c w h),add_zero] at u
  exact u.symm

end Contact

end Sphere.Proofs.M549Work
