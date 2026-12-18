import SphereWork.M549.ViewVel
import SphereWork.M549.Affine

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

lemma Family.g_diff2 {ℓ : ℝ} (P : Family ℓ) (δ : ℝ) :
    Differentiable ℝ (deriv (P.g δ)) := by
  intro t
  have a : ContDiffAt ℝ 1 (fderiv ℝ (P.g δ)) t :=
    (P.whole δ).contDiffAt.fderiv_right (by simp)
  exact (a.clm_apply (contDiffAt_const (c := (1:ℝ)))).differentiableAt one_ne_zero

namespace Family.Chart
open Contact
variable {ℓ : ℝ} {P : Family ℓ} {C : P.Chart} {δ : ℝ} {z : Coord}

lemma Patch.free_of_kernel (p : C.Patch δ z) (d : 0 < δ) (c : C.Critical δ z)
    (w : Coord) (h : kernel (C.view δ z) (cap δ) (fderiv ℝ (C.view δ) z w)) :
    P.free w := by
  have b := p.profile.self_of_nhds
  have a := edge_velocity (p.smooth.differentiableAt (by norm_num)) w
  have e := (along z w).eventually p.profile
  constructor
  · intro x
    have r := (((Model.dx z w 0).sub_const 1).const_mul (factor δ)).const_add (cap δ)
    have v := (a 2 3).unique (r.congr_of_eventuallyEq (e.mono fun _ u => u.rawX x))
    rw [h 2 3 (by decide) (b.tightX c x)] at v
    exact (mul_eq_zero.mp v.symm).resolve_left (factor_pos d).ne'
  · intro x
    have r := (((Model.dy z w 0).sub_const 1).const_mul (factor δ)).const_add (cap δ)
    have v := (a 1 2).unique (r.congr_of_eventuallyEq (e.mono fun _ u => u.rawY x))
    rw [h 1 2 (by decide) (b.tightY c x)] at v
    exact (mul_eq_zero.mp v.symm).resolve_left (factor_pos d).ne'

variable {R : Dual}

lemma Patch.stationary (p : C.Patch δ z) (d : 0 < δ) (c : C.Critical δ z)
    (k : Jet.A (P.J δ) = 2*ℓ*radius δ^2) (r : R.validAt (C.view δ z)) :
    Stationary (P.g δ) (C.weights R δ z) (C.view δ z) := by
  apply Dual.balance r (C.view_paired _ _)
  intro v t b q
  obtain ⟨w,a,rfl⟩ := p.span v t b q
  rw [map_add,D_rot,add_zero]
  exact (transfer_D ((P.whole δ).differentiable (by simp)) p.smooth
    ((c.affine_smooth 0).differentiableAt (by norm_num))
    (c.affine_eq d k p.profile 0) w).trans (c.affine_stationary _ _)

lemma Patch.positive_even (p : C.Patch δ z) (d : 0 < δ) (c : C.Critical δ z)
    (k : Jet.A (P.J δ) = 2*ℓ*radius δ^2)
    (a : Stationary (P.g δ) (C.weights R δ z) (C.view δ z))
    (v : Points 8) (n : v ≠ 0) (t : normalSlice (C.view δ z) v)
    (b : kernel (C.view δ z) (cap δ) v) (q : paired v) :
    0 < Q (P.g δ) (C.weights R δ z) (C.view δ z) v := by
  have f := p.profile.self_of_nhds
  obtain ⟨w,u,rfl⟩ := p.span v t.1 (b.bars_of f.locked) q
  have nw : w ≠ 0 := by
    intro e
    apply n
    apply Lift.normal_rot_zero t
    rw [e,map_zero,zero_add]
    exact Lift.rot_mem.mp ⟨u,rfl⟩
  have free : P.free w := by
    apply p.free_of_kernel d c w
    intro i j h e
    have r := b i j h e
    rwa [Lift.edgeD_add,Lift.edgeD_rot,add_zero] at r
  have e := transfer_Q ((P.whole δ).differentiable (by simp)) (P.g_diff2 δ) p.smooth
    (p.profile.mono fun _ h => h.cfg.2) (c.affine_smooth (C.beta R δ z))
    (c.affine_eq d k p.profile _) a w
  rw [Q_rot a f.cfg.2]
  exact lt_of_lt_of_eq (mul_pos (pow_pos (rad_pos d) 4) (c.curved w nw free))
    (e.trans (c.affine_hess _ _)).symm

end Family.Chart

end Sphere.Proofs.M549Work
