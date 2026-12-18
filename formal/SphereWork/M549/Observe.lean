import SphereWork.M549.Probe
import SphereWork.M549.Chain

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

namespace Contact

def observe (δ : ℝ) (t : Coord) : Coord :=
  let a := Real.sqrt (cap δ) * Real.exp t.1
  let b := Real.sqrt (cap δ) * Real.exp t.2.1
  (a,-b,R b * Real.cos (Real.pi/4 + t.2.2))

lemma read_shape (δ : ℝ) (z : Coord) :
    read (shapeAt δ z) = observe δ (stretch δ z) := by
  rw [as_ring]
  rfl

lemma observe_reg : ContDiffAt ℝ ∞ (Function.uncurry observe) (0,0) := by
  have a : ContDiffAt ℝ ∞ (fun p : ℝ × Coord => Real.sqrt (cap p.1)) (0,0) :=
    ContDiffAt.sqrt (by unfold cap; fun_prop) (by rw [cap_zero]; exact q_pos.ne')
  have b := a.mul (show ContDiffAt ℝ ∞ (fun p : ℝ × Coord => Real.exp p.2.2.1) (0,0) by fun_prop)
  refine ContDiffAt.prodMk (a.mul (by fun_prop)) (b.neg.prodMk ?_)
  have r := (contDiffAt_const (c := (1:ℝ))).sub (b.pow 2)
  refine (r.sqrt ?_).mul (by fun_prop)
  simpa [sq_sqrt_q] using (sub_pos.mpr q_lt_one).ne'

private lemma observe_zero {w : Coord} (h : fderiv ℝ (observe 0) 0 w = 0) : w = 0 := by
  have c : DifferentiableAt ℝ (observe 0) 0 :=
    (fixed_smooth observe_reg).differentiableAt (by simp)
  have l : HasDerivAt (fun t : ℝ => t•w) w 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const w
  have d : HasDerivAt (fun t : ℝ => observe 0 (t•w)) 0 0 := by
    have b : HasFDerivAt (observe 0) (fderiv ℝ (observe 0) 0) ((0:ℝ)•w) := by
      rw [zero_smul]; exact c.hasFDerivAt
    exact (b.comp_hasDerivAt 0 l).congr_deriv h
  have x : HasDerivAt (fun t : ℝ => Real.sqrt codeQ * Real.exp (t*w.1)) 0 0 := by
    simpa [observe] using d.hasFDerivAt.fst.hasDerivAt
  have y : HasDerivAt (fun t : ℝ => -(Real.sqrt codeQ * Real.exp (t*w.2.1))) 0 0 := by
    simpa [observe] using d.hasFDerivAt.snd.fst.hasDerivAt
  have a := x.unique (((hasDerivAt_id' (0:ℝ)).mul_const w.1).exp.const_mul _)
  have b := y.unique ((((hasDerivAt_id' (0:ℝ)).mul_const w.2.1).exp.const_mul _).neg)
  have i : w.1 = 0 := by simpa [sqrt_q_pos.ne'] using a.symm
  have j : w.2.1 = 0 := by simpa [sqrt_q_pos.ne'] using b.symm
  have z : HasDerivAt (fun t : ℝ =>
      R (Real.sqrt codeQ) * Real.cos (Real.pi/4 + t*w.2.2)) 0 0 := by
    simpa [observe,j] using d.hasFDerivAt.snd.snd.hasDerivAt
  have r : 0 < R (Real.sqrt codeQ) := R_pos (by rw [sq_sqrt_q]; exact q_lt_one)
  have s := z.unique ((((hasDerivAt_id' (0:ℝ)).mul_const w.2.2).const_add
    (Real.pi/4)).cos.const_mul _)
  have k : w.2.2 = 0 := by
    have pos : Real.sqrt 2 / 2 ≠ 0 := by positivity
    simpa [r.ne',pos] using s.symm
  exact Prod.ext i (Prod.ext j k)

lemma observe_near :
    ∀ᶠ p in 𝓝 ((0:ℝ),(0:Coord)), DifferentiableAt ℝ (observe p.1) p.2 ∧
      Function.Injective (fderiv ℝ (observe p.1) p.2) := by
  have c : ContDiffAt ℝ 1 (Function.uncurry observe) (0,0) := observe_reg.of_le (by simp)
  have u := joint_fderiv c (m := 0) (by norm_num)
  have i : Function.Injective (fderiv ℝ (observe 0) 0) := by
    intro a b e
    exact sub_eq_zero.mp (observe_zero (by rw [map_sub,e,sub_self]))
  filter_upwards [c.eventually (by norm_num),u.continuousAt.eventually
    (ContinuousLinearMap.isOpen_injective.eventually_mem i)] with p hp hi
  exact ⟨(fixed_smooth hp).differentiableAt one_ne_zero,hi⟩

end Contact

end Sphere.Proofs.M549Work
