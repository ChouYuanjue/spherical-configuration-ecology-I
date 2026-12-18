/- Adapted from SphereWork/M582/Lift.lean by @inertia42 (PR #848),
   54f91d30149a4536332a0f2c9c66ce8c55cd94b1, CC BY-NC 4.0. -/
import SphereWork.M564.Tangent
import SphereWork.M564.Curve

noncomputable section
namespace Sphere.Proofs.M564Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open NormedSpace MeasureTheory

namespace Coords

variable (C : Coords)

def moving (x a : Z) (A : skew) (t : ℝ) (i : Fin 8) :=
  exp (t • A.val) (C.pts (x+t • a) i)

private lemma moving_smooth (x a : Z) (c : ContDiffAt ℝ 2 C.pts x) (A : skew) :
    ContDiffAt ℝ 2 (C.moving x a A) 0 := by
  have p : ContDiffAt ℝ 2 C.pts (x+(0:ℝ) • a) := by simpa using c
  have q := p.comp 0 (show ContDiffAt ℝ 2 (fun t : ℝ => x+t • a) 0 by fun_prop)
  have er : ContDiffAt ℝ 2 (fun t : ℝ => exp (t • A.val)) 0 :=
    (exp_analytic (𝕂 := ℝ) _).contDiffAt.comp 0
      (show ContDiffAt ℝ 2 (fun t : ℝ => t • A.val) 0 by fun_prop)
  exact contDiffAt_pi.mpr fun i => er.clm_apply (contDiffAt_pi.mp q i)

lemma moving_shape (x a : Z) (A : skew) (t : ℝ) :
    shape (C.moving x a A t) = shape (C.pts (x+t • a)) := by
  let R := exp (t • A.val)
  have hr (p : E) : ‖R p‖ = ‖p‖ := by
    have z := exp_inner (t • A) p p
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at z
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp z
  let Q : O := (show E →ₗᵢ[ℝ] E from ⟨R.toLinearMap,hr⟩).toLinearIsometryEquiv rfl
  exact (shape_eq_iff _ _).mpr ⟨Q,Equiv.refl _,fun _ => rfl⟩

lemma moving_unit (x a : Z) (A : skew) (t : ℝ) :
    UnitPoints (C.moving x a A t) := by
  obtain ⟨Q,σ,h⟩ := (shape_eq_iff _ _).mp (C.moving_shape x a A t)
  intro i
  rw [h,Q.norm_map,C.unit _ _]

lemma moving_d (x a : Z) (c : ContDiffAt ℝ 2 C.pts x) (A : skew) (v : Points 8)
    (ev : ∀ i, v i = fderiv ℝ C.pts x a i + A.val (C.pts x i)) :
    HasDerivAt (C.moving x a A) v 0 := by
  have h := (c.differentiableAt (by decide)).hasFDerivAt
  apply hasDerivAt_pi.mpr
  intro i
  have d := hasDerivAt_pi.mp (h.comp_hasDerivAt_of_eq 0 (line_d x a 0) (by simp)) i
  have z := (hasDerivAt_exp_smul_const A.val (0:ℝ)).clm_apply d
  rw [zero_smul ℝ A.val,exp_zero,one_mul] at z
  rw [ev]
  simpa only [moving,Function.comp_apply,zero_smul,add_zero,one_apply_eq_self,add_comm] using z

private lemma scaled_dd {f g : ℝ → ℝ} {p q t : ℝ} (c : ContDiffAt ℝ 2 f 0)
    (e : g =ᶠ[𝓝 0] fun s => p * f s + q) (h : HasDerivAt (deriv f) t 0) :
    deriv (deriv g) 0 = p*t := by
  have a : deriv g =ᶠ[𝓝 0] fun s => p * deriv f s := by
    refine e.deriv.trans ?_
    filter_upwards [c.eventually (by decide)] with s hs
    exact (((hs.differentiableAt (by decide)).hasDerivAt.const_mul p).add_const q).deriv
  exact a.deriv_eq.trans (h.const_mul p).deriv

lemma at_min :
    ∀ᶠ x in 𝓝 (0:Z), ∀ μ, 0 < atomMoment μ 4 → Minimum (dot (Laplace μ)) (C.pts x) →
      fderiv ℝ (C.F μ) x = 0 := by
  filter_upwards [(C.energy_eq.and C.config).eventually_nhds] with x h
  intro μ p m
  have hm : IsLocalMin (C.F μ) x := by
    filter_upwards [h] with y hy
    have a := m.2 _ hy.2
    rw [h.self_of_nhds.1 μ p,hy.1 μ p] at a
    exact le_of_mul_le_mul_left (le_of_add_le_add_right a) p
  exact hm.fderiv_eq_zero

lemma lift_hessian (h201 : M201) :
    ∀ᶠ x in 𝓝 (0:Z), ∀ μ, PosMeasure μ → 0 < atomMoment μ 4 →
      Minimum (dot (Laplace μ)) (C.pts x) →
      (∀ a, a ≠ 0 → 0 < hessAt (C.F μ) x a) →
      Nondegenerate (Laplace μ) (C.pts x) := by
  filter_upwards [C.velocities,C.pts_reg.eventually (by decide),C.F_near h201,
    C.energy_eq.eventually_nhds] with x lift cx reg rep
  intro μ h p m hess v tv nr
  obtain ⟨a,A,ne,ev⟩ := lift v tv nr
  have d := C.moving_d x a cx A v ev
  have c₀ : C.moving x a A 0 = C.pts x := by
    funext i; rw [moving,zero_smul ℝ A.val,exp_zero,zero_smul,add_zero]; rfl
  have hh := curve_dd (spectrum_reg (spectrum h201 h)) m tv (C.moving_smooth x a cx A)
    (C.moving_unit x a A) c₀ d
  have t : Tendsto (fun s : ℝ => x+s • a) (𝓝 0) (𝓝 x) := by
    simpa only [zero_smul,add_zero] using (line_d x a 0).continuousAt.tendsto
  have eq : (fun s => value (Laplace μ) (C.moving x a A s)) =ᶠ[𝓝 0]
      fun s : ℝ => atomMoment μ 4 * C.F μ (x+s • a) + offset μ := by
    filter_upwards [t.eventually rep] with s hs
    exact (energy_shape _ (C.moving_shape x a A s)).trans (hs μ p)
  have c : ContDiffAt ℝ 2 (C.F μ) (x+(0:ℝ) • a) := by simpa using reg μ h
  have r : ContDiffAt ℝ 2 (fun s : ℝ => C.F μ (x+s • a)) 0 :=
    c.comp 0 (show ContDiffAt ℝ 2 (fun t : ℝ => x+t • a) 0 by fun_prop)
  rw [scaled_dd r eq (line_dd (reg μ h) a)] at hh
  exact (mul_pos p (hess a ne)).trans_eq hh

end Coords

end Sphere.Proofs.M564Work
