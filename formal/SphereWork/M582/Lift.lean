import SphereWork.M582.Tangent
import SphereWork.M582.Guard

noncomputable section
namespace Sphere.Proofs.M582Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open NormedSpace

variable {n d : ℕ} {X : Points n} {f : ℝ → ℝ}
    (e : Vec d ≃L[ℝ] sectionSpace X)

def moving (x a : Vec d) (A : skew) (t : ℝ) (i : Fin n) :=
  exp (t • A.val) (chart e (x+t • a) i)

private lemma moving_smooth (cx : Configuration X) (x a : Vec d) (A : skew) :
    ContDiff ℝ 2 (moving e x a A) := by
  have c : ContDiff ℝ 2 (fun t : ℝ => chart e (x+t • a)) :=
    ((chart_reg e cx).of_le (by decide)).comp (by fun_prop)
  have er : ContDiff ℝ 2 (fun t : ℝ => exp (t • A.val)) := by
    rw [contDiff_iff_contDiffAt]
    intro t
    exact (exp_analytic (𝕂 := ℝ) _).contDiffAt.comp t
      (show ContDiffAt ℝ 2 (fun t : ℝ => t • A.val) t by fun_prop)
  exact contDiff_pi.mpr fun i => er.clm_apply (contDiff_pi.mp c i)

lemma moving_shape (x a : Vec d) (A : skew) (t : ℝ) :
    shape (moving e x a A t) = shape (chart e (x+t • a)) := by
  let R := exp (t • A.val)
  have hr (p : E) : ‖R p‖ = ‖p‖ := by
    have z := exp_inner (t • A) p p
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at z
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp z
  let Q : O := (show E →ₗᵢ[ℝ] E from ⟨R.toLinearMap,hr⟩).toLinearIsometryEquiv rfl
  exact (shape_eq_iff _ _).mpr ⟨Q,Equiv.refl _,fun _ => rfl⟩

lemma moving_unit (cx : Configuration X) (x a : Vec d) (A : skew) (t : ℝ) :
    UnitPoints (moving e x a A t) := by
  obtain ⟨Q,σ,h⟩ := (shape_eq_iff _ _).mp (moving_shape e x a A t)
  intro i
  rw [h,Q.norm_map,chart_unit e cx _ _]

lemma moving_d (cx : Configuration X) (x a : Vec d) (A : skew) (v : Points n)
    (ev : ∀ i, v i = fderiv ℝ (chart e) x a i + A.val (chart e x i)) :
    HasDerivAt (moving e x a A) v 0 := by
  have h := ((chart_reg e cx).differentiable (by decide) x).hasFDerivAt
  apply hasDerivAt_pi.mpr
  intro i
  have d := hasDerivAt_pi.mp (h.comp_hasDerivAt_of_eq 0 (line_d x a 0) (by simp)) i
  have z := (hasDerivAt_exp_smul_const A.val (0:ℝ)).clm_apply d
  rw [zero_smul ℝ A.val,exp_zero,one_mul] at z
  rw [ev]
  simpa only [moving,Function.comp_apply,zero_smul,add_zero,one_apply_eq_self,add_comm] using z

/-- Lift a tangent vector to a path in the parametrization and the rotation
orbit. The contact energy is invariant under the rotation, while both
centroid blocks together have zero second variation on centred velocities. -/
lemma lift_hessian (cx : Configuration X) (hf : ContDiff ℝ 3 f) (q : ℝ) :
    ∀ᶠ x in 𝓝 (0 : Vec d), ∀ H : ℝ, Configuration (chart e x) → Centered (chart e x) →
      Lowest (aug f q H) (chart e x) →
      (∀ a, a ≠ 0 → 0 < hessAt (aug f q H ∘ chart e) x a) →
      ∀ v, Tangent (chart e x) v → Centered v → ¬ Rotational (chart e x) v →
        0 < secondVar (cappedPot f q 1 H) (chart e x) v := by
  filter_upwards [velocities e cx] with x hv
  intro H cy sy m h v tv sv nr
  obtain ⟨a,A,ne,eq⟩ := hv v tv nr
  have d := moving_d e cx x a A v eq
  have c₀ : moving e x a A 0 = chart e x := by
    funext i; rw [moving,zero_smul ℝ A.val,exp_zero,zero_smul,add_zero]; rfl
  have cF : ContDiff ℝ 2 (aug (n := n) f q H) := (aug_smooth hf _ _).of_le (by decide)
  have t := curve_dd cF cy m tv (moving_smooth e cx x a A)
    (moving_unit e cx x a A) c₀ d
  have en : (fun s => aug f q H (moving e x a A s)) =
      fun s : ℝ => (aug f q H ∘ chart e) (x+s • a) :=
    funext fun s => aug_shape _ _ _ (moving_shape e x a A s)
  have cl := cF.comp ((chart_reg e cx).of_le (by decide))
  rw [en,(line_dd cl x a).deriv,aug_sphere hf q H cy sy tv sv] at t
  exact (h a ne).trans_eq t

end Sphere.Proofs.M582Work
