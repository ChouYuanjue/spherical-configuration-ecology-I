/- Projection and the orbit derivative use the corresponding constructions in
   SphereWork/M582/{Exponential,Lift,Chart}.lean by @inertia42 (PR #848),
   54f91d30149a4536332a0f2c9c66ce8c55cd94b1, CC BY-NC 4.0. -/
import SphereWork.M564.Rotation
import SphereWork.M564.Rows

noncomputable section
namespace Sphere.Proofs.M564Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open NormedSpace

abbrev Tan := {w : Points 8 // Tangent B w}

def turns (A : skew) (t : ℝ) (i : Fin 8) := exp (t • A.val) (B i)

lemma turns_zero (A : skew) : turns A 0 = B := by
  funext i; rw [turns,zero_smul ℝ A.val,exp_zero]; rfl

lemma turns_d (A : skew) : HasDerivAt (turns A) (fun i => A.val (B i)) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  have h := (hasDerivAt_exp_smul_const A.val (0:ℝ)).clm_apply (hasDerivAt_const (0:ℝ) (B i))
  rw [zero_smul ℝ A.val,exp_zero,one_mul,map_zero,add_zero] at h
  exact h

lemma turns_shape (A : skew) (t : ℝ) : shape (turns A t) = shape B := by
  let R := exp (t • A.val)
  have hr (p : E) : ‖R p‖ = ‖p‖ := by
    have z := exp_inner (t • A) p p
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at z
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp z
  let Q : O := (show E →ₗᵢ[ℝ] E from ⟨R.toLinearMap,hr⟩).toLinearIsometryEquiv rfl
  exact (shape_eq_iff _ _).mpr ⟨Q,Equiv.refl _,fun _ => rfl⟩

lemma turns_both (h332 : M332) (A : skew) (t : ℝ) : both (turns A t) = 0 := by
  have hu (i) : ‖turns A t i‖ = 1 := by
    have z := exp_inner (t • A) (B i) (B i)
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,configured.2 i] at z
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp z
  exact both_move hu configured.2 (turns_shape A t) (base_both h332)

lemma turns_axis (A : skew) (t : ℝ) : axis (turns A t) = 0 := by
  have h : ⟪turns A t 0,turns A t 4⟫ = ⟪B 0,B 4⟫ := exp_inner (t • A) _ _
  rw [axis,h]; exact axis_zero

lemma normal_part (v : Tan) : ∃ w : V, ∃ A : skew,
    v.val = w.val + (fun i => A.val (B i)) := by
  obtain ⟨A,h⟩ := project B v.val
  let w : Points 8 := fun i => v.val i - A.val (B i)
  have nw : normalSlice B w := by
    refine ⟨fun i => ?_,?_⟩
    · have e := A.property (B i) (B i)
      rw [real_inner_comm (B i)] at e
      unfold w; rw [inner_sub_right,v.property i]; linarith
    · rintro z ⟨R,r,e⟩
      simp only [e]
      exact h ⟨R.toContinuousLinearMap,r⟩
  exact ⟨⟨w,nw⟩,A,funext fun i => (sub_add_cancel _ _).symm⟩

lemma path_zero (v : Points 8) : sphericalPath B v 0 = B :=
  funext fun i => Circle.p_zero B v i

lemma path_d (v : Points 8) : HasDerivAt (sphericalPath B v) v 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  simpa only [Circle.q_zero] using Circle.hasDerivAt_sphericalPath_apply B v i 0

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : Points 8 → W}

def lin (F : Points 8 → W) : V →L[ℝ] W :=
  (fderiv ℝ F B).comp (sectionSpace B).subtypeL

lemma lin_has (h : ContDiff ℝ 2 F) :
    HasFDerivAt (F ∘ sliceMap B) (lin F) 0 := by
  have c : HasFDerivAt F (fderiv ℝ F B) (sliceMap B 0) := by
    rw [slice_zero]; exact (h.differentiable (by decide) B).hasFDerivAt
  exact c.comp 0 (slice_strict configured).hasFDerivAt

lemma restrict_d (h : ContDiff ℝ 2 F) (rot : ∀ A t, F (turns A t) = 0)
    (v : Tan) (w : V) (A : skew) (e : v.val = w.val + fun i => A.val (B i)) :
    fderiv ℝ F B v.val = lin F w := by
  have d := (h.differentiable (by decide) B).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (turns_d A) (turns_zero A).symm
  change HasDerivAt (fun t => F (turns A t)) _ _ at d
  rw [funext (rot A)] at d
  rw [e,map_add,d.unique (hasDerivAt_const _ _),add_zero]; rfl

lemma path_reads (h : ContDiff ℝ 2 F) (rot : ∀ A t, F (turns A t) = 0)
    (v : Tan) (w : V) (A : skew) (e : v.val = w.val + fun i => A.val (B i))
    {r : ℕ} {a : Slot r} (g : W → ℝ) (c : ContDiff ℝ 2 g)
    (read : ∀ X : Points 8, UnitPoints X → components X r a = g (F X)) :
    deriv (fun t => components (sphericalPath B v.val t) r a) 0 =
      fderiv ℝ g (F B) (lin F w) := by
  have z : (fun t => components (sphericalPath B v.val t) r a) =
      (g ∘ F) ∘ sphericalPath B v.val :=
    funext fun t => read _ (fun i => Circle.sphericalPath_norm B v.val configured v.property i t)
  have d := (c.differentiable (by decide) _).hasFDerivAt.comp B
    (h.differentiable (by decide) B).hasFDerivAt
  rw [z,(d.comp_hasDerivAt_of_eq 0 (path_d v.val) (path_zero _).symm).deriv,
    ContinuousLinearMap.comp_apply,restrict_d h rot v w A e]

end Sphere.Proofs.M564Work
