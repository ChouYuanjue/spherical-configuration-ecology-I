import SphereWork.M564.Projection

noncomputable section
namespace Sphere.Proofs.M564Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open Module

lemma rank_bound {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {F : Points 8 → W} (h : ContDiff ℝ 2 F) (rot : ∀ A t, F (turns A t) = 0)
    (r : ℕ) (reads : ∀ j : Fin (r+1), Reads F j.val) :
    prismMomentRank r ≤ finrank ℝ (LinearMap.range (lin F).toLinearMap) := by
  choose P A e using normal_part
  let D := (lin F).toLinearMap
  let R := LinearMap.range D
  let L : (R →ₗ[ℝ] ℝ) →ₗ[ℝ] (Tan → ℝ) :=
    { toFun := fun g v => g (D.rangeRestrict (P v))
      map_add' := by intro a b; rfl
      map_smul' := by intro a b; rfl }
  let row (p : (j : Fin (r+1)) × Slot j.val) (v : Tan) :=
    deriv (fun t => components (sphericalPath B v.val t) p.1.val p.2) 0
  have le : Submodule.span ℝ (Set.range row) ≤ LinearMap.range L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨j,a⟩,rfl⟩
    obtain ⟨g,c,hg⟩ := reads j a
    refine ⟨(fderiv ℝ g (F B)).toLinearMap.comp R.subtype,?_⟩
    funext v
    exact (path_reads h rot v (P v) (A v) (e v) g c hg).symm
  have b := (Submodule.finrank_mono le).trans (LinearMap.finrank_range_le L)
  rw [finrank_linearMap,finrank_self,mul_one] at b
  exact b

lemma strong_onto (h332 : M332) (h562 : M562) : Function.Surjective (lin strong) := by
  have b := rank_bound strong_reg (fun A t => congrArg Prod.fst (turns_both h332 A t)) 2 strong_reads
  rw [h562.2.1] at b
  have le : finrank ℝ (Vec 8) ≤ finrank ℝ (LinearMap.range (lin strong).toLinearMap) := by
    simpa [Vec] using b
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq
    (le_antisymm (Submodule.finrank_le _) le))

lemma kernel_le (h332 : M332) (h562 : M562) :
    finrank ℝ (LinearMap.ker (lin both).toLinearMap) ≤ 1 := by
  have b := rank_bound both_reg (turns_both h332) 3 both_reads
  rw [h562.2.2] at b
  have e := (lin both).toLinearMap.finrank_range_add_finrank_ker
  rw [dimV] at e
  omega

lemma both_lin (v : V) : lin both v = (lin strong v,lin cub v) := by
  have h : HasFDerivAt both ((fderiv ℝ strong B).prod (fderiv ℝ cub B)) B :=
    (strong_reg.differentiable (by decide) B).hasFDerivAt.prodMk
      (cub_reg.differentiable (by decide) B).hasFDerivAt
  unfold lin
  rw [h.fderiv]
  rfl

private lemma twist_tangent {v : Points 8} (d : HasDerivAt twist v 0) : Tangent B v := by
  intro i
  have a := hasDerivAt_pi.mp d i
  have b := a.inner ℝ a
  have h : (fun t => ⟪twist t i,twist t i⟫) = fun _ => (1:ℝ) := by
    funext t; rw [real_inner_self_eq_norm_sq,twist_unit t i,one_pow]
  rw [h] at b
  have z := b.unique (hasDerivAt_const _ _)
  rw [twist_zero,real_inner_comm (B i)] at z
  linarith

/-- The angle gives the missing thirteenth direction. -/
lemma twist_dir (h332 : M332) (h422 : M422) :
    ∃ v : V, lin both v = 0 ∧ lin axis v ≠ 0 := by
  have d := (twist_reg.differentiable (by decide) 0).hasDerivAt
  let v : Tan := ⟨_,twist_tangent d⟩
  obtain ⟨w,A,e⟩ := normal_part v
  refine ⟨w,?_,?_⟩
  · have z := (both_reg.differentiable (by decide) B).hasFDerivAt.comp_hasDerivAt_of_eq
      0 d twist_zero.symm
    rw [show both ∘ twist = fun _ => 0 from funext (twist_both h332 h422)] at z
    rw [← restrict_d both_reg (turns_both h332) v w A e]
    exact z.unique (hasDerivAt_const _ _)
  · rw [← restrict_d axis_reg turns_axis v w A e]
    have z := (axis_reg.differentiable (by decide) B).hasFDerivAt.comp_hasDerivAt_of_eq
      0 d twist_zero.symm
    exact (z.unique axis_deriv).symm ▸ axis_survives

end Sphere.Proofs.M564Work
