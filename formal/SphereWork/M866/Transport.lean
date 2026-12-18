import SphereWork.M866.Variations

noncomputable section
namespace Sphere.Proofs.M866Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

variable (Q : O) (σ : Perm) {X v : P} {f : ℝ → ℝ}

lemma move_tangent (h : Tangent X v) : Tangent (move Q σ X) (move Q σ v) := by
  intro i
  simp only [move,Q.inner_map_map]
  exact h _

private lemma push_pull (u : P) : move Q σ (move Q.symm σ.symm u) = u := by
  funext i
  simp [move]

private lemma move_rotation (hv : Rotational X v) :
    Rotational (move Q σ X) (move Q σ v) := by
  obtain ⟨A,hA,e⟩ := hv
  let B := Q.toLinearEquiv.toLinearMap.comp (A.comp Q.symm.toLinearEquiv.toLinearMap)
  have b (x) : B x = Q (A (Q.symm x)) := rfl
  refine ⟨B,?_,fun i => ?_⟩
  · intro x y
    rw [← Q.symm.inner_map_map (B x),← Q.symm.inner_map_map x,b,b,
      Q.symm_apply_apply,Q.symm_apply_apply,hA]
  · simp only [move,b,e,Q.symm_apply_apply]

private lemma pull_tangent {u : P} (h : Tangent (move Q σ X) u) :
    Tangent X (move Q.symm σ.symm u) := by
  have a := move_tangent Q.symm σ.symm h
  rwa [unmove] at a

lemma move_stationary (hs : Stationary f X) : Stationary f (move Q σ X) := by
  intro u hu
  have h := hs _ (pull_tangent Q σ hu)
  rw [← move_first Q σ] at h
  simpa only [push_pull] using h

lemma move_nondegenerate (hn : Nondegenerate f X) : Nondegenerate f (move Q σ X) := by
  intro u hu hr
  have hne : ¬ Rotational X (move Q.symm σ.symm u) := by
    intro h
    apply hr
    simpa only [push_pull] using move_rotation Q σ h
  have h := hn _ (pull_tangent Q σ hu) hne
  rw [← move_second Q σ] at h
  simpa only [push_pull] using h

private lemma control_le :
    {b : ℝ → ℝ | ∃ v, Tangent X v ∧ b = groupedD X v} ⊆
      {b : ℝ → ℝ | ∃ v, Tangent (move Q σ X) v ∧ b = groupedD (move Q σ X) v} := by
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨_,move_tangent Q σ hv,(move_grouped Q σ X v).symm⟩

lemma move_control : groupControl (move Q σ X) = groupControl X := by
  have a := control_le (X := move Q σ X) Q.symm σ.symm
  rw [unmove] at a
  unfold groupControl
  rw [Subset.antisymm a (control_le Q σ)]

end Sphere.Proofs.M866Work
