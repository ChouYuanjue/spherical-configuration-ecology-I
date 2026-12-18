import SphereWork.M618.Orbits
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.FinCases

noncomputable section
open scoped RealInnerProductSpace
namespace Sphere.Proofs.M618Work
open Sphere.Tasks

variable {X : Points 7}

private theorem rot_cases {Q : O} (hq : FullGroup (fun i => Q (X i)) = C2)
    {U : O} (hu : Preserves X U) :
    (∀ x, U x = x) ∨ ∀ x, Q (U x) = turn Real.pi 1 1 (Q x) := by
  let V := (Q.symm.trans U).trans Q
  have hv : (V : E → E) ∈ FullGroup (fun i => Q (X i)) := by
    refine ⟨⟨V,rfl⟩, ?_⟩
    unfold Preserves
    rw [show (fun i => Q (X i)) = Q ∘ X from rfl, Set.range_comp, Set.image_image]
    have e : (fun x => V (Q x)) = Q ∘ U := by ext x : 1; simp [V]
    rw [e,Set.image_comp,hu]
  rw [hq] at hv
  obtain ⟨j,hj⟩ := hv
  have hh (x : E) := congrFun hj (Q x)
  fin_cases j
  · left
    intro x
    apply Q.injective
    have e := hh x
    simp [V] at e
    rw [e]
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [turn,xyz]
  · right
    intro x
    simpa [V] using hh x

structure Axis (F : Frame X) where
  Q : O
  turn_eq : ∀ x, Q (F.R x) = turn Real.pi 1 1 (Q x)
  cases : ∀ U : O, Preserves X U → (∀ x, U x = x) ∨ ∀ x, U x = F.R x

theorem Frame.axis (F : Frame X) (hc : Configuration X)
    (ht : HasType X C2 [1,2,2,2]) : Nonempty (Axis F) := by
  obtain ⟨Q,hq⟩ := ht.1
  rcases rot_cases hq (U := F.R) F.symm_mem.2 with he|he
  · have hn : flip7 0 ≠ 0 := by decide
    exact (hn (F.σ.injective (hc.1 ((F.acts 0).symm.trans (he _))))).elim
  · refine ⟨Q,he,?_⟩
    intro U hu
    exact (rot_cases hq hu).imp_right fun h x => Q.injective ((h x).trans (he x).symm)

theorem Axis.full (F : Frame X) (a : Axis F) (hc : Configuration X) : FullRank X := by
  let S := Submodule.span ℝ (Set.range X)
  have h (i) : S.reflection (X i) = X i :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.subset_span (Set.mem_range_self i))
  have hp : Preserves X S.reflection := by
    unfold Preserves
    rw [← Set.range_comp,show S.reflection ∘ X = X from funext h]
  rcases a.cases _ hp with ha|ha
  · apply top_unique
    intro x _
    exact (Submodule.reflection_eq_self_iff x).mp (ha x)
  · have hn : flip7 0 ≠ 0 := by decide
    exact (hn (F.σ.injective (hc.1 ((F.acts 0).symm.trans
      ((ha _).symm.trans (h _)))))).elim

theorem Axis.fixed {F : Frame X} (a : Axis F) (hc : Configuration X)
    {v : Points 7} (hn : normalSlice X v)
    (he : ∀ i, v (F.σ (flip7 i)) = F.R (v (F.σ i))) : fixedSlice X v := by
  refine ⟨hn,?_⟩
  intro U τ h i
  have hp : Preserves X U := by
    unfold Preserves
    rw [← Set.range_comp,show U ∘ X = X ∘ τ from (funext h).symm,
      Set.range_comp,τ.surjective.range_eq,Set.image_univ]
  rcases a.cases U hp with hu|hu
  · rw [hc.1 ((h i).trans (hu _)),hu]
  · obtain ⟨j,rfl⟩ := F.σ.surjective i
    rw [hc.1 ((h _).trans ((hu _).trans (F.acts j))),hu,he]

end Sphere.Proofs.M618Work
