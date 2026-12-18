/- Adapted from SphereWork/M584/Shape.lean by @inertia42 (PR #842),
   332c3d4824f4a1096ebdcfd6cfb86efc340433eb, CC BY-NC 4.0. -/
import SphereWork.M582.Move
import Mathlib.Tactic.FinCases

noncomputable section
namespace Sphere.Proofs.M582Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

variable {X Y : Points 8} {q : ℝ}

/-- The quarter-turn with the vertical sign reversed fixes no nonzero sum. -/
lemma spin (cx : Configuration X) (hx : HasType X D2d [4,4]) :
    ∃ Q : O, ∃ σ : Equiv.Perm (Fin 8), (∀ i, X (σ i) = Q (X i)) ∧
       (∀ p : E, Q p = p → p = 0) ∧ ∀ p, Q (Q (Q (Q p))) = p := by
  obtain ⟨R,e⟩ := hx.1
  let Y := fun i => R (X i)
  have m : turn (Real.pi/2) 1 (-1) ∈ FullGroup Y := by
    change turn (Real.pi/2) 1 (-1) ∈ FullGroup (fun i => R (X i))
    rw [e]
    exact ⟨1,1,Or.inl rfl,by norm_num⟩
  obtain ⟨⟨U,hU⟩,h⟩ := m
  rw [← hU] at h
  have ex (i) : ∃ j, Y j = U (Y i) := by
    change U (Y i) ∈ range Y
    rw [← show U '' range Y = range Y from h]
    exact ⟨_,⟨i,rfl⟩,rfl⟩
  choose σ hσ using ex
  have inj : Function.Injective σ := by
    intro i j h
    have yi : Function.Injective Y := R.injective.comp cx.1
    exact yi (U.injective (by rw [← hσ,h,hσ]))
  let π := Equiv.ofBijective σ
    ((Fintype.bijective_iff_injective_and_card σ).mpr ⟨inj,rfl⟩)
  let Q := R.trans (U.trans R.symm)
  refine ⟨Q,π,?_,fun p hp => ?_,fun p => ?_⟩
  · intro i
    apply R.injective
    change Y (σ i) = R (R.symm (U (Y i)))
    rw [R.apply_symm_apply,hσ]
  · have fix : turn (Real.pi/2) 1 (-1) (R p) = R p := by
      rw [← hU]
      change R.symm (U (R p)) = p at hp
      exact R.symm_apply_eq.mp hp
    apply R.injective
    rw [map_zero]
    have a := congrArg (fun p : E => p 0) fix
    have b := congrArg (fun p : E => p 1) fix
    have c := congrArg (fun p : E => p 2) fix
    simp [turn,xyz] at a b c
    ext i
    fin_cases i <;> simp <;> linarith

  · have a (x) : R (Q x) = turn (Real.pi/2) 1 (-1) (R x) := by
      rw [← hU]
      exact R.apply_symm_apply _
    apply R.injective
    simp only [a]
    ext i; fin_cases i <;> simp [turn,xyz]

lemma centered_of_type (cx : Configuration X) (hx : HasType X D2d [4,4]) :
    Centered X := by
  obtain ⟨Q,σ,h,e,_⟩ := spin cx hx
  apply e
  rw [map_sum]
  exact (Finset.sum_congr rfl (fun i _ => (h i).symm)).trans (Equiv.sum_comp σ X)

end Sphere.Proofs.M582Work
