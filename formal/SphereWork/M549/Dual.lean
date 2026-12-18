import SphereWork.M549.Parity

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

/-! A continuous right inverse for the eight step-two differentials.
The construction uses projected witnesses and the inverse of their
evaluation matrix. -/

namespace Contact
open Lift

structure Dual where
  v : Points 8 → Fin 8 → Points 8
  cont : ∀ i, ContinuousAt (fun X => v X i) optEight
  valid : ∀ᶠ X in 𝓝 optEight, UnitPoints X →
    (∀ i, Tangent X (v X i)) ∧
    ∀ i j, edgeD X (v X j) i (i+2) = if i = j then 1 else 0

private lemma dual_base (h : M534) (j : Fin 8) :
    ∃ u, Tangent optEight u ∧ ∀ i, edgeD optEight u i (i+2) = if i = j then 1 else 0 := by
  classical
  let B := Srows ∅
  let a : B ≃ Fin 8 :=
    { toFun := fun p => p.1.1
      invFun := fun i => ⟨(i,i+2),Or.inl rfl⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl (by
        rcases p.2 with k|k
        · exact k.symm
        · exact (Set.notMem_empty _ k.1).elim))
      right_inv := fun _ => rfl }
  let _ : Fintype B := Fintype.ofEquiv _ a.symm
  have ca : Fintype.card B = 8 := (Fintype.card_congr a).trans (Fintype.card_fin _)
  obtain ⟨u,t,e⟩ := surj_full (I := ∅) ca h.2.2.1 (fun p => if p.1.1 = j then 1 else 0)
  exact ⟨u,t,fun i => e ⟨(i,i+2),Or.inl rfl⟩⟩

theorem dual_exists (h : M534) : Nonempty Dual := by
  choose u t e using dual_base h
  let A := fun X : Points 8 => Matrix.of (fun i j : Fin 8 => edgeD X (projT X (u j)) i (i+2))
  have b : A optEight = 1 := by
    ext i j
    have a : projT optEight (u j) = u j := by
      funext k
      simp only [projT,t j k,zero_smul,sub_zero]
    simp only [A,Matrix.of_apply,a,e,Matrix.one_apply]
  have c : Continuous A := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [A,Matrix.of_apply,edgeD,projT]
    fun_prop
  have inv : ContinuousAt (fun X => (A X)⁻¹) optEight := by
    refine (continuousAt_matrix_inv _ ?_).comp c.continuousAt
    rw [b,Matrix.det_one,show (Ring.inverse : ℝ → ℝ) = Inv.inv by ext; rw [Ring.inverse_eq_inv]]
    exact continuousAt_inv₀ one_ne_zero
  let v := fun X j => ∑ i, (A X)⁻¹ i j • projT X (u i)
  refine ⟨v,?_,?_⟩
  · intro j
    refine tendsto_finsetSum _ fun i _ => ?_
    have a : ContinuousAt (fun X => (A X)⁻¹ i j) optEight :=
      (continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp inv)
    have r : Continuous (fun X => projT X (u i)) := by
      unfold projT
      refine continuous_pi fun k => ?_
      fun_prop
    exact (a.smul r.continuousAt).tendsto
  · have nz : (A optEight).det ≠ 0 := by rw [b,Matrix.det_one]; exact one_ne_zero
    filter_upwards [(c.matrix_det.continuousAt (x := optEight)).eventually_ne nz] with X hn hx
    refine ⟨fun j => tangent_sum _ (fun i => projT_tangent hx (u i)) _,?_⟩
    intro i j
    have eq := Matrix.mul_nonsing_inv (A X) (isUnit_iff_ne_zero.mpr hn)
    dsimp only [v]
    rw [edgeD_sum,← Matrix.one_apply,← eq,Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _

end Contact

end Sphere.Proofs.M549Work
