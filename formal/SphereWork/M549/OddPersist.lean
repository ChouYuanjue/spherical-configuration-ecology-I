import SphereWork.M549.Balance
import SphereWork.M549.Persist

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

namespace Contact
open Lift

lemma closed_normal : IsClosed {p : Points 8 × Points 8 | normalSlice p.1 p.2} := by
  let S := {p : Points 8 × Points 8 | Tangent p.1 p.2 ∧
    ∀ a, ∑ i, ⟪p.2 i,rot p.1 a i⟫ = 0}
  have e : {p : Points 8 × Points 8 | normalSlice p.1 p.2} = S := by
    ext p
    exact and_congr_right fun _ => ⟨fun h a => h _ (rot_mem.mp ⟨a,rfl⟩),by
      intro h v hv
      obtain ⟨a,rfl⟩ := rot_mem.mpr hv
      exact h a⟩
  rw [e]
  simp only [S,Tangent,ofPred_and,ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const)
    (isClosed_iInter fun a => isClosed_eq ?_ continuous_const)
  refine continuous_finsetSum _ fun i _ => ?_
  simp only [rot_apply]
  exact (by fun_prop : Continuous fun p : Points 8 × Points 8 => p.2 i).inner
    ((spin a).continuous_of_finiteDimensional.comp (by fun_prop))

lemma closed_test : IsClosed {p : Points 8 × Points 8 |
    normalSlice p.1 p.2 ∧ bars p.1 p.2 ∧ odd p.2} := by
  simp only [ofPred_and,bars,odd,ofPred_forall]
  refine closed_normal.inter (IsClosed.inter (isClosed_iInter fun i => isClosed_eq ?_ continuous_const)
    (isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop)))
  unfold edgeD
  fun_prop

variable {ℓ : ℝ} (P : Family ℓ)
private abbrev Data := ℝ × Points 8 × Weights

private lemma Q_continuous (X v : Points 8) (W : Weights) :
    ContinuousAt (fun z : Data × Points 8 => Q (P.g z.1.1) z.1.2.2 z.1.2.1 z.2)
      ((0,X,W),v) := by
  simp only [Q_eq]
  refine (P.second_joint (θ := fun z : Data × Points 8 => z.1.1)
    (X := fun z => z.1.2.1) (v := Prod.snd)
    (p := ((0,X,W),v)) (by fun_prop) rfl (by fun_prop) continuousAt_snd).add ?_
  unfold sumE accel
  exact (show Continuous (fun z : Data × Points 8 =>
    ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), z.1.2.2 i j *
      (2*⟪z.2 i,z.2 j⟫ - ⟪z.1.2.1 i,z.1.2.1 j⟫*(‖z.2 i‖^2 + ‖z.2 j‖^2))) by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    fun_prop).continuousAt

lemma odd_persists {X : Points 8} {W : Weights} (h : OddPositive (P.g 0) W X) :
    ∀ᶠ z in 𝓝 ((0:ℝ),X,W), OddPositive (P.g z.1) z.2.2 z.2.1 := by
  unfold OddPositive
  apply persist_directions
  · intro v nv
    by_cases ok : normalSlice X v ∧ bars X v ∧ odd v
    · have b := h v nv ok.1 ok.2.1 ok.2.2
      exact (continuousAt_const.eventually_lt (Q_continuous P X v W) b).mono fun _ c _ _ _ => c
    have n : Continuous (fun z : Data × Points 8 => (z.1.2.1,z.2)) := by fun_prop
    have u := n.tendsto (((0:ℝ),X,W),v)
    filter_upwards [u (closed_test.isOpen_compl.mem_nhds ok)] with p hp a b c
    exact (hp ⟨a,b,c⟩).elim
  · intro p v r hr t a b c
    have m := t (normal_iff.mp ((normal _).smul_mem r (normal_iff.mpr a)))
      (fun i => by rw [edgeD_smul,b i,mul_zero])
      (T_neg.mp (by rw [map_smul,T_neg.mpr c,smul_neg]))
    rw [Q_smul] at m
    exact pos_of_mul_pos_right m (sq_nonneg _)

end Contact

end Sphere.Proofs.M549Work
