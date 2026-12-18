import SphereWork.M549.Position
import SphereWork.M549.OddPersist

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

namespace Contact
open Lift

lemma D_unweighted (f : ℝ → ℝ) (X v : Points 8) :
    D f (coeff 0 0 0) X v = firstVar f X v := by
  rw [D_eq,coeff_sum _ _ _ _ (edgeD_symm X v)]
  simp

lemma Q_at_base (f : ℝ → ℝ) (b : ℝ) (v : Points 8) :
    Q f (coeff (fun _ => b) 0 0) optEight v =
      secondVar f optEight v + b *
        ∑ i, (2*⟪v i,v (i+2)⟫ - codeQ*(‖v i‖^2 + ‖v (i+2)‖^2)) := by
  rw [Q_eq,coeff_sum _ _ _ _ (accel_symm optEight v)]
  simp only [zero_mul,add_zero,← Finset.mul_sum,accel,lock_base _]

lemma initial {ℓ : ℝ} (P : Family ℓ) (R : Dual) (h519 : M519) (h535 : M535) :
    (∀ i, 0 < R.beta (P.g 0) 0 0 optEight i) ∧
      OddPositive (P.g 0) (R.weights (P.g 0) 0 0 optEight) optEight := by
  obtain ⟨_,hk,w,l,c,hw,h⟩ := P.spectrum.self_of_nhds
  have a := R.valid.self_of_nhds h519.1.2
  have e : R.beta (P.g 0) 0 0 optEight = fun _ => betaF w l := by
    funext j
    rw [Dual.beta,D_unweighted,firstVar_code h535 h519 h hw _ (a.1 j)]
    simp [a.2]
  rw [Dual.weights,e]
  refine ⟨fun _ => betaF_pos h535 hk hw,?_⟩
  intro v hv n k o
  rw [Q_at_base]
  exact oddCurv_code h535 h519 h hw hk v n.1 (fun t => hv (normal_rot_zero n t)) k
    (fun i => by rw [o i,half_eq,halfTurn_ez])

end Contact

end Sphere.Proofs.M549Work
