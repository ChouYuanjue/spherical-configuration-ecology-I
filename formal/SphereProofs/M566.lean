import SphereTasks.Part3
import SphereTasks.Part5
import SphereWork.M566.Local
import SphereWork.M566.Global

noncomputable section
open Filter Set
open scoped RealInnerProductSpace BigOperators Topology

namespace Sphere.Proofs
open Sphere.Tasks

namespace M566Final

open Sphere.Proofs.M566Work
open Sphere.Proofs.M566Aux

lemma shape_dist_le_two (hM320 : M320) {X : Points 7} (hX : design7 X) :
    dist (shape X) (shape reference7) ≤ 2 := by
  rw [Sphere.shape_dist_le_iff X reference7 (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨LinearIsometryEquiv.refl ℝ E, Equiv.refl (Fin 7), fun i => ?_⟩
  have h : (LinearIsometryEquiv.refl ℝ E) (reference7 ((Equiv.refl (Fin 7)) i)) =
      reference7 i := rfl
  rw [h]
  calc ‖X i - reference7 i‖ ≤ ‖X i‖ + ‖reference7 i‖ := norm_sub_le _ _
    _ = 2 := by rw [hX.1 i, reference_unit hM320 i]; norm_num

end M566Final

open M566Final

theorem verifiedM566 (hM310 : M310) (hM320 : M320) (hM322 : M322) (hM325 : M325)
    (hM507 : M507) (hM509 : M509) (hM512 : M512) : M566 := by
  unfold M566
  obtain ⟨H0loc, r, hr, hloc⟩ := M566Work.local_quadratic hM320 hM322 hM325
  obtain ⟨H0glob, hglob⟩ := M566Aux.complement_bound hM320 hM325 hr
  rw [Filter.eventually_atTop]
  refine ⟨max H0loc H0glob, ?_⟩
  intro H hH
  refine ⟨1 / 4, by norm_num, ?_⟩
  intro X hX
  by_cases hd : dist (shape X) (shape reference7) < r
  · have h1 := hloc H (le_trans (le_max_left _ _) hH) X hX hd
    have hd2 : 0 ≤ (dist (shape X) (shape reference7)) ^ 2 := sq_nonneg _
    nlinarith
  · have hdge : r ≤ dist (shape X) (shape reference7) := le_of_not_gt hd
    have h2 := hglob H (le_trans (le_max_right _ _) hH) X hX hdge
    rw [M566Aux.energy_eq H reference7, M566Aux.energy_eq H X]
    have hdist2 : (dist (shape X) (shape reference7)) ^ 2 ≤ 4 := by
      have hle := shape_dist_le_two hM320 hX
      have hdnn : 0 ≤ dist (shape X) (shape reference7) := dist_nonneg
      nlinarith
    nlinarith

end Sphere.Proofs
