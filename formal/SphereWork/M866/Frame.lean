import SphereWork.M866.Move
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Sphere.Proofs.M866Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open scoped InnerProductSpace

def north := xyz 0 0 1

lemma inner3 (x y : E) :
    ⟪x,y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply,Fin.sum_univ_succ,RCLike.inner_apply]
  ring

lemma north_dot (x : E) : ⟪north,x⟫ = x 2 := by
  simp [inner3,north,xyz]

lemma xyz_unit {a b c : ℝ} (h : a^2 + b^2 + c^2 = 1) : ‖xyz a b c‖ = 1 := by
  have he : ⟪xyz a b c,xyz a b c⟫ = 1 := by
    rw [inner3]
    simpa [xyz,sq] using h
  rw [real_inner_self_eq_norm_sq] at he
  nlinarith [norm_nonneg (xyz a b c)]

lemma dot_range (h855 : M855) {X : P} (h : smallSeven X) (i : Fin 6) :
    -499/500 < ⟪X 0,X i.succ⟫ ∧ ⟪X 0,X i.succ⟫ ≤ sevenCut :=
  ⟨(h855 X h).1 _ ⟨0,i.succ,Fin.succ_pos _,rfl⟩,h.2.1 _ _ (Fin.succ_pos _)⟩

/-- Two reflections prescribe the first point and the azimuth of the
second one. The second normal is perpendicular to the north pole. -/
lemma frame (h855 : M855) {X : P} (h : smallSeven X) :
    ∃ Q : O, Q (X 0) = north ∧ Q (X 1) 1 = 0 ∧ 0 < Q (X 1) 0 := by
  have hn : ‖north‖ = 1 := xyz_unit (by norm_num)
  let t := ⟪X 0,X 1⟫
  have ht : -499/500 < t ∧ t ≤ sevenCut := dot_range h855 h 0
  have hsq : 0 < 1-t^2 := by
    unfold sevenCut at ht
    nlinarith [mul_pos (show 0 < 1 - t by linarith) (show 0 < 1+t by linarith)]
  let Y := xyz (Real.sqrt (1-t^2)) 0 t
  have hy : ‖Y‖ = 1 := xyz_unit (by rw [Real.sq_sqrt hsq.le]; ring)
  let U : O := (ℝ ∙ (X 0 - north))ᗮ.reflection
  have hu : U (X 0) = north := Submodule.reflection_sub ((h.1.2 0).trans hn.symm)
  let V : O := (ℝ ∙ (U (X 1) - Y))ᗮ.reflection
  have hv : V (U (X 1)) = Y :=
    Submodule.reflection_sub (by rw [U.norm_map,h.1.2,hy])
  have hz : V north = north := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left,inner_sub_right,north_dot Y,← hu,
      U.inner_map_map]
    exact sub_eq_zero.mpr rfl
  refine ⟨U.trans V,?_,?_,?_⟩
  · change V (U (X 0)) = north
    rw [hu,hz]
  · change V (U (X 1)) 1 = 0
    rw [hv]; rfl
  · change 0 < V (U (X 1)) 0
    rw [hv]
    exact Real.sqrt_pos.mpr hsq

end Sphere.Proofs.M866Work
