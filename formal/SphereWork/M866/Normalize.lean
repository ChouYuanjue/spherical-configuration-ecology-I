import SphereWork.M866.Stereo
import SphereWork.M866.Relabel

noncomputable section
namespace Sphere.Proofs.M866Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

lemma bounded (h855 : M855) {X : P} (h : smallSeven X)
    (h0 : X 0 = north) (h1 : X 1 1 = 0) (hp : 0 < X 1 0) :
    chartSeven (coords X) = X ∧ chartBounds7 (coords X) := by
  have hZ (i : Fin 6) : -499/500 < X i.succ 2 ∧ X i.succ 2 ≤ sevenCut := by
    simpa only [h0,north_dot] using dot_range h855 h i
  have pos (i : Fin 6) : 0 < 1 + X i.succ 2 := by linarith [(hZ i).1]
  have eq (i : Fin 6) : ((coords X).1 i)^2 + ((coords X).2 i)^2 =
      (1-X i.succ 2)/(1+X i.succ 2) := radius_sq (h.1.2 _) (pos i)
  constructor
  · funext i
    cases i using Fin.cases with
    | zero => exact h0.symm
    | succ i => exact stereo_of_unit (h.1.2 _) (pos i)
  have zero : (coords X).2 0 = 0 := by
    change X 1 1 / (1 + X 1 2) = 0
    rw [h1,zero_div]
  refine ⟨zero,?_,?_⟩
  · have hv : 0 < (coords X).1 0 := div_pos hp (pos 0)
    have hu := (hZ 0).2
    unfold sevenCut at hu
    have hh : 9/16 < ((coords X).1 0)^2 + ((coords X).2 0)^2 := by
      rw [eq,lt_div_iff₀ (pos 0)]
      linarith
    rw [zero] at hh
    nlinarith
  · intro i
    rw [eq,div_lt_iff₀ (pos i)]
    linarith [(hZ i).1]

theorem normalize (h855 : M855) {X : P} (h : smallSeven X)
    (hr : (repeatedEdges X).Nonempty) :
    ∃ (Q : O) (σ : Perm) (b : Bool) (p : Params),
      chartSeven p = move Q σ X ∧ chartBounds7 p ∧ standard (move Q σ X) b := by
  obtain ⟨σ,b,hb⟩ := relabel hr
  have hs : smallSeven (X ∘ σ) := move_small (LinearIsometryEquiv.refl ℝ E) σ h
  obtain ⟨Q,h0,h1,hp⟩ := frame h855 hs
  obtain ⟨he,hbounds⟩ := bounded h855 (move_small Q σ h) h0 h1 hp
  refine ⟨Q,σ,b,_,he,hbounds,?_⟩
  simpa only [standard,move,Q.inner_map_map,Function.comp_apply] using hb

end Sphere.Proofs.M866Work
