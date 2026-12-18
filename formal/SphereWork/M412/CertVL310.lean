import SphereWork.M412.Mono
import SphereWork.M412.Mono2

set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
open scoped BigOperators
namespace Sphere.Proofs.M412Cert
open Sphere.Work.M412

def VL10_3c : List (List Int) := [[135700152184677469205249808768, -15392010696391915253356766418, 133729126346556548890317669168, -185076915137277400897134963633, 0, 0, 0, 0, 0, 0, 512000000000000000000000000000], [-210336588330512753677083683418, -75530159994303080658285736608, 50438445757473081908312011629, 0, 0, 0, 0, 0, 0, 0, 0], [133729126346556548890317669168, 50438445757473081908312011629, 0, 0, 0, 0, 0, 0, 0, 0, 0], [-185076915137277400897134963633, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [512000000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem VL3_10_nonneg (u v : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalMono2Z 10 VL10_3c u v := by
  have hsquare : Square 10 VL10_3c := by
    unfold Square; constructor
    · rfl
    · intro i hi; interval_cases i <;> rfl
  have hchk : check2Z 43 (bern2Z 10 VL10_3c) = true := by decide +kernel
  have h := check2Z_sound 43 (bern2Z 10 VL10_3c) 10 (square_bern2Z hsquare) hchk u v hu0 hu1 hv0 hv1
  rw [bernEval2_bern2Z 10 (by norm_num) (by norm_num) hsquare u v] at h
  have hfac : (0:ℝ) < (Lbin 10 : ℝ) * (Lbin 10 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac


end Sphere.Proofs.M412Cert
end
