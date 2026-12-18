import SphereWork.M412.Mono
import SphereWork.M412.Mono2

set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
open scoped BigOperators
namespace Sphere.Proofs.M412Cert
open Sphere.Work.M412

def VL5_2c : List (List Int) := [[616355092971643752, -230440799763336213, 2536988926234055661, -4555963465389232983, 0, 3200000000000000000], [-1098531921834858213, -1418029782343590942, 974694707280941535, 0, 0, 0], [2536988926234055661, 974694707280941535, 0, 0, 0, 0], [-4555963465389232983, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [3200000000000000000, 0, 0, 0, 0, 0]]

theorem VL2_5_nonneg (u v : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalMono2Z 5 VL5_2c u v := by
  have hsquare : Square 5 VL5_2c := by
    unfold Square; constructor
    · rfl
    · intro i hi; interval_cases i <;> rfl
  have hchk : check2Z 43 (bern2Z 5 VL5_2c) = true := by decide +kernel
  have h := check2Z_sound 43 (bern2Z 5 VL5_2c) 5 (square_bern2Z hsquare) hchk u v hu0 hu1 hv0 hv1
  rw [bernEval2_bern2Z 5 (by norm_num) (by norm_num) hsquare u v] at h
  have hfac : (0:ℝ) < (Lbin 5 : ℝ) * (Lbin 5 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac


end Sphere.Proofs.M412Cert
end
