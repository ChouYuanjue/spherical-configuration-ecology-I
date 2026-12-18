import SphereWork.M412.Mono
import SphereWork.M412.Mono2

set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
open scoped BigOperators
namespace Sphere.Proofs.M412Cert
open Sphere.Work.M412

def VL14_3c : List (List Int) := [[228716559673156530615006807401113506252, -10970657910034700210115023723420989827, 92219112734474239371938182356560162556, -122803052043878921453635230304558382586, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1638400000000000000000000000000000000000], [-339264191615491117564413772004185321827, -51915230368293886769262177947901070692, 34526712755105990098727989807072993050, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [92219112734474239371938182356560162556, 34526712755105990098727989807072993050, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [-122803052043878921453635230304558382586, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1638400000000000000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem VL3_14_nonneg (u v : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalMono2Z 14 VL14_3c u v := by
  have hsquare : Square 14 VL14_3c := by
    unfold Square; constructor
    · rfl
    · intro i hi; interval_cases i <;> rfl
  have hchk : check2Z 43 (bern2Z 14 VL14_3c) = true := by decide +kernel
  have h := check2Z_sound 43 (bern2Z 14 VL14_3c) 14 (square_bern2Z hsquare) hchk u v hu0 hu1 hv0 hv1
  rw [bernEval2_bern2Z 14 (by norm_num) (by norm_num) hsquare u v] at h
  have hfac : (0:ℝ) < (Lbin 14 : ℝ) * (Lbin 14 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac


end Sphere.Proofs.M412Cert
end
