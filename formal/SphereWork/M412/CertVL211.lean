import SphereWork.M412.Mono
import SphereWork.M412.Mono2

set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
open scoped BigOperators
namespace Sphere.Proofs.M412Cert
open Sphere.Work.M412

def VL11_2c : List (List Int) := [[57698857860907005851573399338557, -4381354842914594516423407152516, 37515944243192471011643311983888, -51148734371158150004055010579170, 0, 0, 0, 0, 0, 0, 0, 204800000000000000000000000000000], [-86490593828251636961725821114516, -21281597097432317126359242138468, 14172298139447675088765947710362, 0, 0, 0, 0, 0, 0, 0, 0, 0], [37515944243192471011643311983888, 14172298139447675088765947710362, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [-51148734371158150004055010579170, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [204800000000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem VL2_11_nonneg (u v : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalMono2Z 11 VL11_2c u v := by
  have hsquare : Square 11 VL11_2c := by
    unfold Square; constructor
    · rfl
    · intro i hi; interval_cases i <;> rfl
  have hchk : check2Z 43 (bern2Z 11 VL11_2c) = true := by decide +kernel
  have h := check2Z_sound 43 (bern2Z 11 VL11_2c) 11 (square_bern2Z hsquare) hchk u v hu0 hu1 hv0 hv1
  rw [bernEval2_bern2Z 11 (by norm_num) (by norm_num) hsquare u v] at h
  have hfac : (0:ℝ) < (Lbin 11 : ℝ) * (Lbin 11 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac


end Sphere.Proofs.M412Cert
end
