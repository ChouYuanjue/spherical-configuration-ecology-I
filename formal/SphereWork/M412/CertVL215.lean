import SphereWork.M412.Mono
import SphereWork.M412.Mono2

set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
open scoped BigOperators
namespace Sphere.Proofs.M412Cert
open Sphere.Work.M412

def VL15_2c : List (List Int) := [[23416770246584017262035206395279746393974, -723744099707540030459060871467687437251, 6069968896730095314359737444892334496761, -8043318924923845505963796012736483095909, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 163840000000000000000000000000000000000000], [-33934066346257203402505918488078551044251, -3424661914335518584866909597078197344266, 2277186375432342928245265313131204390527, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [6069968896730095314359737444892334496761, 2277186375432342928245265313131204390527, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [-8043318924923845505963796012736483095909, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [163840000000000000000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem VL2_15_nonneg (u v : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalMono2Z 15 VL15_2c u v := by
  have hsquare : Square 15 VL15_2c := by
    unfold Square; constructor
    · rfl
    · intro i hi; interval_cases i <;> rfl
  have hchk : check2Z 43 (bern2Z 15 VL15_2c) = true := by decide +kernel
  have h := check2Z_sound 43 (bern2Z 15 VL15_2c) 15 (square_bern2Z hsquare) hchk u v hu0 hu1 hv0 hv1
  rw [bernEval2_bern2Z 15 (by norm_num) (by norm_num) hsquare u v] at h
  have hfac : (0:ℝ) < (Lbin 15 : ℝ) * (Lbin 15 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac


end Sphere.Proofs.M412Cert
end
