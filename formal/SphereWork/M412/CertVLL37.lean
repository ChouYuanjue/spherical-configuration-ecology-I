import SphereWork.M412.Mono
import SphereWork.M412.Mono2

set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
open scoped BigOperators
namespace Sphere.Proofs.M412Cert
open Sphere.Work.M412

def VLL7_3c : List (List Int) := [[72743978286829264123485, -61445480503369662202707, 82835833010496306595704, -123810641000559229842792, 0, 0, 0, 128000000000000000000000], [-61445480503369662202707, -46559798178784026861960, 31316749068292687475568, 0, 0, 0, 0, 0], [82835833010496306595704, 31316749068292687475568, 0, 0, 0, 0, 0, 0], [-123810641000559229842792, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [128000000000000000000000, 0, 0, 0, 0, 0, 0, 0]]

theorem VLL3_7_nonneg (u v : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalMono2Z 7 VLL7_3c u v := by
  have hsquare : Square 7 VLL7_3c := by
    unfold Square; constructor
    · rfl
    · intro i hi; interval_cases i <;> rfl
  have hchk : check2Z 43 (bern2Z 7 VLL7_3c) = true := by decide +kernel
  have h := check2Z_sound 43 (bern2Z 7 VLL7_3c) 7 (square_bern2Z hsquare) hchk u v hu0 hu1 hv0 hv1
  rw [bernEval2_bern2Z 7 (by norm_num) (by norm_num) hsquare u v] at h
  have hfac : (0:ℝ) < (Lbin 7 : ℝ) * (Lbin 7 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac


end Sphere.Proofs.M412Cert
end
