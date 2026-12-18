import SphereWork.M412.Mono
import SphereWork.M412.Mono2

set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
open scoped BigOperators
namespace Sphere.Proofs.M412Cert
open Sphere.Work.M412

def VL12_2c : List (List Int) := [[2496809784319119213189169030785108, -150890290899753229637124912075549, 1279141465027660211149685870563026, -1727752073178543190044587064352998, 0, 0, 0, 0, 0, 0, 0, 0, 10240000000000000000000000000000000], [-3702943003099706654990969848622049, -718164125642402461199491715561220, 478291100862084628034167606899306, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1279141465027660211149685870563026, 478291100862084628034167606899306, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [-1727752073178543190044587064352998, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [10240000000000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem VL2_12_nonneg (u v : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalMono2Z 12 VL12_2c u v := by
  have hsquare : Square 12 VL12_2c := by
    unfold Square; constructor
    · rfl
    · intro i hi; interval_cases i <;> rfl
  have hchk : check2Z 43 (bern2Z 12 VL12_2c) = true := by decide +kernel
  have h := check2Z_sound 43 (bern2Z 12 VL12_2c) 12 (square_bern2Z hsquare) hchk u v hu0 hu1 hv0 hv1
  rw [bernEval2_bern2Z 12 (by norm_num) (by norm_num) hsquare u v] at h
  have hfac : (0:ℝ) < (Lbin 12 : ℝ) * (Lbin 12 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac


end Sphere.Proofs.M412Cert
end
