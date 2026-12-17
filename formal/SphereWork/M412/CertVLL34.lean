import SphereWork.M412.Mono
import SphereWork.M412.Mono2

set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
open scoped BigOperators
namespace Sphere.Proofs.M412Cert
open Sphere.Work.M412

def VLL4_3c : List (List Int) := [[2192853404290014, -2150270874906066, 9054535269745359, -22424837401214154, 16000000000000000], [-2150270874906066, -5247485186294430, 3744050319518202, 0, 0], [9054535269745359, 3744050319518202, 0, 0, 0], [-22424837401214154, 0, 0, 0, 0], [16000000000000000, 0, 0, 0, 0]]

theorem VLL3_4_nonneg (u v : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalMono2Z 4 VLL4_3c u v := by
  have hsquare : Square 4 VLL4_3c := by
    unfold Square; constructor
    · rfl
    · intro i hi; interval_cases i <;> rfl
  have hchk : check2Z 43 (bern2Z 4 VLL4_3c) = true := by decide +kernel
  have h := check2Z_sound 43 (bern2Z 4 VLL4_3c) 4 (square_bern2Z hsquare) hchk u v hu0 hu1 hv0 hv1
  rw [bernEval2_bern2Z 4 (by norm_num) (by norm_num) hsquare u v] at h
  have hfac : (0:ℝ) < (Lbin 4 : ℝ) * (Lbin 4 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac


end Sphere.Proofs.M412Cert
end
