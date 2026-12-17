import SphereWork.M412.Mono
import SphereWork.M412.Mono2

set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
open scoped BigOperators
namespace Sphere.Proofs.M412Cert
open Sphere.Work.M412

def VLL6_3c : List (List Int) := [[310055300776174299975, -273750259142253388743, 493034194518755278131, -784919439020535050547, 0, 0, 640000000000000000000], [-273750259142253388743, -275314301365050820926, 186625589021096175063, 0, 0, 0, 0], [493034194518755278131, 186625589021096175063, 0, 0, 0, 0, 0], [-784919439020535050547, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [640000000000000000000, 0, 0, 0, 0, 0, 0]]

theorem VLL3_6_nonneg (u v : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalMono2Z 6 VLL6_3c u v := by
  have hsquare : Square 6 VLL6_3c := by
    unfold Square; constructor
    · rfl
    · intro i hi; interval_cases i <;> rfl
  have hchk : check2Z 43 (bern2Z 6 VLL6_3c) = true := by decide +kernel
  have h := check2Z_sound 43 (bern2Z 6 VLL6_3c) 6 (square_bern2Z hsquare) hchk u v hu0 hu1 hv0 hv1
  rw [bernEval2_bern2Z 6 (by norm_num) (by norm_num) hsquare u v] at h
  have hfac : (0:ℝ) < (Lbin 6 : ℝ) * (Lbin 6 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac


end Sphere.Proofs.M412Cert
end
