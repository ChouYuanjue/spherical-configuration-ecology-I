import SphereWork.M412.Mono
import SphereWork.M412.Mono2

set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
open scoped BigOperators
namespace Sphere.Proofs.M412Cert
open Sphere.Work.M412

def VLL10_3c : List (List Int) := [[539942347129327243092263886741, -420673176661025507354167366836, 267458252693113097780635338336, -370153830274554801794269927266, 0, 0, 0, 0, 0, 0, 1024000000000000000000000000000], [-420673176661025507354167366836, -151060319988606161316571473216, 100876891514946163816624023258, 0, 0, 0, 0, 0, 0, 0, 0], [267458252693113097780635338336, 100876891514946163816624023258, 0, 0, 0, 0, 0, 0, 0, 0, 0], [-370153830274554801794269927266, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1024000000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem VLL3_10_nonneg (u v : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalMono2Z 10 VLL10_3c u v := by
  have hsquare : Square 10 VLL10_3c := by
    unfold Square; constructor
    · rfl
    · intro i hi; interval_cases i <;> rfl
  have hchk : check2Z 43 (bern2Z 10 VLL10_3c) = true := by decide +kernel
  have h := check2Z_sound 43 (bern2Z 10 VLL10_3c) 10 (square_bern2Z hsquare) hchk u v hu0 hu1 hv0 hv1
  rw [bernEval2_bern2Z 10 (by norm_num) (by norm_num) hsquare u v] at h
  have hfac : (0:ℝ) < (Lbin 10 : ℝ) * (Lbin 10 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac


end Sphere.Proofs.M412Cert
end
