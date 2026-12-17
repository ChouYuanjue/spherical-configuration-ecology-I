import SphereWork.M412.Mono
import SphereWork.M412.Mono2

set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
open scoped BigOperators
namespace Sphere.Proofs.M412Cert
open Sphere.Work.M412

def VLL12_3c : List (List Int) := [[16397468798695101577907491392379017, -12425800950536119619401919299988196, 5116565860110640844598743482252104, -6911008292714172760178348257411992, 0, 0, 0, 0, 0, 0, 0, 0, 40960000000000000000000000000000000], [-12425800950536119619401919299988196, -2872656502569609844797966862244880, 1913164403448338512136670427597224, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [5116565860110640844598743482252104, 1913164403448338512136670427597224, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [-6911008292714172760178348257411992, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [40960000000000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem VLL3_12_nonneg (u v : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalMono2Z 12 VLL12_3c u v := by
  have hsquare : Square 12 VLL12_3c := by
    unfold Square; constructor
    · rfl
    · intro i hi; interval_cases i <;> rfl
  have hchk : check2Z 43 (bern2Z 12 VLL12_3c) = true := by decide +kernel
  have h := check2Z_sound 43 (bern2Z 12 VLL12_3c) 12 (square_bern2Z hsquare) hchk u v hu0 hu1 hv0 hv1
  rw [bernEval2_bern2Z 12 (by norm_num) (by norm_num) hsquare u v] at h
  have hfac : (0:ℝ) < (Lbin 12 : ℝ) * (Lbin 12 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac


end Sphere.Proofs.M412Cert
end
