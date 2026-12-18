import SphereWork.M412.Mono
import SphereWork.M412.Mono2

set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
open scoped BigOperators
namespace Sphere.Proofs.M412Cert
open Sphere.Work.M412

def VLL9_3c : List (List Int) := [[2933877188398848889474182150, -2333030811669267453581589909, 1883374014219459084057600441, -2649411764502106825599266601, 0, 0, 0, 0, 0, 5120000000000000000000000000], [-2333030811669267453581589909, -1067875879680545436528211098, 713750378392673303652308421, 0, 0, 0, 0, 0, 0, 0], [1883374014219459084057600441, 713750378392673303652308421, 0, 0, 0, 0, 0, 0, 0, 0], [-2649411764502106825599266601, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [5120000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem VLL3_9_nonneg (u v : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalMono2Z 9 VLL9_3c u v := by
  have hsquare : Square 9 VLL9_3c := by
    unfold Square; constructor
    · rfl
    · intro i hi; interval_cases i <;> rfl
  have hchk : check2Z 43 (bern2Z 9 VLL9_3c) = true := by decide +kernel
  have h := check2Z_sound 43 (bern2Z 9 VLL9_3c) 9 (square_bern2Z hsquare) hchk u v hu0 hu1 hv0 hv1
  rw [bernEval2_bern2Z 9 (by norm_num) (by norm_num) hsquare u v] at h
  have hfac : (0:ℝ) < (Lbin 9 : ℝ) * (Lbin 9 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac


end Sphere.Proofs.M412Cert
end
