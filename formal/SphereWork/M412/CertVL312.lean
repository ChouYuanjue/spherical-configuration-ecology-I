import SphereWork.M412.Mono
import SphereWork.M412.Mono2

set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
open scoped BigOperators
namespace Sphere.Proofs.M412Cert
open Sphere.Work.M412

def VL12_3c : List (List Int) := [[4113664390788209846716947116111361, -301780581799506459274249824151098, 2558282930055320422299371741126052, -3455504146357086380089174128705996, 0, 0, 0, 0, 0, 0, 0, 0, 20480000000000000000000000000000000], [-6212900475268059809700959649994098, -1436328251284804922398983431122440, 956582201724169256068335213798612, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2558282930055320422299371741126052, 956582201724169256068335213798612, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [-3455504146357086380089174128705996, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [20480000000000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem VL3_12_nonneg (u v : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalMono2Z 12 VL12_3c u v := by
  have hsquare : Square 12 VL12_3c := by
    unfold Square; constructor
    · rfl
    · intro i hi; interval_cases i <;> rfl
  have hchk : check2Z 43 (bern2Z 12 VL12_3c) = true := by decide +kernel
  have h := check2Z_sound 43 (bern2Z 12 VL12_3c) 12 (square_bern2Z hsquare) hchk u v hu0 hu1 hv0 hv1
  rw [bernEval2_bern2Z 12 (by norm_num) (by norm_num) hsquare u v] at h
  have hfac : (0:ℝ) < (Lbin 12 : ℝ) * (Lbin 12 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac


end Sphere.Proofs.M412Cert
end
