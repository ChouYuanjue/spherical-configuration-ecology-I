import SphereWork.M412.Mono
import SphereWork.M412.Mono2

set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
open scoped BigOperators
namespace Sphere.Proofs.M412Cert
open Sphere.Work.M412

def V8c : List (List Int) := [[131459905469317771112346, -1445107361800665117590397, 12885044499335619002526561, -18532465479140290452019926, 0, 0, 0, 0, 25600000000000000000000000], [-1445107361800665117590397, -7279541292242007168783030, 4871047940433744536059578, 0, 0, 0, 0, 0, 0], [12885044499335619002526561, 4871047940433744536059578, 0, 0, 0, 0, 0, 0, 0], [-18532465479140290452019926, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [25600000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem V_8_nonneg (u v : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalMono2Z 8 V8c u v := by
  have hsquare : Square 8 V8c := by
    unfold Square; constructor
    · rfl
    · intro i hi; interval_cases i <;> rfl
  have hchk : check2Z 43 (bern2Z 8 V8c) = true := by decide +kernel
  have h := check2Z_sound 43 (bern2Z 8 V8c) 8 (square_bern2Z hsquare) hchk u v hu0 hu1 hv0 hv1
  rw [bernEval2_bern2Z 8 (by norm_num) (by norm_num) hsquare u v] at h
  have hfac : (0:ℝ) < (Lbin 8 : ℝ) * (Lbin 8 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac


end Sphere.Proofs.M412Cert
end
