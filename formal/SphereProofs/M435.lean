import SphereTasks.Part4
import SphereWork.M435.K04
import SphereWork.M435.K05
import SphereWork.M435.K06
import SphereWork.M435.K07
import SphereWork.M435.K08
import SphereWork.M435.K09
import SphereWork.M435.K10
import SphereWork.M435.K11
import SphereWork.M435.K12
import SphereWork.M435.K13
import SphereWork.M435.K14
import SphereWork.M435.K15
import SphereWork.M435.K16
import SphereWork.M435.K17
import SphereWork.M435.K18
import SphereWork.M435.K19

namespace Sphere.Proofs

open Sphere Sphere.Tasks Sphere.Work.M435

theorem verifiedM435 (hM407 : M407) : M435 := by
  have hR_nn : ∀ k : ℕ, 4 ≤ k → ∀ t : ℝ, -1 ≤ t → 0 ≤ remPower k (3 / 4) (-39 / 50) (13 / 50) t :=
    fun k hk => (hM407 k (3 / 4) (-39 / 50) (13 / 50) hk (by norm_num) (by norm_num) (by norm_num)).1
  intro j q r x hq hr hx
  fin_cases j
  · exact K04.prove (hR_nn 4 (by omega)) hq.1 hq.2 hr.1 hr.2 hx
  · exact K05.prove (hR_nn 5 (by omega)) hq.1 hq.2 hr.1 hr.2 hx
  · exact K06.prove (hR_nn 6 (by omega)) hq.1 hq.2 hr.1 hr.2 hx
  · exact K07.prove (hR_nn 7 (by omega)) hq.1 hq.2 hr.1 hr.2 hx
  · exact K08.prove (hR_nn 8 (by omega)) hq.1 hq.2 hr.1 hr.2 hx
  · exact K09.prove (hR_nn 9 (by omega)) hq.1 hq.2 hr.1 hr.2 hx
  · exact K10.prove (hR_nn 10 (by omega)) hq.1 hq.2 hr.1 hr.2 hx
  · exact K11.prove (hR_nn 11 (by omega)) hq.1 hq.2 hr.1 hr.2 hx
  · exact K12.prove (hR_nn 12 (by omega)) hq.1 hq.2 hr.1 hr.2 hx
  · exact K13.prove (hR_nn 13 (by omega)) hq.1 hq.2 hr.1 hr.2 hx
  · exact K14.prove (hR_nn 14 (by omega)) hq.1 hq.2 hr.1 hr.2 hx
  · exact K15.prove (hR_nn 15 (by omega)) hq.1 hq.2 hr.1 hr.2 hx
  · exact K16.prove (hR_nn 16 (by omega)) hq.1 hq.2 hr.1 hr.2 hx
  · exact K17.prove (hR_nn 17 (by omega)) hq.1 hq.2 hr.1 hr.2 hx
  · exact K18.prove (hR_nn 18 (by omega)) hq.1 hq.2 hr.1 hr.2 hx
  · exact K19.prove (hR_nn 19 (by omega)) hq.1 hq.2 hr.1 hr.2 hx

end Sphere.Proofs
