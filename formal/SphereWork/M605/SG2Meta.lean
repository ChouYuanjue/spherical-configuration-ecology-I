import SphereWork.M605.SG2Data

namespace Sphere.Work.M605
open Sphere.Tasks
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem SG2_meta_ok :
    (decide (0 < SG2_den) && decide (0 < SG2_W) &&
      (SG2_dk.all fun x => decide (x ≥ 0)) &&
      decide (SG2_Rs.length = 50) && decide (SG2_Bs.length = 50) &&
      decide (SG2_cs.length = 50) &&
      sqMatOK 50 SG2_Rs && symMat 50 SG2_Rs &&
      (SG2_cs.all fun c => c.all fun m => decide (m.i < 7 && m.j < 7 && m.k < 7)) &&
      (SG2_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) &&
      decide (SG2_qs.length ≤ 1024)) = true := by decide +kernel


end Sphere.Work.M605
