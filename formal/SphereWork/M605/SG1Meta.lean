import SphereWork.M605.SG1Data

namespace Sphere.Work.M605
open Sphere.Tasks
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem SG1_meta_ok :
    (decide (0 < SG1_den) && decide (0 < SG1_W) &&
      (SG1_dk.all fun x => decide (x ≥ 0)) &&
      decide (SG1_Rs.length = 50) && decide (SG1_Bs.length = 50) &&
      decide (SG1_cs.length = 50) &&
      sqMatOK 50 SG1_Rs && symMat 50 SG1_Rs &&
      (SG1_cs.all fun c => c.all fun m => decide (m.i < 7 && m.j < 7 && m.k < 7)) &&
      (SG1_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) &&
      decide (SG1_qs.length ≤ 1024)) = true := by decide +kernel


end Sphere.Work.M605
