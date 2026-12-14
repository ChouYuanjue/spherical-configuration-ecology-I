import SphereWork.M605.SG0Data

namespace Sphere.Work.M605
open Sphere.Tasks
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem SG0_meta_ok :
    (decide (0 < SG0_den) && decide (0 < SG0_W) &&
      (SG0_dk.all fun x => decide (x ≥ 0)) &&
      decide (SG0_Rs.length = 78) && decide (SG0_Bs.length = 78) &&
      decide (SG0_cs.length = 78) &&
      sqMatOK 78 SG0_Rs && symMat 78 SG0_Rs &&
      (SG0_cs.all fun c => c.all fun m => decide (m.i < 7 && m.j < 7 && m.k < 7)) &&
      (SG0_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) &&
      decide (SG0_qs.length ≤ 1024)) = true := by decide +kernel


end Sphere.Work.M605
