import SphereWork.M605.SB0Data

namespace Sphere.Work.M605
open Sphere.Tasks
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem SB0_meta_ok :
    (decide (0 < SB0_den) && decide (0 < SB0_W) &&
      (SB0_dk.all fun x => decide (x ≥ 0)) &&
      decide (SB0_Rs.length = 78) && decide (SB0_Bs.length = 78) &&
      decide (SB0_cs.length = 78) &&
      sqMatOK 78 SB0_Rs && symMat 78 SB0_Rs &&
      (SB0_cs.all fun c => c.all fun m => decide (m.i < 7 && m.j < 7 && m.k < 7)) &&
      (SB0_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) &&
      decide (SB0_qs.length ≤ 1024)) = true := by decide +kernel


end Sphere.Work.M605
