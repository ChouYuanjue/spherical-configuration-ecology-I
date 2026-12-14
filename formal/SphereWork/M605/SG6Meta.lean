import SphereWork.M605.SG6Data

namespace Sphere.Work.M605
open Sphere.Tasks
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem SG6_meta_ok :
    (decide (0 < SG6_den) && decide (0 < SG6_W) &&
      (SG6_dk.all fun x => decide (x ≥ 0)) &&
      decide (SG6_Rs.length = 50) && decide (SG6_Bs.length = 50) &&
      decide (SG6_cs.length = 50) &&
      sqMatOK 50 SG6_Rs && symMat 50 SG6_Rs &&
      (SG6_cs.all fun c => c.all fun m => decide (m.i < 7 && m.j < 7 && m.k < 7)) &&
      (SG6_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) &&
      decide (SG6_qs.length ≤ 1024)) = true := by decide +kernel


end Sphere.Work.M605
