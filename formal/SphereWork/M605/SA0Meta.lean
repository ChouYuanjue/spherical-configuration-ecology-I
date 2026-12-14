import SphereWork.M605.SA0Data

namespace Sphere.Work.M605
open Sphere.Tasks
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem SA0_meta_ok :
    (decide (0 < SA0_den) && decide (0 < SA0_W) &&
      (SA0_dk.all fun x => decide (x ≥ 0)) &&
      decide (SA0_Rs.length = 82) && decide (SA0_Bs.length = 82) &&
      decide (SA0_cs.length = 82) &&
      sqMatOK 82 SA0_Rs && symMat 82 SA0_Rs &&
      (SA0_cs.all fun c => c.all fun m => decide (m.i < 7 && m.j < 7 && m.k < 7)) &&
      (SA0_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) &&
      decide (SA0_qs.length ≤ 1024)) = true := by decide +kernel


end Sphere.Work.M605
