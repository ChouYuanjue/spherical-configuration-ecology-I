import SphereWork.M605.SG3Data

namespace Sphere.Work.M605
open Sphere.Tasks
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem SG3_meta_ok :
    (decide (0 < SG3_den) && decide (0 < SG3_W) &&
      (SG3_dk.all fun x => decide (x ≥ 0)) &&
      decide (SG3_Rs.length = 50) && decide (SG3_Bs.length = 50) &&
      decide (SG3_cs.length = 50) &&
      sqMatOK 50 SG3_Rs && symMat 50 SG3_Rs &&
      (SG3_cs.all fun c => c.all fun m => decide (m.i < 7 && m.j < 7 && m.k < 7)) &&
      (SG3_qs.all fun ch => ch.all fun m => decide (m.i < 13 && m.j < 13 && m.k < 13)) &&
      decide (SG3_qs.length ≤ 1024)) = true := by decide +kernel


end Sphere.Work.M605
