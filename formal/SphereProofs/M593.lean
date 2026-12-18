import SphereTasks.Part5C
import SphereWork.M593.SignatureCheck
import ThomsonCompact.Main.Final

namespace Sphere.Proofs
open Sphere.Tasks

/-- Real-upstream integration candidate. Dot must provide the approved compiled
`ThomsonCompact.Main.Final` dependency before running the task gate. -/
theorem verifiedM593 : M593 :=
  Sphere.Work.M593.M593_fromUpstreamExact
    ThomsonCompact.Statement.all_s_global_optimality

end Sphere.Proofs
