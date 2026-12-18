import SphereTasks.Part5C
import SphereWork.M594.Bridge
import ThomsonCompact.Main.Final

/-!
Binding template for the pinned upstream theorem
`ThomsonCompact.Statement.all_s_global_optimality`.

Place `M594Conditional.lean` at `SphereWork/M594/Bridge.lean`, build the pinned
upstream module `ThomsonCompact.Main.Final` with its own locked toolchain, and
compile this file in the integration branch.  It produces the exact requested
closed theorem `Sphere.Proofs.verifiedM594 : Sphere.Tasks.M594` using only the
real upstream theorem as input.
-/

noncomputable section
namespace Sphere.Proofs
open Sphere.Tasks

theorem verifiedM594 : M594 :=
  Sphere.External.M594.m594_of_exactUpstream
    ThomsonCompact.Statement.all_s_global_optimality

end Sphere.Proofs
