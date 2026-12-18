import SphereWork.M595.Bridge
import ThomsonCompact.Main.Final

/-!
# Real upstream binding, for the reviewer Dot

Compile this module only after Dot installs and reviews the proof-bearing
`ThomsonCompact.Main.Final` at commit
`51c415bc78d4c3b164e4296d458a9d0e98c3f74d`, in the project's Lean 4.36.0
environment.  A successful compile is the actual full-signature match for
`all_s_global_optimality`; the local fixture uses only an explicit hypothesis.
-/
noncomputable section
namespace Sphere.Work.M595
open Sphere.Tasks

/-- M594 and M101 remain explicit arguments in exactly the original order. -/
theorem installedM595 (hM594 : M594) (hM101 : M101) : M595 :=
  Bridge.m595_of_upstream hM594 hM101 ThomsonCompact.Statement.all_s_global_optimality

end Sphere.Work.M595
