/-
Adapted for M623 by @inertia42 from the author's M622 (PR #852).
Source at 7a5cc2d39c88a6b812c0f5310a567fbaccf1192c, formal/SphereWork/M622/Phase.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/852
CC BY-NC 4.0, see LICENSE and NOTICE.md. Only the definition of the normalized difference is needed here.
-/
import SphereWork.M623.Envelope

/-! # Normalized difference of the tenth jets -/

namespace Sphere.Proofs.M623
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

open Real

def phase (hm : M610) (p : Param) :=
  (rayJet hm (axis 0) p - rayJet hm (axis (π/2)) p) / (2 * (10:ℕ).factorial : ℝ)


end
end Sphere.Proofs.M623
