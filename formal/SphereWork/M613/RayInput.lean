import SphereWork.M613.Equatorial

noncomputable section
namespace Sphere.Proofs.M613Work
open Sphere Sphere.Tasks Real
open scoped RealInnerProductSpace BigOperators Topology

def ray (p A : ℝ) (r : ℝ) : Points 7 :=
  pentChart (r,0) (quarticResponse p A r)

def rayEnergy (p A r : ℝ) : ℝ := Energy (dot invOne) (ray p A r)

theorem rayMode (r : ℝ) (i : Fin 7) : criticalMode (r,0) i =
    r • criticalMode (1,0) i := by
  by_cases h : i.val<2 <;> simp [criticalMode,h,xyz]
  all_goals apply PiLp.ext; intro j; fin_cases j <;> simp [xyz]

theorem rayResponse (p A r : ℝ) (i : Fin 7) :
    quarticResponse p A r i = r^2 • quarticResponse p A 1 i := by
  by_cases h : i.val<2
  all_goals
    apply PiLp.ext; intro j; fin_cases j <;> simp [quarticResponse,h,xyz,mul_smul] <;> ring

end Sphere.Proofs.M613Work
