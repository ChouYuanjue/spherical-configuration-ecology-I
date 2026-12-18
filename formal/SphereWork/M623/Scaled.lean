/-
Adapted for M623 by @inertia42 from the author's M622 (PR #852).
Source at 7a5cc2d39c88a6b812c0f5310a567fbaccf1192c, formal/SphereWork/M622/Scaled.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/852
CC BY-NC 4.0, see LICENSE and NOTICE.md. The namespace and imports have been relocated.
-/
import SphereWork.M623.Peak
import SphereWork.M623.Balance

/-!
# The regular energy used in the implicit equation

The control parameters are h and λ. The original parameters are L = h⁻²
and c, so λ = c h⁶. The perturbation in the divided energy is exactly
linear in λ, with a coefficient smooth at h = 0.
-/

namespace Sphere.Proofs.M623
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

abbrev Param := ℝ × ℝ
abbrev Key := Param × Plane
abbrev Domain := Key × S

def param (h c : ℝ) : Param := (h,c*h^6)

def project (y : Domain) : Chart := ((y.1.1.1,y.1.2),y.2)

def extra (x : Chart) := peak x + weight x.1.1 * low x

def scaled (y : Domain) : ℝ := core (project y) + y.1.1.2 * extra (project y)

def bias (h c : ℝ) :=
  Energy (dot invOne) bipyramid +
    balancePent (h^2)⁻¹ c * Energy (dot (expPot 2)) bipyramid

private theorem tuned_energy (L c : ℝ) (Y : V) :
    Energy (dot (tunedPent L c 0)) Y =
      Energy (dot invOne) Y + balancePent L c * Energy (dot (expPot 2)) Y +
      c * Energy (dot (steepPent L)) Y := by
  simp only [Energy,dot,tunedPent,add_zero,expPot,Finset.mul_sum,Finset.sum_add_distrib]

theorem scaled_exact (hm : M610) :
    ∀ᶠ x in 𝓝 (0 : Chart), x.1.1 ≠ 0 → ∀ c,
      Energy (dot (tunedPent (x.1.1^2)⁻¹ c 0)) (point x) =
        bias x.1.1 c + x.1.1^4 * scaled ((param x.1.1 c,x.1.2),x.2) := by
  filter_upwards [peak_exact,core_exact hm] with x hp hc hh c
  rw [tuned_energy,hp hh,sub_eq_iff_eq_add.mp hc,sub_eq_iff_eq_add.mp (low_exact x),
    bias,balance_eq hh]
  change _ = _ + x.1.1^4 * (core x + (c*x.1.1^6)*(peak x + weight x.1.1 * low x))
  ring

theorem extra_smooth : ContDiffAt ℝ ∞ extra 0 := by
  have hh : ContDiff ℝ ∞ (fun x : Chart => x.1.1) := by fun_prop
  exact peak_smooth.add ((weight_smooth.comp hh).contDiffAt.mul low_smooth.contDiffAt)

theorem scaled_smooth : ContDiffAt ℝ ∞ scaled 0 := by
  have hp : ContDiffAt ℝ ∞ project 0 := by unfold project; fun_prop
  have ha : ContDiffAt ℝ ∞ (fun y : Domain => y.1.1.2) 0 := by fun_prop
  have hc : ContDiffAt ℝ ∞ core (project 0) := core_smooth
  have he : ContDiffAt ℝ ∞ extra (project 0) := extra_smooth
  exact (hc.comp 0 hp).add (ha.mul (he.comp 0 hp))

theorem scaled_vertical (v : S) :
    scaled (0,v) = secondVar invOne bipyramid ((2:ℝ) • (v : V)) / 2 := by
  change core (0,v) + 0 * _ = _
  rw [zero_mul,add_zero,core_vertical]

end
end Sphere.Proofs.M623
