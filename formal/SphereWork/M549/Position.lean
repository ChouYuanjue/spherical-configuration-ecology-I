import SphereWork.M549.Parity
import SphereWork.M549.Bases
import SphereWork.M549.Chart

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

namespace Contact

lemma locked_ring {a b h e c s M : ℝ} (g : Good a b h e c s) (u : a*h = M) (v : b*e = M) :
    locked (ring8 a b h e c s) M := by
  intro i
  rw [g.ip]
  fin_cases i <;> first | exact u | exact v

lemma as_ring (δ : ℝ) (z : Coord) :
    shapeAt δ z = ring8 (hA (params δ z)) (hB (params δ z)) (hH (params δ z))
      (hE (params δ z)) (hC (params δ z)) (hS (params δ z)) := inHalf_hgt (params δ z)

lemma lock {δ : ℝ} {z : Coord} (g : nearBase (params δ z)) :
    locked (shapeAt δ z) (cap δ) := by
  rw [as_ring]
  exact locked_ring g (hAH _ g.p1_pos.le) (hBE _ g.p1_pos.le)

lemma lock_base : locked optEight codeQ := by
  have h : nearBase (params 0 0) := by rw [params_zero]; exact good_near.self_of_nhds
  simpa using lock h

lemma pair_shape (δ : ℝ) (z : Coord) : paired (shapeAt δ z) := by
  rw [as_ring]
  exact paired_ring _ _ _ _ _ _

end Contact

namespace Family.Chart
open Contact
variable {ℓ : ℝ} {P : Family ℓ} (C : P.Chart)

lemma view_cont : ContinuousAt (Function.uncurry C.view) (0,P.center) := by
  have c := shapeAt_smooth P.center
  rw [← C.init] at c
  exact c.continuousAt.comp (f := fun p : ℝ × Coord => (p.1,C.inv p.1 p.2))
    (x := (0,P.center)) (continuousAt_fst.prodMk C.smooth.continuousAt)

lemma view_tendsto : Tendsto (Function.uncurry C.view) (𝓝 (0,P.center)) (𝓝 optEight) := by
  simpa [Function.uncurry,view] using C.view_cont.tendsto

lemma view_good : ∀ᶠ p in 𝓝 ((0:ℝ),P.center), nearBase (params p.1 (C.inv p.1 p.2)) :=
  C.tendsto.eventually (params_good _)

lemma view_paired (δ y) : paired (C.view δ y) := pair_shape _ _

lemma view_regular : ∀ᶠ p in 𝓝 ((0:ℝ),P.center),
    Configuration (C.view p.1 p.2) ∧ FullRank (C.view p.1 p.2) ∧
    locked (C.view p.1 p.2) (cap p.1) := by
  filter_upwards [C.view_good] with p hp
  refine ⟨config_at hp,?_,lock hp⟩
  rw [view,as_ring]
  exact fullRank_ring8 hp

end Family.Chart

end Sphere.Proofs.M549Work
