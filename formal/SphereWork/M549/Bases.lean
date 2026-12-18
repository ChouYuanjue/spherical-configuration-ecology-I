/- Adapted from SphereWork/M543/Bases.lean by @Fenyutanchan,
   Phat-137/spherical-configuration-ecology-I #831, CC BY-NC 4.0.
   Source tree 49a0b18657115d659975d253bac5a0cf8c05683c.
   M549 uses local names and imports. Only the proof of full rank and its coordinate lemma are needed. -/
import SphereWork.M549.Feasible

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere Sphere.Tasks Filter Topology
open scoped RealInnerProductSpace

theorem xyz_eq_sum (x y z : ℝ) :
    xyz x y z = x • xyz 1 0 0 + y • xyz 0 1 0 + z • xyz 0 0 1 := by
  apply PiLp.ext; intro k
  fin_cases k <;> simp [xyz_apply0, xyz_apply1, xyz_apply2]

theorem fullRank_ring8 {a b h e c s : ℝ} (hG : Good a b h e c s) :
    FullRank (ring8 a b h e c s) := by
  unfold FullRank
  set X := ring8 a b h e c s with hX
  have hmem (k : Fin 8) : X k ∈ Submodule.span ℝ (Set.range X) :=
    Submodule.subset_span ⟨k, rfl⟩
  have hRa := hG.Ra; have hRh := hG.Rh; have ha := hG.pa
  have ex : xyz 1 0 0 ∈ Submodule.span ℝ (Set.range X) := by
    have e : xyz 1 0 0 = (1 / (2 * R a)) • (X 0 - X 4) := by
      rw [hX, ring8_0, ring8_4]
      apply PiLp.ext; intro k
      fin_cases k <;> simp [xyz_apply0, xyz_apply1, xyz_apply2]
      field_simp
      ring
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hmem 0) (hmem 4))
  have ez : xyz 0 0 1 ∈ Submodule.span ℝ (Set.range X) := by
    have e : xyz 0 0 1 = (1 / (2 * a)) • (X 0 + X 4) := by
      rw [hX, ring8_0, ring8_4]
      apply PiLp.ext; intro k
      fin_cases k <;> simp [xyz_apply0, xyz_apply1, xyz_apply2]
      field_simp
      ring
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (hmem 0) (hmem 4))
  have ey : xyz 0 1 0 ∈ Submodule.span ℝ (Set.range X) := by
    have e : xyz 0 1 0 = (1 / R h) • (X 2 - h • xyz 0 0 1) := by
      rw [hX, ring8_2]
      apply PiLp.ext; intro k
      fin_cases k <;> simp [xyz_apply0, xyz_apply1, xyz_apply2]
      field_simp
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hmem 2) (Submodule.smul_mem _ _ ez))
  rw [Submodule.eq_top_iff']
  intro v
  rw [xyz_eta v, xyz_eq_sum]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ex)
    (Submodule.smul_mem _ _ ey)) (Submodule.smul_mem _ _ ez)


end Sphere.Proofs.M549Work
