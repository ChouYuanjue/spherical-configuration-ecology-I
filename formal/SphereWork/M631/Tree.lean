import SphereWork.M631.G08
import SphereWork.M631.S000

namespace Sphere.Work.M631

open Sphere Sphere.Tasks

theorem m631_root0_sound {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hb : (bl_val : ℝ) ≤ (S_val : ℝ) * b0 ∧ b0 ≤ b1 ∧ (S_val : ℝ) * b1 ≤ (bh_val : ℝ))
    (hvc : ValidMirrorConfig 0 b0 b1 φ) :
    sevenBudget < orbitEnergy 0 b0 b1 φ := by
  have hin : InBox bl_val bh_val bl_val bh_val b0 b1 :=
    ⟨⟨hb.1, by have : (S_val : ℝ) * b0 ≤ (S_val : ℝ) * b1 := mul_le_mul_of_nonneg_left hb.2.1 S_posR.le; linarith [hb.2.2]⟩,
     ⟨by have : (S_val : ℝ) * b0 ≤ (S_val : ℝ) * b1 := mul_le_mul_of_nonneg_left hb.2.1 S_posR.le; linarith [hb.1], hb.2.2⟩,
     hb.2.1⟩
  exact sound_S000 hin hvc

theorem m631_root1_sound {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hb : (bl_val : ℝ) ≤ (S_val : ℝ) * b0 ∧ b0 ≤ b1 ∧ (S_val : ℝ) * b1 ≤ (bh_val : ℝ))
    (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hin : InBox bl_val bh_val bl_val bh_val b0 b1 :=
    ⟨⟨hb.1, by have : (S_val : ℝ) * b0 ≤ (S_val : ℝ) * b1 := mul_le_mul_of_nonneg_left hb.2.1 S_posR.le; linarith [hb.2.2]⟩,
     ⟨by have : (S_val : ℝ) * b0 ≤ (S_val : ℝ) * b1 := mul_le_mul_of_nonneg_left hb.2.1 S_posR.le; linarith [hb.1], hb.2.2⟩,
     hb.2.1⟩
  exact node_2253 hin hvc

end Sphere.Work.M631
