import SphereTasks.Part6
import SphereWork.M604.Slab0_Main
import SphereWork.M604.Slab1_Main
import SphereWork.M604.Slab2_Main
import SphereWork.M604.Slab3_Main
import SphereWork.M604.Slab4_Main

namespace Sphere.Proofs

open scoped RealInnerProductSpace
open Sphere.Tasks Sphere.Work.M604

theorem verifiedM604 (hM601 : M601) : M604 := by
  intro X hcfg hleast
  rcases hleast with ⟨_t, ⟨p, q, hpq, rfl⟩, hlo, hhi, hmin_raw⟩
  have hmin : ∀ i j : Fin 7, i < j → ⟪X p, X q⟫ ≤ ⟪X i, X j⟫ := fun i j hij =>
    hmin_raw ⟪X i, X j⟫ ⟨i, j, hij, rfl⟩
  by_cases h0 : ⟪X p, X q⟫ ≤ (-98 : ℝ) / 100
  · exact S0_slab_holds X hcfg hM601 p q hpq hlo h0 hmin
  · have h0' : (-98 : ℝ) / 100 ≤ ⟪X p, X q⟫ := le_of_not_ge h0
    by_cases h1 : ⟪X p, X q⟫ ≤ (-96 : ℝ) / 100
    · exact S1_slab_holds X hcfg hM601 p q hpq h0' h1 hmin
    · have h1' : (-96 : ℝ) / 100 ≤ ⟪X p, X q⟫ := le_of_not_ge h1
      by_cases h2 : ⟪X p, X q⟫ ≤ (-94 : ℝ) / 100
      · exact S2_slab_holds X hcfg hM601 p q hpq h1' h2 hmin
      · have h2' : (-94 : ℝ) / 100 ≤ ⟪X p, X q⟫ := le_of_not_ge h2
        by_cases h3 : ⟪X p, X q⟫ ≤ (-93 : ℝ) / 100
        · exact S3_slab_holds X hcfg hM601 p q hpq h2' h3 hmin
        · have h3' : (-93 : ℝ) / 100 ≤ ⟪X p, X q⟫ := le_of_not_ge h3
          exact S4_slab_holds X hcfg hM601 p q hpq h3' (by linarith only [hhi]) hmin

end Sphere.Proofs
