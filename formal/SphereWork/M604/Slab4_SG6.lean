import SphereWork.M604.Slab4_SG6_Data
import SphereWork.M604.Slab4_SG6_R0
import SphereWork.M604.Slab4_SG6_R1
import SphereWork.M604.Slab4_SG6_R2
import SphereWork.M604.Slab4_SG6_R3
import SphereWork.M604.Slab4_SG6_R4
import SphereWork.M604.Slab4_SG6_R5
import SphereWork.M604.Slab4_SG6_R6
import SphereWork.M604.Slab4_SG6_R7

namespace Sphere.Work.M604

private def S4_SG6_slices : List RowSlice := [⟨0, 7, S4_SG6_cqs0_qs⟩, ⟨7, 7, S4_SG6_cqs1_qs⟩, ⟨14, 7, S4_SG6_cqs2_qs⟩, ⟨21, 7, S4_SG6_cqs3_qs⟩, ⟨28, 7, S4_SG6_cqs4_qs⟩, ⟨35, 7, S4_SG6_cqs5_qs⟩, ⟨42, 7, S4_SG6_cqs6_qs⟩, ⟨49, 7, S4_SG6_cqs7_qs⟩]

private theorem S4_SG6_cov_ok : slicesCover 56 0 S4_SG6_slices = true := by decide +kernel

private theorem S4_SG6_comb_ok :
    eqS (sumTreesS 5 (S4_SG6_slices.map fun s => toSTreeM s.qs)) (toSTreeM S4_SG6_qs) = true := by decide +kernel

lemma S4_SG6_nonneg (u v t : ℝ) : 0 ≤ evalMM u v t S4_SG6_qs := by
  refine slices_sosBlock_nonneg (by decide) S4_SG6_meta_ok S4_SG6_cov_ok (by decide) ?_ ?_ S4_SG6_comb_ok u v t
  · rintro s hs i hi0 hi1
    simp only [S4_SG6_slices, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact S4_SG6_R0_rows i hi0 hi1
    · exact S4_SG6_R1_rows i hi0 hi1
    · exact S4_SG6_R2_rows i hi0 hi1
    · exact S4_SG6_R3_rows i hi0 hi1
    · exact S4_SG6_R4_rows i hi0 hi1
    · exact S4_SG6_R5_rows i hi0 hi1
    · exact S4_SG6_R6_rows i hi0 hi1
    · exact S4_SG6_R7_rows i hi0 hi1
  · rintro s hs
    simp only [S4_SG6_slices, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact S4_SG6_R0_poly
    · exact S4_SG6_R1_poly
    · exact S4_SG6_R2_poly
    · exact S4_SG6_R3_poly
    · exact S4_SG6_R4_poly
    · exact S4_SG6_R5_poly
    · exact S4_SG6_R6_poly
    · exact S4_SG6_R7_poly

end Sphere.Work.M604
