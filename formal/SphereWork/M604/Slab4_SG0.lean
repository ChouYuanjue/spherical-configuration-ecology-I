import SphereWork.M604.Slab4_SG0_Data
import SphereWork.M604.Slab4_SG0_R0
import SphereWork.M604.Slab4_SG0_R1
import SphereWork.M604.Slab4_SG0_R2
import SphereWork.M604.Slab4_SG0_R3
import SphereWork.M604.Slab4_SG0_R4
import SphereWork.M604.Slab4_SG0_R5
import SphereWork.M604.Slab4_SG0_R6
import SphereWork.M604.Slab4_SG0_R7
import SphereWork.M604.Slab4_SG0_R8
import SphereWork.M604.Slab4_SG0_R9
import SphereWork.M604.Slab4_SG0_R10
import SphereWork.M604.Slab4_SG0_R11
import SphereWork.M604.Slab4_SG0_R12
import SphereWork.M604.Slab4_SG0_R13
import SphereWork.M604.Slab4_SG0_R14
import SphereWork.M604.Slab4_SG0_R15
import SphereWork.M604.Slab4_SG0_R16
import SphereWork.M604.Slab4_SG0_R17
import SphereWork.M604.Slab4_SG0_R18
import SphereWork.M604.Slab4_SG0_R19
import SphereWork.M604.Slab4_SG0_R20

namespace Sphere.Work.M604

private def S4_SG0_slices : List RowSlice := [⟨0, 4, S4_SG0_cqs0_qs⟩, ⟨4, 4, S4_SG0_cqs1_qs⟩, ⟨8, 4, S4_SG0_cqs2_qs⟩, ⟨12, 4, S4_SG0_cqs3_qs⟩, ⟨16, 4, S4_SG0_cqs4_qs⟩, ⟨20, 4, S4_SG0_cqs5_qs⟩, ⟨24, 4, S4_SG0_cqs6_qs⟩, ⟨28, 4, S4_SG0_cqs7_qs⟩, ⟨32, 4, S4_SG0_cqs8_qs⟩, ⟨36, 4, S4_SG0_cqs9_qs⟩, ⟨40, 4, S4_SG0_cqs10_qs⟩, ⟨44, 4, S4_SG0_cqs11_qs⟩, ⟨48, 4, S4_SG0_cqs12_qs⟩, ⟨52, 4, S4_SG0_cqs13_qs⟩, ⟨56, 4, S4_SG0_cqs14_qs⟩, ⟨60, 4, S4_SG0_cqs15_qs⟩, ⟨64, 4, S4_SG0_cqs16_qs⟩, ⟨68, 4, S4_SG0_cqs17_qs⟩, ⟨72, 4, S4_SG0_cqs18_qs⟩, ⟨76, 4, S4_SG0_cqs19_qs⟩, ⟨80, 4, S4_SG0_cqs20_qs⟩]

private theorem S4_SG0_cov_ok : slicesCover 84 0 S4_SG0_slices = true := by decide +kernel

private theorem S4_SG0_comb_ok :
    eqS (sumTreesS 5 (S4_SG0_slices.map fun s => toSTreeM s.qs)) (toSTreeM S4_SG0_qs) = true := by decide +kernel

lemma S4_SG0_nonneg (u v t : ℝ) : 0 ≤ evalMM u v t S4_SG0_qs := by
  refine slices_sosBlock_nonneg (by decide) S4_SG0_meta_ok S4_SG0_cov_ok (by decide) ?_ ?_ S4_SG0_comb_ok u v t
  · rintro s hs i hi0 hi1
    simp only [S4_SG0_slices, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact S4_SG0_R0_rows i hi0 hi1
    · exact S4_SG0_R1_rows i hi0 hi1
    · exact S4_SG0_R2_rows i hi0 hi1
    · exact S4_SG0_R3_rows i hi0 hi1
    · exact S4_SG0_R4_rows i hi0 hi1
    · exact S4_SG0_R5_rows i hi0 hi1
    · exact S4_SG0_R6_rows i hi0 hi1
    · exact S4_SG0_R7_rows i hi0 hi1
    · exact S4_SG0_R8_rows i hi0 hi1
    · exact S4_SG0_R9_rows i hi0 hi1
    · exact S4_SG0_R10_rows i hi0 hi1
    · exact S4_SG0_R11_rows i hi0 hi1
    · exact S4_SG0_R12_rows i hi0 hi1
    · exact S4_SG0_R13_rows i hi0 hi1
    · exact S4_SG0_R14_rows i hi0 hi1
    · exact S4_SG0_R15_rows i hi0 hi1
    · exact S4_SG0_R16_rows i hi0 hi1
    · exact S4_SG0_R17_rows i hi0 hi1
    · exact S4_SG0_R18_rows i hi0 hi1
    · exact S4_SG0_R19_rows i hi0 hi1
    · exact S4_SG0_R20_rows i hi0 hi1
  · rintro s hs
    simp only [S4_SG0_slices, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact S4_SG0_R0_poly
    · exact S4_SG0_R1_poly
    · exact S4_SG0_R2_poly
    · exact S4_SG0_R3_poly
    · exact S4_SG0_R4_poly
    · exact S4_SG0_R5_poly
    · exact S4_SG0_R6_poly
    · exact S4_SG0_R7_poly
    · exact S4_SG0_R8_poly
    · exact S4_SG0_R9_poly
    · exact S4_SG0_R10_poly
    · exact S4_SG0_R11_poly
    · exact S4_SG0_R12_poly
    · exact S4_SG0_R13_poly
    · exact S4_SG0_R14_poly
    · exact S4_SG0_R15_poly
    · exact S4_SG0_R16_poly
    · exact S4_SG0_R17_poly
    · exact S4_SG0_R18_poly
    · exact S4_SG0_R19_poly
    · exact S4_SG0_R20_poly

end Sphere.Work.M604
