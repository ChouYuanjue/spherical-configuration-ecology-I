import SphereWork.M604.Slab4_SA8_Data

namespace Sphere.Work.M604

private def S4_SA8_cqs7_0 : List Mon4 := [⟨6, 2, 0, 2603301627155766784⟩, ⟨6, 2, 1, -89548364342360128⟩, ⟨6, 2, 2, 2020633673872788480⟩, ⟨6, 3, 0, 746784333968666880⟩, ⟨6, 3, 1, 61491605053140912⟩, ⟨6, 4, 0, 1805471029031428864⟩, ⟨7, 1, 0, 281299304583839616⟩, ⟨7, 1, 1, -1232556492217986206⟩, ⟨7, 1, 2, 254715429308852768⟩, ⟨7, 2, 0, -1096082957405563968⟩, ⟨7, 2, 1, -240534318927310944⟩, ⟨7, 3, 0, -557411295823493056⟩]
private def S4_SA8_cqs7_1 : List Mon4 := [⟨8, 0, 0, 1696711588979298304⟩, ⟨8, 0, 1, -107440826300258720⟩, ⟨8, 0, 2, 2333610346098081280⟩, ⟨8, 1, 0, -389270976247904224⟩, ⟨8, 1, 1, 1607721955214924096⟩, ⟨8, 2, 0, 1910527892185172672⟩, ⟨9, 0, 0, 825241750298531584⟩, ⟨9, 0, 1, 184659296745029184⟩, ⟨9, 1, 0, 185276536628781184⟩, ⟨10, 0, 0, 1583895087607888640⟩]
def S4_SA8_cqs7_qs : List (List Mon4) := [S4_SA8_cqs7_0, S4_SA8_cqs7_1]

private theorem S4_SA8_R7_rb_ok :
    rowBatchOK S4_SA8_W S4_SA8_Bs S4_SA8_dk 49 ((S4_SA8_Ms.drop 49).take 7) ((S4_SA8_Bs.drop 49).take 7) = true := by decide +kernel

lemma S4_SA8_R7_rows :
    ∀ i, 49 ≤ i → i < 56 → rowOK S4_SA8_W (S4_SA8_Ms.getD i []) (S4_SA8_Bs.getD i []) S4_SA8_Bs S4_SA8_dk i = true :=
  rowBatchSlice_sound (by decide) (by decide) S4_SA8_R7_rb_ok

lemma S4_SA8_R7_poly :
    eqS (symUpperSlice 49 7 S4_SA8_Z S4_SA8_Ms) (toSTreeM S4_SA8_cqs7_qs) = true := by decide +kernel

end Sphere.Work.M604
