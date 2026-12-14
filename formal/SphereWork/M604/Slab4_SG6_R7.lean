import SphereWork.M604.Slab4_SG6_Data

namespace Sphere.Work.M604

private def S4_SG6_cqs7_0 : List Mon4 := [⟨6, 2, 0, 89584206176594480⟩, ⟨6, 2, 1, 279285558420841536⟩, ⟨6, 2, 2, 263670203093038816⟩, ⟨6, 3, 0, 365661508252867200⟩, ⟨6, 3, 1, 571850706805279040⟩, ⟨6, 4, 0, 374923665748581568⟩, ⟨7, 1, 0, 57919044090588528⟩, ⟨7, 1, 1, 134576655612093168⟩, ⟨7, 1, 2, 108365421949924256⟩, ⟨7, 2, 0, 227799633618427312⟩, ⟨7, 2, 1, 307965720853434144⟩, ⟨7, 3, 0, 224792658523643584⟩]
private def S4_SG6_cqs7_1 : List Mon4 := [⟨8, 0, 0, 10579772193449250⟩, ⟨8, 0, 1, 16569865745847638⟩, ⟨8, 0, 2, 13620408181609402⟩, ⟨8, 1, 0, 191030204460237632⟩, ⟨8, 1, 1, 253419690903328440⟩, ⟨8, 2, 0, 361077345728671656⟩, ⟨9, 0, 0, 55870333970064432⟩, ⟨9, 0, 1, 37290272192112472⟩, ⟨9, 1, 0, 83266346432270336⟩, ⟨10, 0, 0, 80435264725467104⟩]
def S4_SG6_cqs7_qs : List (List Mon4) := [S4_SG6_cqs7_0, S4_SG6_cqs7_1]

private theorem S4_SG6_R7_rb_ok :
    rowBatchOK S4_SG6_W S4_SG6_Bs S4_SG6_dk 49 ((S4_SG6_Ms.drop 49).take 7) ((S4_SG6_Bs.drop 49).take 7) = true := by decide +kernel

lemma S4_SG6_R7_rows :
    ∀ i, 49 ≤ i → i < 56 → rowOK S4_SG6_W (S4_SG6_Ms.getD i []) (S4_SG6_Bs.getD i []) S4_SG6_Bs S4_SG6_dk i = true :=
  rowBatchSlice_sound (by decide) (by decide) S4_SG6_R7_rb_ok

lemma S4_SG6_R7_poly :
    eqS (symUpperSlice 49 7 S4_SG6_Z S4_SG6_Ms) (toSTreeM S4_SG6_cqs7_qs) = true := by decide +kernel

end Sphere.Work.M604
