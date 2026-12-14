import SphereWork.M604.Slab4_SA2_Data

namespace Sphere.Work.M604

private def S4_SA2_cqs7_0 : List Mon4 := [⟨6, 2, 0, 2175227721409115648⟩, ⟨6, 2, 1, 144054774800918208⟩, ⟨6, 2, 2, 2645947922262242304⟩, ⟨6, 3, 0, -196625673080732192⟩, ⟨6, 3, 1, 105620597258112400⟩, ⟨6, 4, 0, 2180667441546138880⟩, ⟨7, 1, 0, -4041603239434180⟩, ⟨7, 1, 1, 326742203065221360⟩, ⟨7, 1, 2, -347758461911611840⟩, ⟨7, 2, 0, -289392271151542440⟩, ⟨7, 2, 1, 198816197624128⟩, ⟨7, 3, 0, 210919469092517536⟩]
private def S4_SA2_cqs7_1 : List Mon4 := [⟨8, 0, 0, 1767903151848209152⟩, ⟨8, 0, 1, 92630806463670640⟩, ⟨8, 0, 2, 2603673041612116992⟩, ⟨8, 1, 0, -213789214514520256⟩, ⟨8, 1, 1, 683057634241425440⟩, ⟨8, 2, 0, 2829554178903157312⟩, ⟨9, 0, 0, 1602047813129533184⟩, ⟨9, 0, 1, 608126691771679360⟩, ⟨9, 1, 0, 609082319712593792⟩, ⟨10, 0, 0, 1625543648280781312⟩]
def S4_SA2_cqs7_qs : List (List Mon4) := [S4_SA2_cqs7_0, S4_SA2_cqs7_1]

private theorem S4_SA2_R7_rb_ok :
    rowBatchOK S4_SA2_W S4_SA2_Bs S4_SA2_dk 49 ((S4_SA2_Ms.drop 49).take 7) ((S4_SA2_Bs.drop 49).take 7) = true := by decide +kernel

lemma S4_SA2_R7_rows :
    ∀ i, 49 ≤ i → i < 56 → rowOK S4_SA2_W (S4_SA2_Ms.getD i []) (S4_SA2_Bs.getD i []) S4_SA2_Bs S4_SA2_dk i = true :=
  rowBatchSlice_sound (by decide) (by decide) S4_SA2_R7_rb_ok

lemma S4_SA2_R7_poly :
    eqS (symUpperSlice 49 7 S4_SA2_Z S4_SA2_Ms) (toSTreeM S4_SA2_cqs7_qs) = true := by decide +kernel

end Sphere.Work.M604
