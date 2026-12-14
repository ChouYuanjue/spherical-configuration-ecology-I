import SphereWork.M604.Slab4_SG2_Data

namespace Sphere.Work.M604

private def S4_SG2_cqs7_0 : List Mon4 := [⟨6, 2, 0, 3137501674956028416⟩, ⟨6, 2, 1, 3185848745986134528⟩, ⟨6, 2, 2, 2118811054943774976⟩, ⟨6, 3, 0, -120049108961528064⟩, ⟨6, 3, 1, 48146784331748712⟩, ⟨6, 4, 0, 578445291348160896⟩, ⟨7, 1, 0, -345497963806822784⟩, ⟨7, 1, 1, -2488542629330658688⟩, ⟨7, 1, 2, -254429780680364800⟩, ⟨7, 2, 0, 6616548192351021696⟩, ⟨7, 2, 1, 1972822338970788512⟩, ⟨7, 3, 0, 173565275077345312⟩]
private def S4_SG2_cqs7_1 : List Mon4 := [⟨8, 0, 0, 1119814969168895360⟩, ⟨8, 0, 1, -311990902772763136⟩, ⟨8, 0, 2, 468023437806372672⟩, ⟨8, 1, 0, 1118818365193091936⟩, ⟨8, 1, 1, -2157366081272523072⟩, ⟨8, 2, 0, 4093503720793588096⟩, ⟨9, 0, 0, 2257085882670653952⟩, ⟨9, 0, 1, -720145827077353600⟩, ⟨9, 1, 0, 1441431633670748416⟩, ⟨10, 0, 0, 1417342382481383168⟩]
def S4_SG2_cqs7_qs : List (List Mon4) := [S4_SG2_cqs7_0, S4_SG2_cqs7_1]

private theorem S4_SG2_R7_rb_ok :
    rowBatchOK S4_SG2_W S4_SG2_Bs S4_SG2_dk 49 ((S4_SG2_Ms.drop 49).take 7) ((S4_SG2_Bs.drop 49).take 7) = true := by decide +kernel

lemma S4_SG2_R7_rows :
    ∀ i, 49 ≤ i → i < 56 → rowOK S4_SG2_W (S4_SG2_Ms.getD i []) (S4_SG2_Bs.getD i []) S4_SG2_Bs S4_SG2_dk i = true :=
  rowBatchSlice_sound (by decide) (by decide) S4_SG2_R7_rb_ok

lemma S4_SG2_R7_poly :
    eqS (symUpperSlice 49 7 S4_SG2_Z S4_SG2_Ms) (toSTreeM S4_SG2_cqs7_qs) = true := by decide +kernel

end Sphere.Work.M604
