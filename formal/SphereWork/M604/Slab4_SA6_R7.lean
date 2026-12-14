import SphereWork.M604.Slab4_SA6_Data

namespace Sphere.Work.M604

private def S4_SA6_cqs7_0 : List Mon4 := [⟨6, 2, 0, 1504571746929490688⟩, ⟨6, 2, 1, -561154234807305408⟩, ⟨6, 2, 2, 2531799907915640320⟩, ⟨6, 3, 0, -132194926869150512⟩, ⟨6, 3, 1, 179670222051327968⟩, ⟨6, 4, 0, 855340041842183552⟩, ⟨7, 1, 0, 70452316006727328⟩, ⟨7, 1, 1, -279630236257966048⟩, ⟨7, 1, 2, 889196866757542656⟩, ⟨7, 2, 0, 1554459106045967416⟩, ⟨7, 2, 1, 674116048764885888⟩, ⟨7, 3, 0, -120434766473042464⟩]
private def S4_SA6_cqs7_1 : List Mon4 := [⟨8, 0, 0, 1482138235374703872⟩, ⟨8, 0, 1, -7361696654615936⟩, ⟨8, 0, 2, 1121618124427307520⟩, ⟨8, 1, 0, 11646652544505352⟩, ⟨8, 1, 1, 976069683728463360⟩, ⟨8, 2, 0, 952302999878310272⟩, ⟨9, 0, 0, 1534827728778883584⟩, ⟨9, 0, 1, 250518435858391584⟩, ⟨9, 1, 0, 303809498477615808⟩, ⟨10, 0, 0, 1924251623579479296⟩]
def S4_SA6_cqs7_qs : List (List Mon4) := [S4_SA6_cqs7_0, S4_SA6_cqs7_1]

private theorem S4_SA6_R7_rb_ok :
    rowBatchOK S4_SA6_W S4_SA6_Bs S4_SA6_dk 49 ((S4_SA6_Ms.drop 49).take 7) ((S4_SA6_Bs.drop 49).take 7) = true := by decide +kernel

lemma S4_SA6_R7_rows :
    ∀ i, 49 ≤ i → i < 56 → rowOK S4_SA6_W (S4_SA6_Ms.getD i []) (S4_SA6_Bs.getD i []) S4_SA6_Bs S4_SA6_dk i = true :=
  rowBatchSlice_sound (by decide) (by decide) S4_SA6_R7_rb_ok

lemma S4_SA6_R7_poly :
    eqS (symUpperSlice 49 7 S4_SA6_Z S4_SA6_Ms) (toSTreeM S4_SA6_cqs7_qs) = true := by decide +kernel

end Sphere.Work.M604
