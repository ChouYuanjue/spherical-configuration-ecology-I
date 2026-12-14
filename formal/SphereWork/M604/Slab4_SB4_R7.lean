import SphereWork.M604.Slab4_SB4_Data

namespace Sphere.Work.M604

private def S4_SB4_cqs7_0 : List Mon4 := [⟨6, 2, 0, 880543903823016192⟩, ⟨6, 2, 1, -1509863564006484736⟩, ⟨6, 2, 2, 1452944042905595904⟩, ⟨6, 3, 0, 766463833704908288⟩, ⟨6, 3, 1, -212835768074000352⟩, ⟨6, 4, 0, 455942522711627072⟩, ⟨7, 1, 0, 576498634025857792⟩, ⟨7, 1, 1, 654712734641818384⟩, ⟨7, 1, 2, -393105614585320512⟩, ⟨7, 2, 0, 1195970847079670944⟩, ⟨7, 2, 1, 57034637741524480⟩, ⟨7, 3, 0, 317140736327957376⟩]
private def S4_SB4_cqs7_1 : List Mon4 := [⟨8, 0, 0, 201344244378204608⟩, ⟨8, 0, 1, 289605892236103424⟩, ⟨8, 0, 2, 278831153880764192⟩, ⟨8, 1, 0, 734778718050220032⟩, ⟨8, 1, 1, 269355376629546952⟩, ⟨8, 2, 0, 582348291788281664⟩, ⟨9, 0, 0, 267539458045929664⟩, ⟨9, 0, 1, 214359302688028928⟩, ⟨9, 1, 0, 213123689347847872⟩, ⟨10, 0, 0, 91464722669282752⟩]
def S4_SB4_cqs7_qs : List (List Mon4) := [S4_SB4_cqs7_0, S4_SB4_cqs7_1]

private theorem S4_SB4_R7_rb_ok :
    rowBatchOK S4_SB4_W S4_SB4_Bs S4_SB4_dk 49 ((S4_SB4_Ms.drop 49).take 7) ((S4_SB4_Bs.drop 49).take 7) = true := by decide +kernel

lemma S4_SB4_R7_rows :
    ∀ i, 49 ≤ i → i < 56 → rowOK S4_SB4_W (S4_SB4_Ms.getD i []) (S4_SB4_Bs.getD i []) S4_SB4_Bs S4_SB4_dk i = true :=
  rowBatchSlice_sound (by decide) (by decide) S4_SB4_R7_rb_ok

lemma S4_SB4_R7_poly :
    eqS (symUpperSlice 49 7 S4_SB4_Z S4_SB4_Ms) (toSTreeM S4_SB4_cqs7_qs) = true := by decide +kernel

end Sphere.Work.M604
