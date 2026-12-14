import SphereWork.M604.Slab0_SG0_Data

namespace Sphere.Work.M604

private def S0_SG0_cqs7_0 : List Mon4 := [⟨6, 2, 0, 691352093856071314682215200⟩, ⟨6, 2, 1, 283106273036759937524760000⟩, ⟨6, 2, 2, 441051384196246034731520000⟩, ⟨6, 3, 0, 196923369644445777843510000⟩, ⟨6, 3, 1, 340359356244519018126720000⟩, ⟨6, 4, 0, 290636912187645854358528000⟩, ⟨7, 1, 0, -1215819667220828607537600⟩, ⟨7, 1, 1, -132710309301889679560200000⟩, ⟨7, 1, 2, 91546359263078978818560000⟩, ⟨7, 2, 0, 244598231907217974065280000⟩, ⟨7, 2, 1, 79301812805872543286400000⟩, ⟨7, 3, 0, -9261950305974863777280000⟩]
private def S0_SG0_cqs7_1 : List Mon4 := [⟨8, 0, 0, 294857734403361234917011200⟩, ⟨8, 0, 1, 56481758108222145458760000⟩, ⟨8, 0, 2, 169673192330910927859200000⟩, ⟨8, 1, 0, -57698491935103681662000000⟩, ⟨8, 1, 1, 0⟩, ⟨8, 2, 0, 0⟩, ⟨9, 0, 0, 359341287320824468820160000⟩, ⟨10, 0, 0, 130324094906731169163720000⟩]
def S0_SG0_cqs7_qs : List (List Mon4) := [S0_SG0_cqs7_0, S0_SG0_cqs7_1]

private theorem S0_SG0_R7_rb_ok :
    rowBatchOK S0_SG0_W S0_SG0_Bs S0_SG0_dk 49 ((S0_SG0_Ms.drop 49).take 7) ((S0_SG0_Bs.drop 49).take 7) = true := by decide +kernel

lemma S0_SG0_R7_rows :
    ∀ i, 49 ≤ i → i < 56 → rowOK S0_SG0_W (S0_SG0_Ms.getD i []) (S0_SG0_Bs.getD i []) S0_SG0_Bs S0_SG0_dk i = true :=
  rowBatchSlice_sound (by decide) (by decide) S0_SG0_R7_rb_ok

lemma S0_SG0_R7_poly :
    eqS (symUpperSlice 49 7 S0_SG0_Z S0_SG0_Ms) (toSTreeM S0_SG0_cqs7_qs) = true := by decide +kernel

end Sphere.Work.M604
