import SphereWork.M604.Slab4_SA0_Data

namespace Sphere.Work.M604

private def S4_SA0_cqs20_0 : List Mon4 := [⟨10, 0, 0, 1884087459101987431540433539200⟩, ⟨10, 0, 1, -120939305513832991228924742400⟩, ⟨10, 0, 2, 1846943255709073535608425600000⟩, ⟨10, 1, 0, -120670649538190384758544742400⟩, ⟨10, 1, 1, 209911403559095487518734080000⟩, ⟨10, 2, 0, 1847085588556517928190017600000⟩, ⟨11, 0, 0, 1749770864599716453997789056000⟩, ⟨11, 0, 1, 183522748319051008577149440000⟩, ⟨11, 1, 0, 184136189190076896417469440000⟩, ⟨12, 0, 0, 5066879495684468188849857504000⟩]
def S4_SA0_cqs20_qs : List (List Mon4) := [S4_SA0_cqs20_0]

private theorem S4_SA0_R20_rb_ok :
    rowBatchOK S4_SA0_W S4_SA0_Bs S4_SA0_dk 80 ((S4_SA0_Ms.drop 80).take 4) ((S4_SA0_Bs.drop 80).take 4) = true := by decide +kernel

lemma S4_SA0_R20_rows :
    ∀ i, 80 ≤ i → i < 84 → rowOK S4_SA0_W (S4_SA0_Ms.getD i []) (S4_SA0_Bs.getD i []) S4_SA0_Bs S4_SA0_dk i = true :=
  rowBatchSlice_sound (by decide) (by decide) S4_SA0_R20_rb_ok

lemma S4_SA0_R20_poly :
    eqS (symUpperSlice 80 4 S4_SA0_Z S4_SA0_Ms) (toSTreeM S4_SA0_cqs20_qs) = true := by decide +kernel

end Sphere.Work.M604
