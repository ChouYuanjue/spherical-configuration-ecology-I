import SphereWork.M604.Slab3_SB0_Data

namespace Sphere.Work.M604

private def S3_SB0_cqs7_0 : List Mon4 := [⟨6, 2, 0, 429368859614028109039264000⟩, ⟨6, 2, 1, -372235227917868243408480000⟩, ⟨6, 2, 2, 459312061831931217029120000⟩, ⟨6, 3, 0, 344318915305183131401838750⟩, ⟨6, 3, 1, -295966297212123471013080000⟩, ⟨6, 4, 0, 206633206559637479381760000⟩, ⟨7, 1, 0, 153020948574251474588071200⟩, ⟨7, 1, 1, -132999111901358369441775000⟩, ⟨7, 1, 2, -45812818363253312411040000⟩, ⟨7, 2, 0, 170371824747576720217950000⟩, ⟨7, 2, 1, 237635189479850895532800000⟩, ⟨7, 3, 0, 52055781054464616549120000⟩]
private def S3_SB0_cqs7_1 : List Mon4 := [⟨8, 0, 0, 141900437327514247524242100⟩, ⟨8, 0, 1, 49300296426856653203025000⟩, ⟨8, 0, 2, 117769602004503747217920000⟩, ⟨8, 1, 0, -5414204038652509300200000⟩, ⟨8, 1, 1, 0⟩, ⟨8, 2, 0, 0⟩, ⟨9, 0, 0, 235005421143307854819780000⟩, ⟨10, 0, 0, 141835413012119268418226250⟩]
def S3_SB0_cqs7_qs : List (List Mon4) := [S3_SB0_cqs7_0, S3_SB0_cqs7_1]

private theorem S3_SB0_R7_rb_ok :
    rowBatchOK S3_SB0_W S3_SB0_Bs S3_SB0_dk 49 ((S3_SB0_Ms.drop 49).take 7) ((S3_SB0_Bs.drop 49).take 7) = true := by decide +kernel

lemma S3_SB0_R7_rows :
    ∀ i, 49 ≤ i → i < 56 → rowOK S3_SB0_W (S3_SB0_Ms.getD i []) (S3_SB0_Bs.getD i []) S3_SB0_Bs S3_SB0_dk i = true :=
  rowBatchSlice_sound (by decide) (by decide) S3_SB0_R7_rb_ok

lemma S3_SB0_R7_poly :
    eqS (symUpperSlice 49 7 S3_SB0_Z S3_SB0_Ms) (toSTreeM S3_SB0_cqs7_qs) = true := by decide +kernel

end Sphere.Work.M604
