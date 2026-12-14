import SphereWork.M604.Slab3_SG0_Data

namespace Sphere.Work.M604

private def S3_SG0_cqs7_0 : List Mon4 := [⟨6, 2, 0, 229364391058737888069116000⟩, ⟨6, 2, 1, -29095074651658712006310000⟩, ⟨6, 2, 2, 235723463882211307882880000⟩, ⟨6, 3, 0, 48506540509899922925475000⟩, ⟨6, 3, 1, 46226444890032516269160000⟩, ⟨6, 4, 0, 66460215130926937512192000⟩, ⟨7, 1, 0, 56623036703428639289445600⟩, ⟨7, 1, 1, -105425677672560168683760000⟩, ⟨7, 1, 2, 32461314648310240492800000⟩, ⟨7, 2, 0, 84105543160217926947600000⟩, ⟨7, 2, 1, 48455307720559624684800000⟩, ⟨7, 3, 0, 9205362937792683501840000⟩]
private def S3_SG0_cqs7_1 : List Mon4 := [⟨8, 0, 0, 51509153088394350732182800⟩, ⟨8, 0, 1, 5128329250549152648000000⟩, ⟨8, 0, 2, 64206542388304743947520000⟩, ⟨8, 1, 0, -12533465945307045088350000⟩, ⟨8, 1, 1, 0⟩, ⟨8, 2, 0, 0⟩, ⟨9, 0, 0, 79487679975842392494240000⟩, ⟨10, 0, 0, 51019433096923388277180000⟩]
def S3_SG0_cqs7_qs : List (List Mon4) := [S3_SG0_cqs7_0, S3_SG0_cqs7_1]

private theorem S3_SG0_R7_rb_ok :
    rowBatchOK S3_SG0_W S3_SG0_Bs S3_SG0_dk 49 ((S3_SG0_Ms.drop 49).take 7) ((S3_SG0_Bs.drop 49).take 7) = true := by decide +kernel

lemma S3_SG0_R7_rows :
    ∀ i, 49 ≤ i → i < 56 → rowOK S3_SG0_W (S3_SG0_Ms.getD i []) (S3_SG0_Bs.getD i []) S3_SG0_Bs S3_SG0_dk i = true :=
  rowBatchSlice_sound (by decide) (by decide) S3_SG0_R7_rb_ok

lemma S3_SG0_R7_poly :
    eqS (symUpperSlice 49 7 S3_SG0_Z S3_SG0_Ms) (toSTreeM S3_SG0_cqs7_qs) = true := by decide +kernel

end Sphere.Work.M604
