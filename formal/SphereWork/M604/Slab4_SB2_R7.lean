import SphereWork.M604.Slab4_SB2_Data

namespace Sphere.Work.M604

private def S4_SB2_cqs7_0 : List Mon4 := [⟨6, 2, 0, 1468956003606356736⟩, ⟨6, 2, 1, -3624950076174638592⟩, ⟨6, 2, 2, 2894469740406089728⟩, ⟨6, 3, 0, 439448020816822144⟩, ⟨6, 3, 1, 349567910303564288⟩, ⟨6, 4, 0, 2527096644281681920⟩, ⟨7, 1, 0, -127024060091590336⟩, ⟨7, 1, 1, 737945006877882848⟩, ⟨7, 1, 2, -731013549648063232⟩, ⟨7, 2, 0, 1649113019954679816⟩, ⟨7, 2, 1, -2738349835697429760⟩, ⟨7, 3, 0, 1754699332361958400⟩]
private def S4_SB2_cqs7_1 : List Mon4 := [⟨8, 0, 0, 71433837103652528⟩, ⟨8, 0, 1, -191630263911390592⟩, ⟨8, 0, 2, 266352995735210784⟩, ⟨8, 1, 0, -355242892759187456⟩, ⟨8, 1, 1, 223948392667189632⟩, ⟨8, 2, 0, 1991993769578598848⟩, ⟨9, 0, 0, 169496119925261056⟩, ⟨9, 0, 1, -387357654664996416⟩, ⟨9, 1, 0, 320277642464293760⟩, ⟨10, 0, 0, 190289431322712672⟩]
def S4_SB2_cqs7_qs : List (List Mon4) := [S4_SB2_cqs7_0, S4_SB2_cqs7_1]

private theorem S4_SB2_R7_rb_ok :
    rowBatchOK S4_SB2_W S4_SB2_Bs S4_SB2_dk 49 ((S4_SB2_Ms.drop 49).take 7) ((S4_SB2_Bs.drop 49).take 7) = true := by decide +kernel

lemma S4_SB2_R7_rows :
    ∀ i, 49 ≤ i → i < 56 → rowOK S4_SB2_W (S4_SB2_Ms.getD i []) (S4_SB2_Bs.getD i []) S4_SB2_Bs S4_SB2_dk i = true :=
  rowBatchSlice_sound (by decide) (by decide) S4_SB2_R7_rb_ok

lemma S4_SB2_R7_poly :
    eqS (symUpperSlice 49 7 S4_SB2_Z S4_SB2_Ms) (toSTreeM S4_SB2_cqs7_qs) = true := by decide +kernel

end Sphere.Work.M604
