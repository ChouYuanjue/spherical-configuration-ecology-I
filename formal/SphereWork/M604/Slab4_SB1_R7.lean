import SphereWork.M604.Slab4_SB1_Data

namespace Sphere.Work.M604

private def S4_SB1_cqs7_0 : List Mon4 := [⟨6, 2, 0, 503701165482361408⟩, ⟨6, 2, 1, -1328826076838136832⟩, ⟨6, 2, 2, 1637887225073910784⟩, ⟨6, 3, 0, 704157746742848128⟩, ⟨6, 3, 1, -886624679245687296⟩, ⟨6, 4, 0, 1807638423690439936⟩, ⟨7, 1, 0, 276150597806429056⟩, ⟨7, 1, 1, 378920432493145904⟩, ⟨7, 1, 2, 442904912039008384⟩, ⟨7, 2, 0, 198690800511972672⟩, ⟨7, 2, 1, -150560446374848896⟩, ⟨7, 3, 0, 1126694958831656960⟩]
private def S4_SB1_cqs7_1 : List Mon4 := [⟨8, 0, 0, 252631551249337408⟩, ⟨8, 0, 1, 303007630972307008⟩, ⟨8, 0, 2, 656531790174792064⟩, ⟨8, 1, 0, 398541036120603792⟩, ⟨8, 1, 1, -638839869247143424⟩, ⟨8, 2, 0, 3530493168406908416⟩, ⟨9, 0, 0, 892307172098513024⟩, ⟨9, 0, 1, 482387911849460544⟩, ⟨9, 1, 0, 1444795493479299840⟩, ⟨10, 0, 0, 1144854408791443968⟩]
def S4_SB1_cqs7_qs : List (List Mon4) := [S4_SB1_cqs7_0, S4_SB1_cqs7_1]

private theorem S4_SB1_R7_rb_ok :
    rowBatchOK S4_SB1_W S4_SB1_Bs S4_SB1_dk 49 ((S4_SB1_Ms.drop 49).take 7) ((S4_SB1_Bs.drop 49).take 7) = true := by decide +kernel

lemma S4_SB1_R7_rows :
    ∀ i, 49 ≤ i → i < 56 → rowOK S4_SB1_W (S4_SB1_Ms.getD i []) (S4_SB1_Bs.getD i []) S4_SB1_Bs S4_SB1_dk i = true :=
  rowBatchSlice_sound (by decide) (by decide) S4_SB1_R7_rb_ok

lemma S4_SB1_R7_poly :
    eqS (symUpperSlice 49 7 S4_SB1_Z S4_SB1_Ms) (toSTreeM S4_SB1_cqs7_qs) = true := by decide +kernel

end Sphere.Work.M604
