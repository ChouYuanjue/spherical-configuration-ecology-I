import SphereWork.M604.Slab0_SB0_Data

namespace Sphere.Work.M604

private def S0_SB0_cqs7_0 : List Mon4 := [⟨6, 2, 0, 437668352364797857054752000⟩, ⟨6, 2, 1, -646756338613487797274580000⟩, ⟨6, 2, 2, 733683200548549607516160000⟩, ⟨6, 3, 0, 323597103133767132319650000⟩, ⟨6, 3, 1, 87486280640601447084480000⟩, ⟨6, 4, 0, 516534266442708810039744000⟩, ⟨7, 1, 0, 281112097150848075988075200⟩, ⟨7, 1, 1, -359311727240084742783660000⟩, ⟨7, 1, 2, -51110926916636415628800000⟩, ⟨7, 2, 0, -137292639468783738139200000⟩, ⟨7, 2, 1, -15840769681451308513920000⟩, ⟨7, 3, 0, 68997498668286731262720000⟩]
private def S0_SB0_cqs7_1 : List Mon4 := [⟨8, 0, 0, 310734741336097790414402700⟩, ⟨8, 0, 1, 114117372727662557553300000⟩, ⟨8, 0, 2, 315213493825991618457600000⟩, ⟨8, 1, 0, 25139487808894787087760000⟩, ⟨8, 1, 1, 0⟩, ⟨8, 2, 0, 0⟩, ⟨9, 0, 0, 552197074434442931894400000⟩, ⟨10, 0, 0, 351410577306429360862642500⟩]
def S0_SB0_cqs7_qs : List (List Mon4) := [S0_SB0_cqs7_0, S0_SB0_cqs7_1]

private theorem S0_SB0_R7_rb_ok :
    rowBatchOK S0_SB0_W S0_SB0_Bs S0_SB0_dk 49 ((S0_SB0_Ms.drop 49).take 7) ((S0_SB0_Bs.drop 49).take 7) = true := by decide +kernel

lemma S0_SB0_R7_rows :
    ∀ i, 49 ≤ i → i < 56 → rowOK S0_SB0_W (S0_SB0_Ms.getD i []) (S0_SB0_Bs.getD i []) S0_SB0_Bs S0_SB0_dk i = true :=
  rowBatchSlice_sound (by decide) (by decide) S0_SB0_R7_rb_ok

lemma S0_SB0_R7_poly :
    eqS (symUpperSlice 49 7 S0_SB0_Z S0_SB0_Ms) (toSTreeM S0_SB0_cqs7_qs) = true := by decide +kernel

end Sphere.Work.M604
