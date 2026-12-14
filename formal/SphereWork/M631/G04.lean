import SphereWork.M631.G03
import SphereWork.M631.S085
import SphereWork.M631.S086
import SphereWork.M631.S090
import SphereWork.M631.S091
import SphereWork.M631.S092
import SphereWork.M631.S093
import SphereWork.M631.S094
import SphereWork.M631.S095
import SphereWork.M631.S096
import SphereWork.M631.S097
import SphereWork.M631.S098
import SphereWork.M631.S099
import SphereWork.M631.S100
import SphereWork.M631.S101
import SphereWork.M631.S102
import SphereWork.M631.S103
import SphereWork.M631.S104
import SphereWork.M631.S105

namespace Sphere.Work.M631

open Sphere Sphere.Tasks

private lemma node_1152 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12934253066931) (12945464709885) (13506046857550) (13517258500503) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12934253066931) (b0h := 12945464709885) (b1l := 13506046857550) (b1h := 13517258500503) (mid := 12939858888408)
    (c0_0l := 12934253066931) (c0_0h := 12939858888408) (c0_1l := 13506046857550) (c0_1h := 13517258500503)
    (c1_0l := 12939858888408) (c1_0h := 12945464709885) (c1_1l := 13506046857550) (c1_1h := 13517258500503)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S090 h0 hvc
  · exact sound_S091 h1 hvc

private lemma node_1164 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12934253066931) (12945464709885) (13506046857550) (13528470143457) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12934253066931) (b0h := 12945464709885) (b1l := 13506046857550) (b1h := 13528470143457) (mid := 13517258500503)
    (c0_0l := 12934253066931) (c0_0h := 12945464709885) (c0_1l := 13506046857550) (c0_1h := 13517258500503)
    (c1_0l := 12934253066931) (c1_0h := 12945464709885) (c1_1l := 13517258500503) (c1_1h := 13528470143457)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1152 h0 hvc
  · exact sound_S092 h1 hvc

private lemma node_1165 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12923041423978) (12945464709885) (13506046857550) (13528470143457) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12923041423978) (b0h := 12945464709885) (b1l := 13506046857550) (b1h := 13528470143457) (mid := 12934253066931)
    (c0_0l := 12923041423978) (c0_0h := 12934253066931) (c0_1l := 13506046857550) (c0_1h := 13528470143457)
    (c1_0l := 12934253066931) (c1_0h := 12945464709885) (c1_1l := 13506046857550) (c1_1h := 13528470143457)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1123 h0 hvc
  · exact node_1164 h1 hvc

private lemma node_1166 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12923041423978) (12945464709885) (13483623571644) (13528470143457) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12923041423978) (b0h := 12945464709885) (b1l := 13483623571644) (b1h := 13528470143457) (mid := 13506046857550)
    (c0_0l := 12923041423978) (c0_0h := 12945464709885) (c0_1l := 13483623571644) (c0_1h := 13506046857550)
    (c1_0l := 12923041423978) (c1_0h := 12945464709885) (c1_1l := 13506046857550) (c1_1h := 13528470143457)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S086 h0 hvc
  · exact node_1165 h1 hvc

private lemma node_1167 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12900618138071) (12945464709885) (13483623571644) (13528470143457) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12900618138071) (b0h := 12945464709885) (b1l := 13483623571644) (b1h := 13528470143457) (mid := 12923041423978)
    (c0_0l := 12900618138071) (c0_0h := 12923041423978) (c0_1l := 13483623571644) (c0_1h := 13528470143457)
    (c1_0l := 12923041423978) (c1_0h := 12945464709885) (c1_1l := 13483623571644) (c1_1h := 13528470143457)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S085 h0 hvc
  · exact node_1166 h1 hvc

private lemma node_1191 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12900618138071) (12911829781024) (13539681786410) (13550893429363) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12900618138071) (b0h := 12911829781024) (b1l := 13539681786410) (b1h := 13550893429363) (mid := 12906223959547)
    (c0_0l := 12900618138071) (c0_0h := 12906223959547) (c0_1l := 13539681786410) (c0_1h := 13550893429363)
    (c1_0l := 12906223959547) (c1_0h := 12911829781024) (c1_1l := 13539681786410) (c1_1h := 13550893429363)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S094 h0 hvc
  · exact sound_S095 h1 hvc

private lemma node_1192 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12900618138071) (12911829781024) (13528470143457) (13550893429363) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12900618138071) (b0h := 12911829781024) (b1l := 13528470143457) (b1h := 13550893429363) (mid := 13539681786410)
    (c0_0l := 12900618138071) (c0_0h := 12911829781024) (c0_1l := 13528470143457) (c0_1h := 13539681786410)
    (c1_0l := 12900618138071) (c1_0h := 12911829781024) (c1_1l := 13539681786410) (c1_1h := 13550893429363)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S093 h0 hvc
  · exact node_1191 h1 hvc

private lemma node_1217 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12911829781024) (12923041423978) (13528470143457) (13539681786410) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12911829781024) (b0h := 12923041423978) (b1l := 13528470143457) (b1h := 13539681786410) (mid := 12917435602501)
    (c0_0l := 12911829781024) (c0_0h := 12917435602501) (c0_1l := 13528470143457) (c0_1h := 13539681786410)
    (c1_0l := 12917435602501) (c1_0h := 12923041423978) (c1_1l := 13528470143457) (c1_1h := 13539681786410)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S096 h0 hvc
  · exact sound_S097 h1 hvc

private lemma node_1229 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12911829781024) (12923041423978) (13528470143457) (13550893429363) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12911829781024) (b0h := 12923041423978) (b1l := 13528470143457) (b1h := 13550893429363) (mid := 13539681786410)
    (c0_0l := 12911829781024) (c0_0h := 12923041423978) (c0_1l := 13528470143457) (c0_1h := 13539681786410)
    (c1_0l := 12911829781024) (c1_0h := 12923041423978) (c1_1l := 13539681786410) (c1_1h := 13550893429363)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1217 h0 hvc
  · exact sound_S098 h1 hvc

private lemma node_1230 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12900618138071) (12923041423978) (13528470143457) (13550893429363) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12900618138071) (b0h := 12923041423978) (b1l := 13528470143457) (b1h := 13550893429363) (mid := 12911829781024)
    (c0_0l := 12900618138071) (c0_0h := 12911829781024) (c0_1l := 13528470143457) (c0_1h := 13550893429363)
    (c1_0l := 12911829781024) (c1_0h := 12923041423978) (c1_1l := 13528470143457) (c1_1h := 13550893429363)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1192 h0 hvc
  · exact node_1229 h1 hvc

private lemma node_1244 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12900618138071) (12923041423978) (13528470143457) (13573316715270) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12900618138071) (b0h := 12923041423978) (b1l := 13528470143457) (b1h := 13573316715270) (mid := 13550893429363)
    (c0_0l := 12900618138071) (c0_0h := 12923041423978) (c0_1l := 13528470143457) (c0_1h := 13550893429363)
    (c1_0l := 12900618138071) (c1_0h := 12923041423978) (c1_1l := 13550893429363) (c1_1h := 13573316715270)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1230 h0 hvc
  · exact sound_S099 h1 hvc

private lemma node_1262 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12900618138071) (12945464709885) (13528470143457) (13573316715270) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12900618138071) (b0h := 12945464709885) (b1l := 13528470143457) (b1h := 13573316715270) (mid := 12923041423978)
    (c0_0l := 12900618138071) (c0_0h := 12923041423978) (c0_1l := 13528470143457) (c0_1h := 13573316715270)
    (c1_0l := 12923041423978) (c1_0h := 12945464709885) (c1_1l := 13528470143457) (c1_1h := 13573316715270)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1244 h0 hvc
  · exact sound_S100 h1 hvc

private lemma node_1263 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12900618138071) (12945464709885) (13483623571644) (13573316715270) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12900618138071) (b0h := 12945464709885) (b1l := 13483623571644) (b1h := 13573316715270) (mid := 13528470143457)
    (c0_0l := 12900618138071) (c0_0h := 12945464709885) (c0_1l := 13483623571644) (c0_1h := 13528470143457)
    (c1_0l := 12900618138071) (c1_0h := 12945464709885) (c1_1l := 13528470143457) (c1_1h := 13573316715270)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1167 h0 hvc
  · exact node_1262 h1 hvc

private lemma node_1264 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12855771566258) (12945464709885) (13483623571644) (13573316715270) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12855771566258) (b0h := 12945464709885) (b1l := 13483623571644) (b1h := 13573316715270) (mid := 12900618138071)
    (c0_0l := 12855771566258) (c0_0h := 12900618138071) (c0_1l := 13483623571644) (c0_1h := 13573316715270)
    (c1_0l := 12900618138071) (c1_0h := 12945464709885) (c1_1l := 13483623571644) (c1_1h := 13573316715270)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1092 h0 hvc
  · exact node_1263 h1 hvc

private lemma node_1325 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12855771566258) (12900618138071) (13573316715270) (13618163287083) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12855771566258) (b0h := 12900618138071) (b1l := 13573316715270) (b1h := 13618163287083) (mid := 12878194852164)
    (c0_0l := 12855771566258) (c0_0h := 12878194852164) (c0_1l := 13573316715270) (c0_1h := 13618163287083)
    (c1_0l := 12878194852164) (c1_0h := 12900618138071) (c1_1l := 13573316715270) (c1_1h := 13618163287083)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S101 h0 hvc
  · exact sound_S102 h1 hvc

private lemma node_1327 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12855771566258) (12900618138071) (13573316715270) (13663009858897) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12855771566258) (b0h := 12900618138071) (b1l := 13573316715270) (b1h := 13663009858897) (mid := 13618163287083)
    (c0_0l := 12855771566258) (c0_0h := 12900618138071) (c0_1l := 13573316715270) (c0_1h := 13618163287083)
    (c1_0l := 12855771566258) (c1_0h := 12900618138071) (c1_1l := 13618163287083) (c1_1h := 13663009858897)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1325 h0 hvc
  · exact sound_S103 h1 hvc

private lemma node_1329 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12855771566258) (12945464709885) (13573316715270) (13663009858897) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12855771566258) (b0h := 12945464709885) (b1l := 13573316715270) (b1h := 13663009858897) (mid := 12900618138071)
    (c0_0l := 12855771566258) (c0_0h := 12900618138071) (c0_1l := 13573316715270) (c0_1h := 13663009858897)
    (c1_0l := 12900618138071) (c1_0h := 12945464709885) (c1_1l := 13573316715270) (c1_1h := 13663009858897)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1327 h0 hvc
  · exact sound_S104 h1 hvc

private lemma node_1330 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12855771566258) (12945464709885) (13483623571644) (13663009858897) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12855771566258) (b0h := 12945464709885) (b1l := 13483623571644) (b1h := 13663009858897) (mid := 13573316715270)
    (c0_0l := 12855771566258) (c0_0h := 12945464709885) (c0_1l := 13483623571644) (c0_1h := 13573316715270)
    (c1_0l := 12855771566258) (c1_0h := 12945464709885) (c1_1l := 13573316715270) (c1_1h := 13663009858897)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1264 h0 hvc
  · exact node_1329 h1 hvc

private lemma node_1331 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12766078422632) (12945464709885) (13483623571644) (13663009858897) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12766078422632) (b0h := 12945464709885) (b1l := 13483623571644) (b1h := 13663009858897) (mid := 12855771566258)
    (c0_0l := 12766078422632) (c0_0h := 12855771566258) (c0_1l := 13483623571644) (c0_1h := 13663009858897)
    (c1_0l := 12855771566258) (c1_0h := 12945464709885) (c1_1l := 13483623571644) (c1_1h := 13663009858897)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1045 h0 hvc
  · exact node_1330 h1 hvc

theorem node_1371 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12766078422632) (12945464709885) (13483623571644) (13842396146150) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12766078422632) (b0h := 12945464709885) (b1l := 13483623571644) (b1h := 13842396146150) (mid := 13663009858897)
    (c0_0l := 12766078422632) (c0_0h := 12945464709885) (c0_1l := 13483623571644) (c0_1h := 13663009858897)
    (c1_0l := 12766078422632) (c1_0h := 12945464709885) (c1_1l := 13663009858897) (c1_1h := 13842396146150)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1331 h0 hvc
  · exact sound_S105 h1 hvc

end Sphere.Work.M631
