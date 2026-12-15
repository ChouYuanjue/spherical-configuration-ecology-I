import SphereWork.M631.G02
import SphereWork.M631.S063
import SphereWork.M631.S064
import SphereWork.M631.S065
import SphereWork.M631.S068
import SphereWork.M631.S069
import SphereWork.M631.S070
import SphereWork.M631.S071
import SphereWork.M631.S072
import SphereWork.M631.S073
import SphereWork.M631.S074
import SphereWork.M631.S075
import SphereWork.M631.S076
import SphereWork.M631.S077
import SphereWork.M631.S078
import SphereWork.M631.S079
import SphereWork.M631.S080
import SphereWork.M631.S081
import SphereWork.M631.S082
import SphereWork.M631.S083
import SphereWork.M631.S084
import SphereWork.M631.S087
import SphereWork.M631.S088
import SphereWork.M631.S089

namespace Sphere.Work.M631

open Sphere Sphere.Tasks

private lemma node_884 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12586692135379) (12676385279005) (13663009858897) (13842396146150) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12586692135379) (b0h := 12676385279005) (b1l := 13663009858897) (b1h := 13842396146150) (mid := 13752703002523)
    (c0_0l := 12586692135379) (c0_0h := 12676385279005) (c0_1l := 13663009858897) (c0_1h := 13752703002523)
    (c1_0l := 12586692135379) (c1_0h := 12676385279005) (c1_1l := 13752703002523) (c1_1h := 13842396146150)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S065 h0 hvc
  · exact node_883 h1 hvc

private lemma node_926 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12721231850818) (12766078422632) (13663009858897) (13752703002523) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12721231850818) (b0h := 12766078422632) (b1l := 13663009858897) (b1h := 13752703002523) (mid := 13707856430710)
    (c0_0l := 12721231850818) (c0_0h := 12766078422632) (c0_1l := 13663009858897) (c0_1h := 13707856430710)
    (c1_0l := 12721231850818) (c1_0h := 12766078422632) (c1_1l := 13707856430710) (c1_1h := 13752703002523)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S069 h0 hvc
  · exact sound_S070 h1 hvc

private lemma node_927 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12676385279005) (12766078422632) (13663009858897) (13752703002523) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12676385279005) (b0h := 12766078422632) (b1l := 13663009858897) (b1h := 13752703002523) (mid := 12721231850818)
    (c0_0l := 12676385279005) (c0_0h := 12721231850818) (c0_1l := 13663009858897) (c0_1h := 13752703002523)
    (c1_0l := 12721231850818) (c1_0h := 12766078422632) (c1_1l := 13663009858897) (c1_1h := 13752703002523)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S068 h0 hvc
  · exact node_926 h1 hvc

private lemma node_945 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12676385279005) (12766078422632) (13663009858897) (13842396146150) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12676385279005) (b0h := 12766078422632) (b1l := 13663009858897) (b1h := 13842396146150) (mid := 13752703002523)
    (c0_0l := 12676385279005) (c0_0h := 12766078422632) (c0_1l := 13663009858897) (c0_1h := 13752703002523)
    (c1_0l := 12676385279005) (c1_0h := 12766078422632) (c1_1l := 13752703002523) (c1_1h := 13842396146150)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_927 h0 hvc
  · exact sound_S071 h1 hvc

private lemma node_946 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12586692135379) (12766078422632) (13663009858897) (13842396146150) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12586692135379) (b0h := 12766078422632) (b1l := 13663009858897) (b1h := 13842396146150) (mid := 12676385279005)
    (c0_0l := 12586692135379) (c0_0h := 12676385279005) (c0_1l := 13663009858897) (c0_1h := 13842396146150)
    (c1_0l := 12676385279005) (c1_0h := 12766078422632) (c1_1l := 13663009858897) (c1_1h := 13842396146150)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_884 h0 hvc
  · exact node_945 h1 hvc

private lemma node_947 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12407305848127) (12766078422632) (13663009858897) (13842396146150) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12407305848127) (b0h := 12766078422632) (b1l := 13663009858897) (b1h := 13842396146150) (mid := 12586692135379)
    (c0_0l := 12407305848127) (c0_0h := 12586692135379) (c0_1l := 13663009858897) (c0_1h := 13842396146150)
    (c1_0l := 12586692135379) (c1_0h := 12766078422632) (c1_1l := 13663009858897) (c1_1h := 13842396146150)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S064 h0 hvc
  · exact node_946 h1 hvc

theorem node_948 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12407305848127) (12766078422632) (13483623571644) (13842396146150) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12407305848127) (b0h := 12766078422632) (b1l := 13483623571644) (b1h := 13842396146150) (mid := 13663009858897)
    (c0_0l := 12407305848127) (c0_0h := 12766078422632) (c0_1l := 13483623571644) (c0_1h := 13663009858897)
    (c1_0l := 12407305848127) (c1_0h := 12766078422632) (c1_1l := 13663009858897) (c1_1h := 13842396146150)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S063 h0 hvc
  · exact node_947 h1 hvc

private lemma node_979 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12810924994445) (12855771566258) (13573316715270) (13618163287083) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12810924994445) (b0h := 12855771566258) (b1l := 13573316715270) (b1h := 13618163287083) (mid := 12833348280351)
    (c0_0l := 12810924994445) (c0_0h := 12833348280351) (c0_1l := 13573316715270) (c0_1h := 13618163287083)
    (c1_0l := 12833348280351) (c1_0h := 12855771566258) (c1_1l := 13573316715270) (c1_1h := 13618163287083)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S074 h0 hvc
  · exact sound_S075 h1 hvc

private lemma node_980 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12766078422632) (12855771566258) (13573316715270) (13618163287083) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12766078422632) (b0h := 12855771566258) (b1l := 13573316715270) (b1h := 13618163287083) (mid := 12810924994445)
    (c0_0l := 12766078422632) (c0_0h := 12810924994445) (c0_1l := 13573316715270) (c0_1h := 13618163287083)
    (c1_0l := 12810924994445) (c1_0h := 12855771566258) (c1_1l := 13573316715270) (c1_1h := 13618163287083)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S073 h0 hvc
  · exact node_979 h1 hvc

private lemma node_1001 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12766078422632) (12810924994445) (13618163287083) (13663009858897) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12766078422632) (b0h := 12810924994445) (b1l := 13618163287083) (b1h := 13663009858897) (mid := 13640586572990)
    (c0_0l := 12766078422632) (c0_0h := 12810924994445) (c0_1l := 13618163287083) (c0_1h := 13640586572990)
    (c1_0l := 12766078422632) (c1_0h := 12810924994445) (c1_1l := 13640586572990) (c1_1h := 13663009858897)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S076 h0 hvc
  · exact sound_S077 h1 hvc

private lemma node_1043 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12766078422632) (12855771566258) (13618163287083) (13663009858897) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12766078422632) (b0h := 12855771566258) (b1l := 13618163287083) (b1h := 13663009858897) (mid := 12810924994445)
    (c0_0l := 12766078422632) (c0_0h := 12810924994445) (c0_1l := 13618163287083) (c0_1h := 13663009858897)
    (c1_0l := 12810924994445) (c1_0h := 12855771566258) (c1_1l := 13618163287083) (c1_1h := 13663009858897)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1001 h0 hvc
  · exact sound_S078 h1 hvc

private lemma node_1044 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12766078422632) (12855771566258) (13573316715270) (13663009858897) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12766078422632) (b0h := 12855771566258) (b1l := 13573316715270) (b1h := 13663009858897) (mid := 13618163287083)
    (c0_0l := 12766078422632) (c0_0h := 12855771566258) (c0_1l := 13573316715270) (c0_1h := 13618163287083)
    (c1_0l := 12766078422632) (c1_0h := 12855771566258) (c1_1l := 13618163287083) (c1_1h := 13663009858897)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_980 h0 hvc
  · exact node_1043 h1 hvc

theorem node_1045 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12766078422632) (12855771566258) (13483623571644) (13663009858897) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12766078422632) (b0h := 12855771566258) (b1l := 13483623571644) (b1h := 13663009858897) (mid := 13573316715270)
    (c0_0l := 12766078422632) (c0_0h := 12855771566258) (c0_1l := 13483623571644) (c0_1h := 13573316715270)
    (c1_0l := 12766078422632) (c1_0h := 12855771566258) (c1_1l := 13573316715270) (c1_1h := 13663009858897)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S072 h0 hvc
  · exact node_1044 h1 hvc

private lemma node_1088 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12889406495117) (12900618138071) (13550893429363) (13573316715270) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12889406495117) (b0h := 12900618138071) (b1l := 13550893429363) (b1h := 13573316715270) (mid := 13562105072316)
    (c0_0l := 12889406495117) (c0_0h := 12900618138071) (c0_1l := 13550893429363) (c0_1h := 13562105072316)
    (c1_0l := 12889406495117) (c1_0h := 12900618138071) (c1_1l := 13562105072316) (c1_1h := 13573316715270)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S083 h0 hvc
  · exact sound_S084 h1 hvc

private lemma node_1089 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12878194852164) (12900618138071) (13550893429363) (13573316715270) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12878194852164) (b0h := 12900618138071) (b1l := 13550893429363) (b1h := 13573316715270) (mid := 12889406495117)
    (c0_0l := 12878194852164) (c0_0h := 12889406495117) (c0_1l := 13550893429363) (c0_1h := 13573316715270)
    (c1_0l := 12889406495117) (c1_0h := 12900618138071) (c1_1l := 13550893429363) (c1_1h := 13573316715270)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S082 h0 hvc
  · exact node_1088 h1 hvc

private lemma node_1090 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12878194852164) (12900618138071) (13528470143457) (13573316715270) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12878194852164) (b0h := 12900618138071) (b1l := 13528470143457) (b1h := 13573316715270) (mid := 13550893429363)
    (c0_0l := 12878194852164) (c0_0h := 12900618138071) (c0_1l := 13528470143457) (c0_1h := 13550893429363)
    (c1_0l := 12878194852164) (c1_0h := 12900618138071) (c1_1l := 13550893429363) (c1_1h := 13573316715270)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S081 h0 hvc
  · exact node_1089 h1 hvc

private lemma node_1091 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12855771566258) (12900618138071) (13528470143457) (13573316715270) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12855771566258) (b0h := 12900618138071) (b1l := 13528470143457) (b1h := 13573316715270) (mid := 12878194852164)
    (c0_0l := 12855771566258) (c0_0h := 12878194852164) (c0_1l := 13528470143457) (c0_1h := 13573316715270)
    (c1_0l := 12878194852164) (c1_0h := 12900618138071) (c1_1l := 13528470143457) (c1_1h := 13573316715270)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S080 h0 hvc
  · exact node_1090 h1 hvc

theorem node_1092 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12855771566258) (12900618138071) (13483623571644) (13573316715270) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12855771566258) (b0h := 12900618138071) (b1l := 13483623571644) (b1h := 13573316715270) (mid := 13528470143457)
    (c0_0l := 12855771566258) (c0_0h := 12900618138071) (c0_1l := 13483623571644) (c0_1h := 13528470143457)
    (c1_0l := 12855771566258) (c1_0h := 12900618138071) (c1_1l := 13528470143457) (c1_1h := 13573316715270)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S079 h0 hvc
  · exact node_1091 h1 hvc

private lemma node_1122 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12923041423978) (12934253066931) (13517258500503) (13528470143457) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12923041423978) (b0h := 12934253066931) (b1l := 13517258500503) (b1h := 13528470143457) (mid := 13522864321980)
    (c0_0l := 12923041423978) (c0_0h := 12934253066931) (c0_1l := 13517258500503) (c0_1h := 13522864321980)
    (c1_0l := 12923041423978) (c1_0h := 12934253066931) (c1_1l := 13522864321980) (c1_1h := 13528470143457)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S088 h0 hvc
  · exact sound_S089 h1 hvc

theorem node_1123 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12923041423978) (12934253066931) (13506046857550) (13528470143457) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12923041423978) (b0h := 12934253066931) (b1l := 13506046857550) (b1h := 13528470143457) (mid := 13517258500503)
    (c0_0l := 12923041423978) (c0_0h := 12934253066931) (c0_1l := 13506046857550) (c0_1h := 13517258500503)
    (c1_0l := 12923041423978) (c1_0h := 12934253066931) (c1_1l := 13517258500503) (c1_1h := 13528470143457)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S087 h0 hvc
  · exact node_1122 h1 hvc

end Sphere.Work.M631
