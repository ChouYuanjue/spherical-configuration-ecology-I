import SphereWork.M631.G07
import SphereWork.M631.S163
import SphereWork.M631.S164
import SphereWork.M631.S167
import SphereWork.M631.S168
import SphereWork.M631.S169
import SphereWork.M631.S170
import SphereWork.M631.S171
import SphereWork.M631.S172
import SphereWork.M631.S173
import SphereWork.M631.S174
import SphereWork.M631.S175
import SphereWork.M631.S176
import SphereWork.M631.S177
import SphereWork.M631.S178
import SphereWork.M631.S179
import SphereWork.M631.S180
import SphereWork.M631.S181

namespace Sphere.Work.M631

open Sphere Sphere.Tasks

private lemma node_2045 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12227919560874) (12407305848127) (13842396146150) (14201168720655) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12227919560874) (b0h := 12407305848127) (b1l := 13842396146150) (b1h := 14201168720655) (mid := 14021782433402)
    (c0_0l := 12227919560874) (c0_0h := 12407305848127) (c0_1l := 13842396146150) (c0_1h := 14021782433402)
    (c1_0l := 12227919560874) (c1_0h := 12407305848127) (c1_1l := 14021782433402) (c1_1h := 14201168720655)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S164 h0 hvc
  · exact node_2044 h1 hvc

private lemma node_2046 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12048533273621) (12407305848127) (13842396146150) (14201168720655) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12048533273621) (b0h := 12407305848127) (b1l := 13842396146150) (b1h := 14201168720655) (mid := 12227919560874)
    (c0_0l := 12048533273621) (c0_0h := 12227919560874) (c0_1l := 13842396146150) (c0_1h := 14201168720655)
    (c1_0l := 12227919560874) (c1_0h := 12407305848127) (c1_1l := 13842396146150) (c1_1h := 14201168720655)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S163 h0 hvc
  · exact node_2045 h1 hvc

private lemma node_2090 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12048533273621) (12407305848127) (13842396146150) (14559941295161) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12048533273621) (b0h := 12407305848127) (b1l := 13842396146150) (b1h := 14559941295161) (mid := 14201168720655)
    (c0_0l := 12048533273621) (c0_0h := 12407305848127) (c0_1l := 13842396146150) (c0_1h := 14201168720655)
    (c1_0l := 12048533273621) (c1_0h := 12407305848127) (c1_1l := 14201168720655) (c1_1h := 14559941295161)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_2046 h0 hvc
  · exact sound_S167 h1 hvc

private lemma node_2091 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (11689760699116) (12407305848127) (13842396146150) (14559941295161) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 11689760699116) (b0h := 12407305848127) (b1l := 13842396146150) (b1h := 14559941295161) (mid := 12048533273621)
    (c0_0l := 11689760699116) (c0_0h := 12048533273621) (c0_1l := 13842396146150) (c0_1h := 14559941295161)
    (c1_0l := 12048533273621) (c1_0h := 12407305848127) (c1_1l := 13842396146150) (c1_1h := 14559941295161)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1997 h0 hvc
  · exact node_2090 h1 hvc

private lemma node_2123 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (11689760699116) (12407305848127) (13842396146150) (15277486444172) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 11689760699116) (b0h := 12407305848127) (b1l := 13842396146150) (b1h := 15277486444172) (mid := 14559941295161)
    (c0_0l := 11689760699116) (c0_0h := 12407305848127) (c0_1l := 13842396146150) (c0_1h := 14559941295161)
    (c1_0l := 11689760699116) (c1_0h := 12407305848127) (c1_1l := 14559941295161) (c1_1h := 15277486444172)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_2091 h0 hvc
  · exact sound_S168 h1 hvc

private lemma node_2124 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (10972215550105) (12407305848127) (13842396146150) (15277486444172) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 10972215550105) (b0h := 12407305848127) (b1l := 13842396146150) (b1h := 15277486444172) (mid := 11689760699116)
    (c0_0l := 10972215550105) (c0_0h := 11689760699116) (c0_1l := 13842396146150) (c0_1h := 15277486444172)
    (c1_0l := 11689760699116) (c1_0h := 12407305848127) (c1_1l := 13842396146150) (c1_1h := 15277486444172)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1960 h0 hvc
  · exact node_2123 h1 hvc

private lemma node_2154 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (10972215550105) (12407305848127) (13842396146150) (16712576742195) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 10972215550105) (b0h := 12407305848127) (b1l := 13842396146150) (b1h := 16712576742195) (mid := 15277486444172)
    (c0_0l := 10972215550105) (c0_0h := 12407305848127) (c0_1l := 13842396146150) (c0_1h := 15277486444172)
    (c1_0l := 10972215550105) (c1_0h := 12407305848127) (c1_1l := 15277486444172) (c1_1h := 16712576742195)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_2124 h0 hvc
  · exact sound_S169 h1 hvc

private lemma node_2190 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12496998991753) (12586692135379) (13842396146150) (13932089289776) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12496998991753) (b0h := 12586692135379) (b1l := 13842396146150) (b1h := 13932089289776) (mid := 12541845563566)
    (c0_0l := 12496998991753) (c0_0h := 12541845563566) (c0_1l := 13842396146150) (c0_1h := 13932089289776)
    (c1_0l := 12541845563566) (c1_0h := 12586692135379) (c1_1l := 13842396146150) (c1_1h := 13932089289776)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S171 h0 hvc
  · exact sound_S172 h1 hvc

private lemma node_2200 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12496998991753) (12586692135379) (13842396146150) (14021782433402) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12496998991753) (b0h := 12586692135379) (b1l := 13842396146150) (b1h := 14021782433402) (mid := 13932089289776)
    (c0_0l := 12496998991753) (c0_0h := 12586692135379) (c0_1l := 13842396146150) (c0_1h := 13932089289776)
    (c1_0l := 12496998991753) (c1_0h := 12586692135379) (c1_1l := 13932089289776) (c1_1h := 14021782433402)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_2190 h0 hvc
  · exact sound_S173 h1 hvc

private lemma node_2201 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12407305848127) (12586692135379) (13842396146150) (14021782433402) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12407305848127) (b0h := 12586692135379) (b1l := 13842396146150) (b1h := 14021782433402) (mid := 12496998991753)
    (c0_0l := 12407305848127) (c0_0h := 12496998991753) (c0_1l := 13842396146150) (c0_1h := 14021782433402)
    (c1_0l := 12496998991753) (c1_0h := 12586692135379) (c1_1l := 13842396146150) (c1_1h := 14021782433402)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S170 h0 hvc
  · exact node_2200 h1 hvc

private lemma node_2215 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12407305848127) (12586692135379) (13842396146150) (14201168720655) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12407305848127) (b0h := 12586692135379) (b1l := 13842396146150) (b1h := 14201168720655) (mid := 14021782433402)
    (c0_0l := 12407305848127) (c0_0h := 12586692135379) (c0_1l := 13842396146150) (c0_1h := 14021782433402)
    (c1_0l := 12407305848127) (c1_0h := 12586692135379) (c1_1l := 14021782433402) (c1_1h := 14201168720655)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_2201 h0 hvc
  · exact sound_S174 h1 hvc

private lemma node_2237 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12407305848127) (12766078422632) (13842396146150) (14201168720655) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12407305848127) (b0h := 12766078422632) (b1l := 13842396146150) (b1h := 14201168720655) (mid := 12586692135379)
    (c0_0l := 12407305848127) (c0_0h := 12586692135379) (c0_1l := 13842396146150) (c0_1h := 14201168720655)
    (c1_0l := 12586692135379) (c1_0h := 12766078422632) (c1_1l := 13842396146150) (c1_1h := 14201168720655)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_2215 h0 hvc
  · exact sound_S175 h1 hvc

private lemma node_2239 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12407305848127) (12766078422632) (13842396146150) (14559941295161) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12407305848127) (b0h := 12766078422632) (b1l := 13842396146150) (b1h := 14559941295161) (mid := 14201168720655)
    (c0_0l := 12407305848127) (c0_0h := 12766078422632) (c0_1l := 13842396146150) (c0_1h := 14201168720655)
    (c1_0l := 12407305848127) (c1_0h := 12766078422632) (c1_1l := 14201168720655) (c1_1h := 14559941295161)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_2237 h0 hvc
  · exact sound_S176 h1 hvc

private lemma node_2243 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12407305848127) (13124850997138) (13842396146150) (14559941295161) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12407305848127) (b0h := 13124850997138) (b1l := 13842396146150) (b1h := 14559941295161) (mid := 12766078422632)
    (c0_0l := 12407305848127) (c0_0h := 12766078422632) (c0_1l := 13842396146150) (c0_1h := 14559941295161)
    (c1_0l := 12766078422632) (c1_0h := 13124850997138) (c1_1l := 13842396146150) (c1_1h := 14559941295161)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_2239 h0 hvc
  · exact sound_S177 h1 hvc

private lemma node_2245 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12407305848127) (13124850997138) (13842396146150) (15277486444172) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12407305848127) (b0h := 13124850997138) (b1l := 13842396146150) (b1h := 15277486444172) (mid := 14559941295161)
    (c0_0l := 12407305848127) (c0_0h := 13124850997138) (c0_1l := 13842396146150) (c0_1h := 14559941295161)
    (c1_0l := 12407305848127) (c1_0h := 13124850997138) (c1_1l := 14559941295161) (c1_1h := 15277486444172)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_2243 h0 hvc
  · exact sound_S178 h1 hvc

private lemma node_2247 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12407305848127) (13842396146150) (13842396146150) (15277486444172) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12407305848127) (b0h := 13842396146150) (b1l := 13842396146150) (b1h := 15277486444172) (mid := 13124850997138)
    (c0_0l := 12407305848127) (c0_0h := 13124850997138) (c0_1l := 13842396146150) (c0_1h := 15277486444172)
    (c1_0l := 13124850997138) (c1_0h := 13842396146150) (c1_1l := 13842396146150) (c1_1h := 15277486444172)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_2245 h0 hvc
  · exact sound_S179 h1 hvc

private lemma node_2249 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12407305848127) (13842396146150) (13842396146150) (16712576742195) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12407305848127) (b0h := 13842396146150) (b1l := 13842396146150) (b1h := 16712576742195) (mid := 15277486444172)
    (c0_0l := 12407305848127) (c0_0h := 13842396146150) (c0_1l := 13842396146150) (c0_1h := 15277486444172)
    (c1_0l := 12407305848127) (c1_0h := 13842396146150) (c1_1l := 15277486444172) (c1_1h := 16712576742195)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_2247 h0 hvc
  · exact sound_S180 h1 hvc

private lemma node_2250 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (10972215550105) (13842396146150) (13842396146150) (16712576742195) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 10972215550105) (b0h := 13842396146150) (b1l := 13842396146150) (b1h := 16712576742195) (mid := 12407305848127)
    (c0_0l := 10972215550105) (c0_0h := 12407305848127) (c0_1l := 13842396146150) (c0_1h := 16712576742195)
    (c1_0l := 12407305848127) (c1_0h := 13842396146150) (c1_1l := 13842396146150) (c1_1h := 16712576742195)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_2154 h0 hvc
  · exact node_2249 h1 hvc

private lemma node_2251 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (10972215550105) (13842396146150) (10972215550105) (16712576742195) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 10972215550105) (b0h := 13842396146150) (b1l := 10972215550105) (b1h := 16712576742195) (mid := 13842396146150)
    (c0_0l := 10972215550105) (c0_0h := 13842396146150) (c0_1l := 10972215550105) (c0_1h := 13842396146150)
    (c1_0l := 10972215550105) (c1_0h := 13842396146150) (c1_1l := 13842396146150) (c1_1h := 16712576742195)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1809 h0 hvc
  · exact node_2250 h1 hvc

theorem node_2253 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (10972215550105) (16712576742195) (10972215550105) (16712576742195) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 10972215550105) (b0h := 16712576742195) (b1l := 10972215550105) (b1h := 16712576742195) (mid := 13842396146150)
    (c0_0l := 10972215550105) (c0_0h := 13842396146150) (c0_1l := 10972215550105) (c0_1h := 16712576742195)
    (c1_0l := 13842396146150) (c1_0h := 16712576742195) (c1_1l := 13842396146150) (c1_1h := 16712576742195)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_2251 h0 hvc
  · exact sound_S181 h1 hvc

end Sphere.Work.M631
