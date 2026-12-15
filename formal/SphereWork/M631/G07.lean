import SphereWork.M631.G05
import SphereWork.M631.G06
import SphereWork.M631.S001
import SphereWork.M631.S144
import SphereWork.M631.S145
import SphereWork.M631.S146
import SphereWork.M631.S147
import SphereWork.M631.S148
import SphereWork.M631.S149
import SphereWork.M631.S150
import SphereWork.M631.S151
import SphereWork.M631.S152
import SphereWork.M631.S153
import SphereWork.M631.S154
import SphereWork.M631.S155
import SphereWork.M631.S156
import SphereWork.M631.S157
import SphereWork.M631.S158
import SphereWork.M631.S159
import SphereWork.M631.S160
import SphereWork.M631.S161
import SphereWork.M631.S162
import SphereWork.M631.S165
import SphereWork.M631.S166

namespace Sphere.Work.M631

open Sphere Sphere.Tasks

private lemma node_1803 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13124850997138) (13483623571644) (13124850997138) (13483623571644) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 13124850997138) (b0h := 13483623571644) (b1l := 13124850997138) (b1h := 13483623571644) (mid := 13304237284391)
    (c0_0l := 13124850997138) (c0_0h := 13304237284391) (c0_1l := 13124850997138) (c0_1h := 13483623571644)
    (c1_0l := 13304237284391) (c1_0h := 13483623571644) (c1_1l := 13304237284391) (c1_1h := 13483623571644)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1801 h0 hvc
  · exact sound_S144 h1 hvc

private lemma node_1805 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13124850997138) (13483623571644) (13124850997138) (13842396146150) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 13124850997138) (b0h := 13483623571644) (b1l := 13124850997138) (b1h := 13842396146150) (mid := 13483623571644)
    (c0_0l := 13124850997138) (c0_0h := 13483623571644) (c0_1l := 13124850997138) (c0_1h := 13483623571644)
    (c1_0l := 13124850997138) (c1_0h := 13483623571644) (c1_1l := 13483623571644) (c1_1h := 13842396146150)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1803 h0 hvc
  · exact sound_S145 h1 hvc

private lemma node_1807 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13124850997138) (13842396146150) (13124850997138) (13842396146150) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 13124850997138) (b0h := 13842396146150) (b1l := 13124850997138) (b1h := 13842396146150) (mid := 13483623571644)
    (c0_0l := 13124850997138) (c0_0h := 13483623571644) (c0_1l := 13124850997138) (c0_1h := 13842396146150)
    (c1_0l := 13483623571644) (c1_0h := 13842396146150) (c1_1l := 13483623571644) (c1_1h := 13842396146150)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1805 h0 hvc
  · exact sound_S146 h1 hvc

private lemma node_1808 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12407305848127) (13842396146150) (12407305848127) (13842396146150) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12407305848127) (b0h := 13842396146150) (b1l := 12407305848127) (b1h := 13842396146150) (mid := 13124850997138)
    (c0_0l := 12407305848127) (c0_0h := 13124850997138) (c0_1l := 12407305848127) (c0_1h := 13842396146150)
    (c1_0l := 13124850997138) (c1_0h := 13842396146150) (c1_1l := 13124850997138) (c1_1h := 13842396146150)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1502 h0 hvc
  · exact node_1807 h1 hvc

theorem node_1809 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (10972215550105) (13842396146150) (10972215550105) (13842396146150) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 10972215550105) (b0h := 13842396146150) (b1l := 10972215550105) (b1h := 13842396146150) (mid := 12407305848127)
    (c0_0l := 10972215550105) (c0_0h := 12407305848127) (c0_1l := 10972215550105) (c0_1h := 13842396146150)
    (c1_0l := 12407305848127) (c1_0h := 13842396146150) (c1_1l := 12407305848127) (c1_1h := 13842396146150)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S001 h0 hvc
  · exact node_1808 h1 hvc

private lemma node_1839 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (11330988124610) (11689760699116) (13842396146150) (14559941295161) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 11330988124610) (b0h := 11689760699116) (b1l := 13842396146150) (b1h := 14559941295161) (mid := 14201168720655)
    (c0_0l := 11330988124610) (c0_0h := 11689760699116) (c0_1l := 13842396146150) (c0_1h := 14201168720655)
    (c1_0l := 11330988124610) (c1_0h := 11689760699116) (c1_1l := 14201168720655) (c1_1h := 14559941295161)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S148 h0 hvc
  · exact sound_S149 h1 hvc

private lemma node_1840 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (10972215550105) (11689760699116) (13842396146150) (14559941295161) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 10972215550105) (b0h := 11689760699116) (b1l := 13842396146150) (b1h := 14559941295161) (mid := 11330988124610)
    (c0_0l := 10972215550105) (c0_0h := 11330988124610) (c0_1l := 13842396146150) (c0_1h := 14559941295161)
    (c1_0l := 11330988124610) (c1_0h := 11689760699116) (c1_1l := 13842396146150) (c1_1h := 14559941295161)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S147 h0 hvc
  · exact node_1839 h1 hvc

private lemma node_1862 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (10972215550105) (11330988124610) (14918713869666) (15098100156919) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 10972215550105) (b0h := 11330988124610) (b1l := 14918713869666) (b1h := 15098100156919) (mid := 11151601837357)
    (c0_0l := 10972215550105) (c0_0h := 11151601837357) (c0_1l := 14918713869666) (c0_1h := 15098100156919)
    (c1_0l := 11151601837357) (c1_0h := 11330988124610) (c1_1l := 14918713869666) (c1_1h := 15098100156919)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S151 h0 hvc
  · exact sound_S152 h1 hvc

private lemma node_1883 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (10972215550105) (11151601837357) (15098100156919) (15277486444172) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 10972215550105) (b0h := 11151601837357) (b1l := 15098100156919) (b1h := 15277486444172) (mid := 15187793300545)
    (c0_0l := 10972215550105) (c0_0h := 11151601837357) (c0_1l := 15098100156919) (c0_1h := 15187793300545)
    (c1_0l := 10972215550105) (c1_0h := 11151601837357) (c1_1l := 15187793300545) (c1_1h := 15277486444172)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S153 h0 hvc
  · exact sound_S154 h1 hvc

private lemma node_1899 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (10972215550105) (11330988124610) (15098100156919) (15277486444172) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 10972215550105) (b0h := 11330988124610) (b1l := 15098100156919) (b1h := 15277486444172) (mid := 11151601837357)
    (c0_0l := 10972215550105) (c0_0h := 11151601837357) (c0_1l := 15098100156919) (c0_1h := 15277486444172)
    (c1_0l := 11151601837357) (c1_0h := 11330988124610) (c1_1l := 15098100156919) (c1_1h := 15277486444172)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1883 h0 hvc
  · exact sound_S155 h1 hvc

private lemma node_1900 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (10972215550105) (11330988124610) (14918713869666) (15277486444172) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 10972215550105) (b0h := 11330988124610) (b1l := 14918713869666) (b1h := 15277486444172) (mid := 15098100156919)
    (c0_0l := 10972215550105) (c0_0h := 11330988124610) (c0_1l := 14918713869666) (c0_1h := 15098100156919)
    (c1_0l := 10972215550105) (c1_0h := 11330988124610) (c1_1l := 15098100156919) (c1_1h := 15277486444172)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1862 h0 hvc
  · exact node_1899 h1 hvc

private lemma node_1901 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (10972215550105) (11330988124610) (14559941295161) (15277486444172) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 10972215550105) (b0h := 11330988124610) (b1l := 14559941295161) (b1h := 15277486444172) (mid := 14918713869666)
    (c0_0l := 10972215550105) (c0_0h := 11330988124610) (c0_1l := 14559941295161) (c0_1h := 14918713869666)
    (c1_0l := 10972215550105) (c1_0h := 11330988124610) (c1_1l := 14918713869666) (c1_1h := 15277486444172)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S150 h0 hvc
  · exact node_1900 h1 hvc

private lemma node_1932 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (11330988124610) (11689760699116) (14559941295161) (14918713869666) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 11330988124610) (b0h := 11689760699116) (b1l := 14559941295161) (b1h := 14918713869666) (mid := 11510374411863)
    (c0_0l := 11330988124610) (c0_0h := 11510374411863) (c0_1l := 14559941295161) (c0_1h := 14918713869666)
    (c1_0l := 11510374411863) (c1_0h := 11689760699116) (c1_1l := 14559941295161) (c1_1h := 14918713869666)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S156 h0 hvc
  · exact sound_S157 h1 hvc

private lemma node_1958 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (11330988124610) (11689760699116) (14559941295161) (15277486444172) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 11330988124610) (b0h := 11689760699116) (b1l := 14559941295161) (b1h := 15277486444172) (mid := 14918713869666)
    (c0_0l := 11330988124610) (c0_0h := 11689760699116) (c0_1l := 14559941295161) (c0_1h := 14918713869666)
    (c1_0l := 11330988124610) (c1_0h := 11689760699116) (c1_1l := 14918713869666) (c1_1h := 15277486444172)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1932 h0 hvc
  · exact sound_S158 h1 hvc

private lemma node_1959 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (10972215550105) (11689760699116) (14559941295161) (15277486444172) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 10972215550105) (b0h := 11689760699116) (b1l := 14559941295161) (b1h := 15277486444172) (mid := 11330988124610)
    (c0_0l := 10972215550105) (c0_0h := 11330988124610) (c0_1l := 14559941295161) (c0_1h := 15277486444172)
    (c1_0l := 11330988124610) (c1_0h := 11689760699116) (c1_1l := 14559941295161) (c1_1h := 15277486444172)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1901 h0 hvc
  · exact node_1958 h1 hvc

theorem node_1960 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (10972215550105) (11689760699116) (13842396146150) (15277486444172) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 10972215550105) (b0h := 11689760699116) (b1l := 13842396146150) (b1h := 15277486444172) (mid := 14559941295161)
    (c0_0l := 10972215550105) (c0_0h := 11689760699116) (c0_1l := 13842396146150) (c0_1h := 14559941295161)
    (c1_0l := 10972215550105) (c1_0h := 11689760699116) (c1_1l := 14559941295161) (c1_1h := 15277486444172)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1840 h0 hvc
  · exact node_1959 h1 hvc

private lemma node_1995 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (11689760699116) (12048533273621) (14380555007908) (14559941295161) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 11689760699116) (b0h := 12048533273621) (b1l := 14380555007908) (b1h := 14559941295161) (mid := 11869146986368)
    (c0_0l := 11689760699116) (c0_0h := 11869146986368) (c0_1l := 14380555007908) (c0_1h := 14559941295161)
    (c1_0l := 11869146986368) (c1_0h := 12048533273621) (c1_1l := 14380555007908) (c1_1h := 14559941295161)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S161 h0 hvc
  · exact sound_S162 h1 hvc

private lemma node_1996 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (11689760699116) (12048533273621) (14201168720655) (14559941295161) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 11689760699116) (b0h := 12048533273621) (b1l := 14201168720655) (b1h := 14559941295161) (mid := 14380555007908)
    (c0_0l := 11689760699116) (c0_0h := 12048533273621) (c0_1l := 14201168720655) (c0_1h := 14380555007908)
    (c1_0l := 11689760699116) (c1_0h := 12048533273621) (c1_1l := 14380555007908) (c1_1h := 14559941295161)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S160 h0 hvc
  · exact node_1995 h1 hvc

theorem node_1997 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (11689760699116) (12048533273621) (13842396146150) (14559941295161) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 11689760699116) (b0h := 12048533273621) (b1l := 13842396146150) (b1h := 14559941295161) (mid := 14201168720655)
    (c0_0l := 11689760699116) (c0_0h := 12048533273621) (c0_1l := 13842396146150) (c0_1h := 14201168720655)
    (c1_0l := 11689760699116) (c1_0h := 12048533273621) (c1_1l := 14201168720655) (c1_1h := 14559941295161)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S159 h0 hvc
  · exact node_1996 h1 hvc

theorem node_2044 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12227919560874) (12407305848127) (14021782433402) (14201168720655) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12227919560874) (b0h := 12407305848127) (b1l := 14021782433402) (b1h := 14201168720655) (mid := 12317612704500)
    (c0_0l := 12227919560874) (c0_0h := 12317612704500) (c0_1l := 14021782433402) (c0_1h := 14201168720655)
    (c1_0l := 12317612704500) (c1_0h := 12407305848127) (c1_1l := 14021782433402) (c1_1h := 14201168720655)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S165 h0 hvc
  · exact sound_S166 h1 hvc

end Sphere.Work.M631
