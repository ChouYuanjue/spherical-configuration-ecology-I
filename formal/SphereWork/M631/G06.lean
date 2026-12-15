import SphereWork.M631.G05
import SphereWork.M631.S119
import SphereWork.M631.S125
import SphereWork.M631.S126
import SphereWork.M631.S127
import SphereWork.M631.S128
import SphereWork.M631.S129
import SphereWork.M631.S130
import SphereWork.M631.S131
import SphereWork.M631.S132
import SphereWork.M631.S133
import SphereWork.M631.S134
import SphereWork.M631.S135
import SphereWork.M631.S136
import SphereWork.M631.S137
import SphereWork.M631.S138
import SphereWork.M631.S139
import SphereWork.M631.S140
import SphereWork.M631.S141
import SphereWork.M631.S142
import SphereWork.M631.S143

namespace Sphere.Work.M631

open Sphere Sphere.Tasks

private lemma node_1592 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13158485925997) (13169697568951) (13281813998484) (13304237284391) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 13158485925997) (b0h := 13169697568951) (b1l := 13281813998484) (b1h := 13304237284391) (mid := 13293025641437)
    (c0_0l := 13158485925997) (c0_0h := 13169697568951) (c0_1l := 13281813998484) (c0_1h := 13293025641437)
    (c1_0l := 13158485925997) (c1_0h := 13169697568951) (c1_1l := 13293025641437) (c1_1h := 13304237284391)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S128 h0 hvc
  · exact sound_S129 h1 hvc

private lemma node_1593 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13147274283044) (13169697568951) (13281813998484) (13304237284391) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 13147274283044) (b0h := 13169697568951) (b1l := 13281813998484) (b1h := 13304237284391) (mid := 13158485925997)
    (c0_0l := 13147274283044) (c0_0h := 13158485925997) (c0_1l := 13281813998484) (c0_1h := 13304237284391)
    (c1_0l := 13158485925997) (c1_0h := 13169697568951) (c1_1l := 13281813998484) (c1_1h := 13304237284391)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S127 h0 hvc
  · exact node_1592 h1 hvc

private lemma node_1594 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13124850997138) (13169697568951) (13281813998484) (13304237284391) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 13124850997138) (b0h := 13169697568951) (b1l := 13281813998484) (b1h := 13304237284391) (mid := 13147274283044)
    (c0_0l := 13124850997138) (c0_0h := 13147274283044) (c0_1l := 13281813998484) (c0_1h := 13304237284391)
    (c1_0l := 13147274283044) (c1_0h := 13169697568951) (c1_1l := 13281813998484) (c1_1h := 13304237284391)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S126 h0 hvc
  · exact node_1593 h1 hvc

private lemma node_1595 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13124850997138) (13169697568951) (13259390712577) (13304237284391) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 13124850997138) (b0h := 13169697568951) (b1l := 13259390712577) (b1h := 13304237284391) (mid := 13281813998484)
    (c0_0l := 13124850997138) (c0_0h := 13169697568951) (c0_1l := 13259390712577) (c0_1h := 13281813998484)
    (c1_0l := 13124850997138) (c1_0h := 13169697568951) (c1_1l := 13281813998484) (c1_1h := 13304237284391)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S125 h0 hvc
  · exact node_1594 h1 hvc

private lemma node_1641 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13169697568951) (13192120854857) (13270602355530) (13281813998484) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 13169697568951) (b0h := 13192120854857) (b1l := 13270602355530) (b1h := 13281813998484) (mid := 13180909211904)
    (c0_0l := 13169697568951) (c0_0h := 13180909211904) (c0_1l := 13270602355530) (c0_1h := 13281813998484)
    (c1_0l := 13180909211904) (c1_0h := 13192120854857) (c1_1l := 13270602355530) (c1_1h := 13281813998484)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S131 h0 hvc
  · exact sound_S132 h1 hvc

private lemma node_1642 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13169697568951) (13192120854857) (13259390712577) (13281813998484) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 13169697568951) (b0h := 13192120854857) (b1l := 13259390712577) (b1h := 13281813998484) (mid := 13270602355530)
    (c0_0l := 13169697568951) (c0_0h := 13192120854857) (c0_1l := 13259390712577) (c0_1h := 13270602355530)
    (c1_0l := 13169697568951) (c1_0h := 13192120854857) (c1_1l := 13270602355530) (c1_1h := 13281813998484)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S130 h0 hvc
  · exact node_1641 h1 hvc

private lemma node_1658 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13169697568951) (13214544140764) (13259390712577) (13281813998484) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 13169697568951) (b0h := 13214544140764) (b1l := 13259390712577) (b1h := 13281813998484) (mid := 13192120854857)
    (c0_0l := 13169697568951) (c0_0h := 13192120854857) (c0_1l := 13259390712577) (c0_1h := 13281813998484)
    (c1_0l := 13192120854857) (c1_0h := 13214544140764) (c1_1l := 13259390712577) (c1_1h := 13281813998484)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1642 h0 hvc
  · exact sound_S133 h1 hvc

private lemma node_1682 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13169697568951) (13214544140764) (13259390712577) (13304237284391) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 13169697568951) (b0h := 13214544140764) (b1l := 13259390712577) (b1h := 13304237284391) (mid := 13281813998484)
    (c0_0l := 13169697568951) (c0_0h := 13214544140764) (c0_1l := 13259390712577) (c0_1h := 13281813998484)
    (c1_0l := 13169697568951) (c1_0h := 13214544140764) (c1_1l := 13281813998484) (c1_1h := 13304237284391)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1658 h0 hvc
  · exact sound_S134 h1 hvc

private lemma node_1683 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13124850997138) (13214544140764) (13259390712577) (13304237284391) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 13124850997138) (b0h := 13214544140764) (b1l := 13259390712577) (b1h := 13304237284391) (mid := 13169697568951)
    (c0_0l := 13124850997138) (c0_0h := 13169697568951) (c0_1l := 13259390712577) (c0_1h := 13304237284391)
    (c1_0l := 13169697568951) (c1_0h := 13214544140764) (c1_1l := 13259390712577) (c1_1h := 13304237284391)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1595 h0 hvc
  · exact node_1682 h1 hvc

private lemma node_1684 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13124850997138) (13214544140764) (13214544140764) (13304237284391) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 13124850997138) (b0h := 13214544140764) (b1l := 13214544140764) (b1h := 13304237284391) (mid := 13259390712577)
    (c0_0l := 13124850997138) (c0_0h := 13214544140764) (c0_1l := 13214544140764) (c0_1h := 13259390712577)
    (c1_0l := 13124850997138) (c1_0h := 13214544140764) (c1_1l := 13259390712577) (c1_1h := 13304237284391)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1544 h0 hvc
  · exact node_1683 h1 hvc

private lemma node_1685 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13124850997138) (13214544140764) (13124850997138) (13304237284391) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 13124850997138) (b0h := 13214544140764) (b1l := 13124850997138) (b1h := 13304237284391) (mid := 13214544140764)
    (c0_0l := 13124850997138) (c0_0h := 13214544140764) (c0_1l := 13124850997138) (c0_1h := 13214544140764)
    (c1_0l := 13124850997138) (c1_0h := 13214544140764) (c1_1l := 13214544140764) (c1_1h := 13304237284391)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S119 h0 hvc
  · exact node_1684 h1 hvc

private lemma node_1719 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13124850997138) (13304237284391) (13124850997138) (13304237284391) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 13124850997138) (b0h := 13304237284391) (b1l := 13124850997138) (b1h := 13304237284391) (mid := 13214544140764)
    (c0_0l := 13124850997138) (c0_0h := 13214544140764) (c0_1l := 13124850997138) (c0_1h := 13304237284391)
    (c1_0l := 13214544140764) (c1_0h := 13304237284391) (c1_1l := 13214544140764) (c1_1h := 13304237284391)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1685 h0 hvc
  · exact sound_S135 h1 hvc

private lemma node_1752 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13124850997138) (13147274283044) (13304237284391) (13326660570297) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 13124850997138) (b0h := 13147274283044) (b1l := 13304237284391) (b1h := 13326660570297) (mid := 13136062640091)
    (c0_0l := 13124850997138) (c0_0h := 13136062640091) (c0_1l := 13304237284391) (c0_1h := 13326660570297)
    (c1_0l := 13136062640091) (c1_0h := 13147274283044) (c1_1l := 13304237284391) (c1_1h := 13326660570297)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S136 h0 hvc
  · exact sound_S137 h1 hvc

private lemma node_1772 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13124850997138) (13147274283044) (13304237284391) (13349083856204) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 13124850997138) (b0h := 13147274283044) (b1l := 13304237284391) (b1h := 13349083856204) (mid := 13326660570297)
    (c0_0l := 13124850997138) (c0_0h := 13147274283044) (c0_1l := 13304237284391) (c0_1h := 13326660570297)
    (c1_0l := 13124850997138) (c1_0h := 13147274283044) (c1_1l := 13326660570297) (c1_1h := 13349083856204)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1752 h0 hvc
  · exact sound_S138 h1 hvc

private lemma node_1790 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13124850997138) (13169697568951) (13304237284391) (13349083856204) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 13124850997138) (b0h := 13169697568951) (b1l := 13304237284391) (b1h := 13349083856204) (mid := 13147274283044)
    (c0_0l := 13124850997138) (c0_0h := 13147274283044) (c0_1l := 13304237284391) (c0_1h := 13349083856204)
    (c1_0l := 13147274283044) (c1_0h := 13169697568951) (c1_1l := 13304237284391) (c1_1h := 13349083856204)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1772 h0 hvc
  · exact sound_S139 h1 hvc

private lemma node_1792 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13124850997138) (13169697568951) (13304237284391) (13393930428017) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 13124850997138) (b0h := 13169697568951) (b1l := 13304237284391) (b1h := 13393930428017) (mid := 13349083856204)
    (c0_0l := 13124850997138) (c0_0h := 13169697568951) (c0_1l := 13304237284391) (c0_1h := 13349083856204)
    (c1_0l := 13124850997138) (c1_0h := 13169697568951) (c1_1l := 13349083856204) (c1_1h := 13393930428017)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1790 h0 hvc
  · exact sound_S140 h1 hvc

private lemma node_1796 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13124850997138) (13214544140764) (13304237284391) (13393930428017) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 13124850997138) (b0h := 13214544140764) (b1l := 13304237284391) (b1h := 13393930428017) (mid := 13169697568951)
    (c0_0l := 13124850997138) (c0_0h := 13169697568951) (c0_1l := 13304237284391) (c0_1h := 13393930428017)
    (c1_0l := 13169697568951) (c1_0h := 13214544140764) (c1_1l := 13304237284391) (c1_1h := 13393930428017)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1792 h0 hvc
  · exact sound_S141 h1 hvc

private lemma node_1798 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13124850997138) (13214544140764) (13304237284391) (13483623571644) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 13124850997138) (b0h := 13214544140764) (b1l := 13304237284391) (b1h := 13483623571644) (mid := 13393930428017)
    (c0_0l := 13124850997138) (c0_0h := 13214544140764) (c0_1l := 13304237284391) (c0_1h := 13393930428017)
    (c1_0l := 13124850997138) (c1_0h := 13214544140764) (c1_1l := 13393930428017) (c1_1h := 13483623571644)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1796 h0 hvc
  · exact sound_S142 h1 hvc

private lemma node_1800 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13124850997138) (13304237284391) (13304237284391) (13483623571644) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 13124850997138) (b0h := 13304237284391) (b1l := 13304237284391) (b1h := 13483623571644) (mid := 13214544140764)
    (c0_0l := 13124850997138) (c0_0h := 13214544140764) (c0_1l := 13304237284391) (c0_1h := 13483623571644)
    (c1_0l := 13214544140764) (c1_0h := 13304237284391) (c1_1l := 13304237284391) (c1_1h := 13483623571644)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1798 h0 hvc
  · exact sound_S143 h1 hvc

theorem node_1801 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13124850997138) (13304237284391) (13124850997138) (13483623571644) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 13124850997138) (b0h := 13304237284391) (b1l := 13124850997138) (b1h := 13483623571644) (mid := 13304237284391)
    (c0_0l := 13124850997138) (c0_0h := 13304237284391) (c0_1l := 13124850997138) (c0_1h := 13304237284391)
    (c1_0l := 13124850997138) (c1_0h := 13304237284391) (c1_1l := 13304237284391) (c1_1h := 13483623571644)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1719 h0 hvc
  · exact node_1800 h1 hvc

end Sphere.Work.M631
