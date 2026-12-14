import SphereWork.M631.G02
import SphereWork.M631.G03
import SphereWork.M631.G04
import SphereWork.M631.S002
import SphereWork.M631.S106
import SphereWork.M631.S107
import SphereWork.M631.S108
import SphereWork.M631.S109
import SphereWork.M631.S110
import SphereWork.M631.S111
import SphereWork.M631.S112
import SphereWork.M631.S113
import SphereWork.M631.S114
import SphereWork.M631.S115
import SphereWork.M631.S116
import SphereWork.M631.S117
import SphereWork.M631.S118
import SphereWork.M631.S120
import SphereWork.M631.S121
import SphereWork.M631.S122
import SphereWork.M631.S123
import SphereWork.M631.S124

namespace Sphere.Work.M631

open Sphere Sphere.Tasks

private lemma node_1403 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12945464709885) (12956676352838) (13494835214597) (13506046857550) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12945464709885) (b0h := 12956676352838) (b1l := 13494835214597) (b1h := 13506046857550) (mid := 12951070531361)
    (c0_0l := 12945464709885) (c0_0h := 12951070531361) (c0_1l := 13494835214597) (c0_1h := 13506046857550)
    (c1_0l := 12951070531361) (c1_0h := 12956676352838) (c1_1l := 13494835214597) (c1_1h := 13506046857550)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S107 h0 hvc
  · exact sound_S108 h1 hvc

private lemma node_1404 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12945464709885) (12956676352838) (13483623571644) (13506046857550) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12945464709885) (b0h := 12956676352838) (b1l := 13483623571644) (b1h := 13506046857550) (mid := 13494835214597)
    (c0_0l := 12945464709885) (c0_0h := 12956676352838) (c0_1l := 13483623571644) (c0_1h := 13494835214597)
    (c1_0l := 12945464709885) (c1_0h := 12956676352838) (c1_1l := 13494835214597) (c1_1h := 13506046857550)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S106 h0 hvc
  · exact node_1403 h1 hvc

private lemma node_1435 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12956676352838) (12967887995791) (13483623571644) (13494835214597) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12956676352838) (b0h := 12967887995791) (b1l := 13483623571644) (b1h := 13494835214597) (mid := 12962282174314)
    (c0_0l := 12956676352838) (c0_0h := 12962282174314) (c0_1l := 13483623571644) (c0_1h := 13494835214597)
    (c1_0l := 12962282174314) (c1_0h := 12967887995791) (c1_1l := 13483623571644) (c1_1h := 13494835214597)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S109 h0 hvc
  · exact sound_S110 h1 hvc

private lemma node_1449 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12956676352838) (12967887995791) (13483623571644) (13506046857550) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12956676352838) (b0h := 12967887995791) (b1l := 13483623571644) (b1h := 13506046857550) (mid := 13494835214597)
    (c0_0l := 12956676352838) (c0_0h := 12967887995791) (c0_1l := 13483623571644) (c0_1h := 13494835214597)
    (c1_0l := 12956676352838) (c1_0h := 12967887995791) (c1_1l := 13494835214597) (c1_1h := 13506046857550)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1435 h0 hvc
  · exact sound_S111 h1 hvc

private lemma node_1450 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12945464709885) (12967887995791) (13483623571644) (13506046857550) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12945464709885) (b0h := 12967887995791) (b1l := 13483623571644) (b1h := 13506046857550) (mid := 12956676352838)
    (c0_0l := 12945464709885) (c0_0h := 12956676352838) (c0_1l := 13483623571644) (c0_1h := 13506046857550)
    (c1_0l := 12956676352838) (c1_0h := 12967887995791) (c1_1l := 13483623571644) (c1_1h := 13506046857550)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1404 h0 hvc
  · exact node_1449 h1 hvc

private lemma node_1468 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12945464709885) (12967887995791) (13483623571644) (13528470143457) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12945464709885) (b0h := 12967887995791) (b1l := 13483623571644) (b1h := 13528470143457) (mid := 13506046857550)
    (c0_0l := 12945464709885) (c0_0h := 12967887995791) (c0_1l := 13483623571644) (c0_1h := 13506046857550)
    (c1_0l := 12945464709885) (c1_0h := 12967887995791) (c1_1l := 13506046857550) (c1_1h := 13528470143457)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1450 h0 hvc
  · exact sound_S112 h1 hvc

private lemma node_1488 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12945464709885) (12990311281698) (13483623571644) (13528470143457) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12945464709885) (b0h := 12990311281698) (b1l := 13483623571644) (b1h := 13528470143457) (mid := 12967887995791)
    (c0_0l := 12945464709885) (c0_0h := 12967887995791) (c0_1l := 13483623571644) (c0_1h := 13528470143457)
    (c1_0l := 12967887995791) (c1_0h := 12990311281698) (c1_1l := 13483623571644) (c1_1h := 13528470143457)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1468 h0 hvc
  · exact sound_S113 h1 hvc

private lemma node_1490 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12945464709885) (12990311281698) (13483623571644) (13573316715270) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12945464709885) (b0h := 12990311281698) (b1l := 13483623571644) (b1h := 13573316715270) (mid := 13528470143457)
    (c0_0l := 12945464709885) (c0_0h := 12990311281698) (c0_1l := 13483623571644) (c0_1h := 13528470143457)
    (c1_0l := 12945464709885) (c1_0h := 12990311281698) (c1_1l := 13528470143457) (c1_1h := 13573316715270)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1488 h0 hvc
  · exact sound_S114 h1 hvc

private lemma node_1492 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12945464709885) (13035157853511) (13483623571644) (13573316715270) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12945464709885) (b0h := 13035157853511) (b1l := 13483623571644) (b1h := 13573316715270) (mid := 12990311281698)
    (c0_0l := 12945464709885) (c0_0h := 12990311281698) (c0_1l := 13483623571644) (c0_1h := 13573316715270)
    (c1_0l := 12990311281698) (c1_0h := 13035157853511) (c1_1l := 13483623571644) (c1_1h := 13573316715270)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1490 h0 hvc
  · exact sound_S115 h1 hvc

private lemma node_1494 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12945464709885) (13035157853511) (13483623571644) (13663009858897) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12945464709885) (b0h := 13035157853511) (b1l := 13483623571644) (b1h := 13663009858897) (mid := 13573316715270)
    (c0_0l := 12945464709885) (c0_0h := 13035157853511) (c0_1l := 13483623571644) (c0_1h := 13573316715270)
    (c1_0l := 12945464709885) (c1_0h := 13035157853511) (c1_1l := 13573316715270) (c1_1h := 13663009858897)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1492 h0 hvc
  · exact sound_S116 h1 hvc

private lemma node_1496 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12945464709885) (13124850997138) (13483623571644) (13663009858897) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12945464709885) (b0h := 13124850997138) (b1l := 13483623571644) (b1h := 13663009858897) (mid := 13035157853511)
    (c0_0l := 12945464709885) (c0_0h := 13035157853511) (c0_1l := 13483623571644) (c0_1h := 13663009858897)
    (c1_0l := 13035157853511) (c1_0h := 13124850997138) (c1_1l := 13483623571644) (c1_1h := 13663009858897)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1494 h0 hvc
  · exact sound_S117 h1 hvc

private lemma node_1498 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12945464709885) (13124850997138) (13483623571644) (13842396146150) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12945464709885) (b0h := 13124850997138) (b1l := 13483623571644) (b1h := 13842396146150) (mid := 13663009858897)
    (c0_0l := 12945464709885) (c0_0h := 13124850997138) (c0_1l := 13483623571644) (c0_1h := 13663009858897)
    (c1_0l := 12945464709885) (c1_0h := 13124850997138) (c1_1l := 13663009858897) (c1_1h := 13842396146150)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1496 h0 hvc
  · exact sound_S118 h1 hvc

private lemma node_1499 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12766078422632) (13124850997138) (13483623571644) (13842396146150) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12766078422632) (b0h := 13124850997138) (b1l := 13483623571644) (b1h := 13842396146150) (mid := 12945464709885)
    (c0_0l := 12766078422632) (c0_0h := 12945464709885) (c0_1l := 13483623571644) (c0_1h := 13842396146150)
    (c1_0l := 12945464709885) (c1_0h := 13124850997138) (c1_1l := 13483623571644) (c1_1h := 13842396146150)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_1371 h0 hvc
  · exact node_1498 h1 hvc

private lemma node_1500 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12407305848127) (13124850997138) (13483623571644) (13842396146150) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12407305848127) (b0h := 13124850997138) (b1l := 13483623571644) (b1h := 13842396146150) (mid := 12766078422632)
    (c0_0l := 12407305848127) (c0_0h := 12766078422632) (c0_1l := 13483623571644) (c0_1h := 13842396146150)
    (c1_0l := 12766078422632) (c1_0h := 13124850997138) (c1_1l := 13483623571644) (c1_1h := 13842396146150)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_948 h0 hvc
  · exact node_1499 h1 hvc

private lemma node_1501 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12407305848127) (13124850997138) (13124850997138) (13842396146150) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12407305848127) (b0h := 13124850997138) (b1l := 13124850997138) (b1h := 13842396146150) (mid := 13483623571644)
    (c0_0l := 12407305848127) (c0_0h := 13124850997138) (c0_1l := 13124850997138) (c0_1h := 13483623571644)
    (c1_0l := 12407305848127) (c1_0h := 13124850997138) (c1_1l := 13483623571644) (c1_1h := 13842396146150)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_835 h0 hvc
  · exact node_1500 h1 hvc

theorem node_1502 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12407305848127) (13124850997138) (12407305848127) (13842396146150) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12407305848127) (b0h := 13124850997138) (b1l := 12407305848127) (b1h := 13842396146150) (mid := 13124850997138)
    (c0_0l := 12407305848127) (c0_0h := 13124850997138) (c0_1l := 12407305848127) (c0_1h := 13124850997138)
    (c1_0l := 12407305848127) (c1_0h := 13124850997138) (c1_1l := 13124850997138) (c1_1h := 13842396146150)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S002 h0 hvc
  · exact node_1501 h1 hvc

private lemma node_1541 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13192120854857) (13214544140764) (13236967426670) (13259390712577) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 13192120854857) (b0h := 13214544140764) (b1l := 13236967426670) (b1h := 13259390712577) (mid := 13203332497810)
    (c0_0l := 13192120854857) (c0_0h := 13203332497810) (c0_1l := 13236967426670) (c0_1h := 13259390712577)
    (c1_0l := 13203332497810) (c1_0h := 13214544140764) (c1_1l := 13236967426670) (c1_1h := 13259390712577)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S123 h0 hvc
  · exact sound_S124 h1 hvc

private lemma node_1542 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13192120854857) (13214544140764) (13214544140764) (13259390712577) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 13192120854857) (b0h := 13214544140764) (b1l := 13214544140764) (b1h := 13259390712577) (mid := 13236967426670)
    (c0_0l := 13192120854857) (c0_0h := 13214544140764) (c0_1l := 13214544140764) (c0_1h := 13236967426670)
    (c1_0l := 13192120854857) (c1_0h := 13214544140764) (c1_1l := 13236967426670) (c1_1h := 13259390712577)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S122 h0 hvc
  · exact node_1541 h1 hvc

private lemma node_1543 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13169697568951) (13214544140764) (13214544140764) (13259390712577) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 13169697568951) (b0h := 13214544140764) (b1l := 13214544140764) (b1h := 13259390712577) (mid := 13192120854857)
    (c0_0l := 13169697568951) (c0_0h := 13192120854857) (c0_1l := 13214544140764) (c0_1h := 13259390712577)
    (c1_0l := 13192120854857) (c1_0h := 13214544140764) (c1_1l := 13214544140764) (c1_1h := 13259390712577)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S121 h0 hvc
  · exact node_1542 h1 hvc

theorem node_1544 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13124850997138) (13214544140764) (13214544140764) (13259390712577) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 13124850997138) (b0h := 13214544140764) (b1l := 13214544140764) (b1h := 13259390712577) (mid := 13169697568951)
    (c0_0l := 13124850997138) (c0_0h := 13169697568951) (c0_1l := 13214544140764) (c0_1h := 13259390712577)
    (c1_0l := 13169697568951) (c1_0h := 13214544140764) (c1_1l := 13214544140764) (c1_1h := 13259390712577)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S120 h0 hvc
  · exact node_1543 h1 hvc

end Sphere.Work.M631
