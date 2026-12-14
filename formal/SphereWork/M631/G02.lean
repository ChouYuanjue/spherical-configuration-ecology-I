import SphereWork.M631.G01
import SphereWork.M631.S003
import SphereWork.M631.S004
import SphereWork.M631.S005
import SphereWork.M631.S050
import SphereWork.M631.S051
import SphereWork.M631.S052
import SphereWork.M631.S053
import SphereWork.M631.S054
import SphereWork.M631.S055
import SphereWork.M631.S056
import SphereWork.M631.S057
import SphereWork.M631.S058
import SphereWork.M631.S059
import SphereWork.M631.S060
import SphereWork.M631.S061
import SphereWork.M631.S062
import SphereWork.M631.S066
import SphereWork.M631.S067

namespace Sphere.Work.M631

open Sphere Sphere.Tasks

private lemma node_631 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13080004425324) (13124850997138) (13349083856204) (13393930428017) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 13080004425324) (b0h := 13124850997138) (b1l := 13349083856204) (b1h := 13393930428017) (mid := 13102427711231)
    (c0_0l := 13080004425324) (c0_0h := 13102427711231) (c0_1l := 13349083856204) (c0_1h := 13393930428017)
    (c1_0l := 13102427711231) (c1_0h := 13124850997138) (c1_1l := 13349083856204) (c1_1h := 13393930428017)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_609 h0 hvc
  · exact sound_S050 h1 hvc

private lemma node_632 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13080004425324) (13124850997138) (13304237284391) (13393930428017) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 13080004425324) (b0h := 13124850997138) (b1l := 13304237284391) (b1h := 13393930428017) (mid := 13349083856204)
    (c0_0l := 13080004425324) (c0_0h := 13124850997138) (c0_1l := 13304237284391) (c0_1h := 13349083856204)
    (c1_0l := 13080004425324) (c1_0h := 13124850997138) (c1_1l := 13349083856204) (c1_1h := 13393930428017)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_526 h0 hvc
  · exact node_631 h1 hvc

private lemma node_633 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13035157853511) (13124850997138) (13304237284391) (13393930428017) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 13035157853511) (b0h := 13124850997138) (b1l := 13304237284391) (b1h := 13393930428017) (mid := 13080004425324)
    (c0_0l := 13035157853511) (c0_0h := 13080004425324) (c0_1l := 13304237284391) (c0_1h := 13393930428017)
    (c1_0l := 13080004425324) (c1_0h := 13124850997138) (c1_1l := 13304237284391) (c1_1h := 13393930428017)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_469 h0 hvc
  · exact node_632 h1 hvc

private lemma node_684 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13040763674987) (13046369496464) (13405142070970) (13416353713923) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 13040763674987) (b0h := 13046369496464) (b1l := 13405142070970) (b1h := 13416353713923) (mid := 13410747892446)
    (c0_0l := 13040763674987) (c0_0h := 13046369496464) (c0_1l := 13405142070970) (c0_1h := 13410747892446)
    (c1_0l := 13040763674987) (c1_0h := 13046369496464) (c1_1l := 13410747892446) (c1_1h := 13416353713923)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S053 h0 hvc
  · exact sound_S054 h1 hvc

private lemma node_685 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13035157853511) (13046369496464) (13405142070970) (13416353713923) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 13035157853511) (b0h := 13046369496464) (b1l := 13405142070970) (b1h := 13416353713923) (mid := 13040763674987)
    (c0_0l := 13035157853511) (c0_0h := 13040763674987) (c0_1l := 13405142070970) (c0_1h := 13416353713923)
    (c1_0l := 13040763674987) (c1_0h := 13046369496464) (c1_1l := 13405142070970) (c1_1h := 13416353713923)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S052 h0 hvc
  · exact node_684 h1 hvc

private lemma node_686 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13035157853511) (13046369496464) (13393930428017) (13416353713923) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 13035157853511) (b0h := 13046369496464) (b1l := 13393930428017) (b1h := 13416353713923) (mid := 13405142070970)
    (c0_0l := 13035157853511) (c0_0h := 13046369496464) (c0_1l := 13393930428017) (c0_1h := 13405142070970)
    (c1_0l := 13035157853511) (c1_0h := 13046369496464) (c1_1l := 13405142070970) (c1_1h := 13416353713923)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S051 h0 hvc
  · exact node_685 h1 hvc

private lemma node_736 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13051975317940) (13057581139417) (13393930428017) (13405142070970) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 13051975317940) (b0h := 13057581139417) (b1l := 13393930428017) (b1h := 13405142070970) (mid := 13399536249493)
    (c0_0l := 13051975317940) (c0_0h := 13057581139417) (c0_1l := 13393930428017) (c0_1h := 13399536249493)
    (c1_0l := 13051975317940) (c1_0h := 13057581139417) (c1_1l := 13399536249493) (c1_1h := 13405142070970)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S056 h0 hvc
  · exact sound_S057 h1 hvc

private lemma node_737 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13046369496464) (13057581139417) (13393930428017) (13405142070970) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 13046369496464) (b0h := 13057581139417) (b1l := 13393930428017) (b1h := 13405142070970) (mid := 13051975317940)
    (c0_0l := 13046369496464) (c0_0h := 13051975317940) (c0_1l := 13393930428017) (c0_1h := 13405142070970)
    (c1_0l := 13051975317940) (c1_0h := 13057581139417) (c1_1l := 13393930428017) (c1_1h := 13405142070970)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S055 h0 hvc
  · exact node_736 h1 hvc

private lemma node_767 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13046369496464) (13057581139417) (13393930428017) (13416353713923) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 13046369496464) (b0h := 13057581139417) (b1l := 13393930428017) (b1h := 13416353713923) (mid := 13405142070970)
    (c0_0l := 13046369496464) (c0_0h := 13057581139417) (c0_1l := 13393930428017) (c0_1h := 13405142070970)
    (c1_0l := 13046369496464) (c1_0h := 13057581139417) (c1_1l := 13405142070970) (c1_1h := 13416353713923)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_737 h0 hvc
  · exact sound_S058 h1 hvc

private lemma node_768 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13035157853511) (13057581139417) (13393930428017) (13416353713923) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 13035157853511) (b0h := 13057581139417) (b1l := 13393930428017) (b1h := 13416353713923) (mid := 13046369496464)
    (c0_0l := 13035157853511) (c0_0h := 13046369496464) (c0_1l := 13393930428017) (c0_1h := 13416353713923)
    (c1_0l := 13046369496464) (c1_0h := 13057581139417) (c1_1l := 13393930428017) (c1_1h := 13416353713923)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_686 h0 hvc
  · exact node_767 h1 hvc

private lemma node_798 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13035157853511) (13057581139417) (13393930428017) (13438776999830) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 13035157853511) (b0h := 13057581139417) (b1l := 13393930428017) (b1h := 13438776999830) (mid := 13416353713923)
    (c0_0l := 13035157853511) (c0_0h := 13057581139417) (c0_1l := 13393930428017) (c0_1h := 13416353713923)
    (c1_0l := 13035157853511) (c1_0h := 13057581139417) (c1_1l := 13416353713923) (c1_1h := 13438776999830)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_768 h0 hvc
  · exact sound_S059 h1 hvc

private lemma node_826 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13035157853511) (13080004425324) (13393930428017) (13438776999830) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 13035157853511) (b0h := 13080004425324) (b1l := 13393930428017) (b1h := 13438776999830) (mid := 13057581139417)
    (c0_0l := 13035157853511) (c0_0h := 13057581139417) (c0_1l := 13393930428017) (c0_1h := 13438776999830)
    (c1_0l := 13057581139417) (c1_0h := 13080004425324) (c1_1l := 13393930428017) (c1_1h := 13438776999830)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_798 h0 hvc
  · exact sound_S060 h1 hvc

private lemma node_828 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13035157853511) (13080004425324) (13393930428017) (13483623571644) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 13035157853511) (b0h := 13080004425324) (b1l := 13393930428017) (b1h := 13483623571644) (mid := 13438776999830)
    (c0_0l := 13035157853511) (c0_0h := 13080004425324) (c0_1l := 13393930428017) (c0_1h := 13438776999830)
    (c1_0l := 13035157853511) (c1_0h := 13080004425324) (c1_1l := 13438776999830) (c1_1h := 13483623571644)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_826 h0 hvc
  · exact sound_S061 h1 hvc

private lemma node_830 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13035157853511) (13124850997138) (13393930428017) (13483623571644) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 13035157853511) (b0h := 13124850997138) (b1l := 13393930428017) (b1h := 13483623571644) (mid := 13080004425324)
    (c0_0l := 13035157853511) (c0_0h := 13080004425324) (c0_1l := 13393930428017) (c0_1h := 13483623571644)
    (c1_0l := 13080004425324) (c1_0h := 13124850997138) (c1_1l := 13393930428017) (c1_1h := 13483623571644)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_828 h0 hvc
  · exact sound_S062 h1 hvc

private lemma node_831 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13035157853511) (13124850997138) (13304237284391) (13483623571644) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 13035157853511) (b0h := 13124850997138) (b1l := 13304237284391) (b1h := 13483623571644) (mid := 13393930428017)
    (c0_0l := 13035157853511) (c0_0h := 13124850997138) (c0_1l := 13304237284391) (c0_1h := 13393930428017)
    (c1_0l := 13035157853511) (c1_0h := 13124850997138) (c1_1l := 13393930428017) (c1_1h := 13483623571644)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_633 h0 hvc
  · exact node_830 h1 hvc

private lemma node_832 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12945464709885) (13124850997138) (13304237284391) (13483623571644) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12945464709885) (b0h := 13124850997138) (b1l := 13304237284391) (b1h := 13483623571644) (mid := 13035157853511)
    (c0_0l := 12945464709885) (c0_0h := 13035157853511) (c0_1l := 13304237284391) (c0_1h := 13483623571644)
    (c1_0l := 13035157853511) (c1_0h := 13124850997138) (c1_1l := 13304237284391) (c1_1h := 13483623571644)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_388 h0 hvc
  · exact node_831 h1 hvc

private lemma node_833 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12945464709885) (13124850997138) (13124850997138) (13483623571644) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12945464709885) (b0h := 13124850997138) (b1l := 13124850997138) (b1h := 13483623571644) (mid := 13304237284391)
    (c0_0l := 12945464709885) (c0_0h := 13124850997138) (c0_1l := 13124850997138) (c0_1h := 13304237284391)
    (c1_0l := 12945464709885) (c1_0h := 13124850997138) (c1_1l := 13304237284391) (c1_1h := 13483623571644)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S005 h0 hvc
  · exact node_832 h1 hvc

private lemma node_834 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12766078422632) (13124850997138) (13124850997138) (13483623571644) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12766078422632) (b0h := 13124850997138) (b1l := 13124850997138) (b1h := 13483623571644) (mid := 12945464709885)
    (c0_0l := 12766078422632) (c0_0h := 12945464709885) (c0_1l := 13124850997138) (c0_1h := 13483623571644)
    (c1_0l := 12945464709885) (c1_0h := 13124850997138) (c1_1l := 13124850997138) (c1_1h := 13483623571644)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S004 h0 hvc
  · exact node_833 h1 hvc

theorem node_835 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12407305848127) (13124850997138) (13124850997138) (13483623571644) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12407305848127) (b0h := 13124850997138) (b1l := 13124850997138) (b1h := 13483623571644) (mid := 12766078422632)
    (c0_0l := 12407305848127) (c0_0h := 12766078422632) (c0_1l := 13124850997138) (c0_1h := 13483623571644)
    (c1_0l := 12766078422632) (c1_0h := 13124850997138) (c1_1l := 13124850997138) (c1_1h := 13483623571644)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S003 h0 hvc
  · exact node_834 h1 hvc

theorem node_883 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12586692135379) (12676385279005) (13752703002523) (13842396146150) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12586692135379) (b0h := 12676385279005) (b1l := 13752703002523) (b1h := 13842396146150) (mid := 13797549574336)
    (c0_0l := 12586692135379) (c0_0h := 12676385279005) (c0_1l := 13752703002523) (c0_1h := 13797549574336)
    (c1_0l := 12586692135379) (c1_0h := 12676385279005) (c1_1l := 13797549574336) (c1_1h := 13842396146150)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S066 h0 hvc
  · exact sound_S067 h1 hvc

end Sphere.Work.M631
