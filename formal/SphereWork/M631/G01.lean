import SphereWork.M631.G00
import SphereWork.M631.S006
import SphereWork.M631.S030
import SphereWork.M631.S031
import SphereWork.M631.S032
import SphereWork.M631.S033
import SphereWork.M631.S034
import SphereWork.M631.S035
import SphereWork.M631.S036
import SphereWork.M631.S037
import SphereWork.M631.S038
import SphereWork.M631.S039
import SphereWork.M631.S040
import SphereWork.M631.S041
import SphereWork.M631.S042
import SphereWork.M631.S043
import SphereWork.M631.S044
import SphereWork.M631.S045
import SphereWork.M631.S046
import SphereWork.M631.S047
import SphereWork.M631.S048
import SphereWork.M631.S049

namespace Sphere.Work.M631

open Sphere Sphere.Tasks

private lemma node_363 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12990311281698) (13035157853511) (13438776999830) (13461200285737) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12990311281698) (b0h := 13035157853511) (b1l := 13438776999830) (b1h := 13461200285737) (mid := 13012734567604)
    (c0_0l := 12990311281698) (c0_0h := 13012734567604) (c0_1l := 13438776999830) (c0_1h := 13461200285737)
    (c1_0l := 13012734567604) (c1_0h := 13035157853511) (c1_1l := 13438776999830) (c1_1h := 13461200285737)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_339 h0 hvc
  · exact sound_S030 h1 hvc

private lemma node_385 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12990311281698) (13035157853511) (13438776999830) (13483623571644) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12990311281698) (b0h := 13035157853511) (b1l := 13438776999830) (b1h := 13483623571644) (mid := 13461200285737)
    (c0_0l := 12990311281698) (c0_0h := 13035157853511) (c0_1l := 13438776999830) (c0_1h := 13461200285737)
    (c1_0l := 12990311281698) (c1_0h := 13035157853511) (c1_1l := 13461200285737) (c1_1h := 13483623571644)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_363 h0 hvc
  · exact sound_S031 h1 hvc

private lemma node_386 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12945464709885) (13035157853511) (13438776999830) (13483623571644) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12945464709885) (b0h := 13035157853511) (b1l := 13438776999830) (b1h := 13483623571644) (mid := 12990311281698)
    (c0_0l := 12945464709885) (c0_0h := 12990311281698) (c0_1l := 13438776999830) (c0_1h := 13483623571644)
    (c1_0l := 12990311281698) (c1_0h := 13035157853511) (c1_1l := 13438776999830) (c1_1h := 13483623571644)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_254 h0 hvc
  · exact node_385 h1 hvc

private lemma node_387 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12945464709885) (13035157853511) (13393930428017) (13483623571644) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12945464709885) (b0h := 13035157853511) (b1l := 13393930428017) (b1h := 13483623571644) (mid := 13438776999830)
    (c0_0l := 12945464709885) (c0_0h := 13035157853511) (c0_1l := 13393930428017) (c0_1h := 13438776999830)
    (c1_0l := 12945464709885) (c1_0h := 13035157853511) (c1_1l := 13438776999830) (c1_1h := 13483623571644)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_167 h0 hvc
  · exact node_386 h1 hvc

theorem node_388 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12945464709885) (13035157853511) (13304237284391) (13483623571644) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12945464709885) (b0h := 13035157853511) (b1l := 13304237284391) (b1h := 13483623571644) (mid := 13393930428017)
    (c0_0l := 12945464709885) (c0_0h := 13035157853511) (c0_1l := 13304237284391) (c0_1h := 13393930428017)
    (c1_0l := 12945464709885) (c1_0h := 13035157853511) (c1_1l := 13393930428017) (c1_1h := 13483623571644)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S006 h0 hvc
  · exact node_387 h1 hvc

private lemma node_422 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13057581139417) (13068792782370) (13388324606540) (13393930428017) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 13057581139417) (b0h := 13068792782370) (b1l := 13388324606540) (b1h := 13393930428017) (mid := 13063186960893)
    (c0_0l := 13057581139417) (c0_0h := 13063186960893) (c0_1l := 13388324606540) (c0_1h := 13393930428017)
    (c1_0l := 13063186960893) (c1_0h := 13068792782370) (c1_1l := 13388324606540) (c1_1h := 13393930428017)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S037 h0 hvc
  · exact sound_S038 h1 hvc

private lemma node_423 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13057581139417) (13068792782370) (13382718785063) (13393930428017) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 13057581139417) (b0h := 13068792782370) (b1l := 13382718785063) (b1h := 13393930428017) (mid := 13388324606540)
    (c0_0l := 13057581139417) (c0_0h := 13068792782370) (c0_1l := 13382718785063) (c0_1h := 13388324606540)
    (c1_0l := 13057581139417) (c1_0h := 13068792782370) (c1_1l := 13388324606540) (c1_1h := 13393930428017)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S036 h0 hvc
  · exact node_422 h1 hvc

private lemma node_424 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13057581139417) (13068792782370) (13371507142110) (13393930428017) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 13057581139417) (b0h := 13068792782370) (b1l := 13371507142110) (b1h := 13393930428017) (mid := 13382718785063)
    (c0_0l := 13057581139417) (c0_0h := 13068792782370) (c0_1l := 13371507142110) (c0_1h := 13382718785063)
    (c1_0l := 13057581139417) (c1_0h := 13068792782370) (c1_1l := 13382718785063) (c1_1h := 13393930428017)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S035 h0 hvc
  · exact node_423 h1 hvc

private lemma node_465 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13068792782370) (13080004425324) (13371507142110) (13393930428017) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 13068792782370) (b0h := 13080004425324) (b1l := 13371507142110) (b1h := 13393930428017) (mid := 13382718785063)
    (c0_0l := 13068792782370) (c0_0h := 13080004425324) (c0_1l := 13371507142110) (c0_1h := 13382718785063)
    (c1_0l := 13068792782370) (c1_0h := 13080004425324) (c1_1l := 13382718785063) (c1_1h := 13393930428017)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S039 h0 hvc
  · exact sound_S040 h1 hvc

private lemma node_466 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13057581139417) (13080004425324) (13371507142110) (13393930428017) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 13057581139417) (b0h := 13080004425324) (b1l := 13371507142110) (b1h := 13393930428017) (mid := 13068792782370)
    (c0_0l := 13057581139417) (c0_0h := 13068792782370) (c0_1l := 13371507142110) (c0_1h := 13393930428017)
    (c1_0l := 13068792782370) (c1_0h := 13080004425324) (c1_1l := 13371507142110) (c1_1h := 13393930428017)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_424 h0 hvc
  · exact node_465 h1 hvc

private lemma node_467 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13057581139417) (13080004425324) (13349083856204) (13393930428017) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 13057581139417) (b0h := 13080004425324) (b1l := 13349083856204) (b1h := 13393930428017) (mid := 13371507142110)
    (c0_0l := 13057581139417) (c0_0h := 13080004425324) (c0_1l := 13349083856204) (c0_1h := 13371507142110)
    (c1_0l := 13057581139417) (c1_0h := 13080004425324) (c1_1l := 13371507142110) (c1_1h := 13393930428017)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S034 h0 hvc
  · exact node_466 h1 hvc

private lemma node_468 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13035157853511) (13080004425324) (13349083856204) (13393930428017) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 13035157853511) (b0h := 13080004425324) (b1l := 13349083856204) (b1h := 13393930428017) (mid := 13057581139417)
    (c0_0l := 13035157853511) (c0_0h := 13057581139417) (c0_1l := 13349083856204) (c0_1h := 13393930428017)
    (c1_0l := 13057581139417) (c1_0h := 13080004425324) (c1_1l := 13349083856204) (c1_1h := 13393930428017)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S033 h0 hvc
  · exact node_467 h1 hvc

theorem node_469 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13035157853511) (13080004425324) (13304237284391) (13393930428017) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 13035157853511) (b0h := 13080004425324) (b1l := 13304237284391) (b1h := 13393930428017) (mid := 13349083856204)
    (c0_0l := 13035157853511) (c0_0h := 13080004425324) (c0_1l := 13304237284391) (c0_1h := 13349083856204)
    (c1_0l := 13035157853511) (c1_0h := 13080004425324) (c1_1l := 13349083856204) (c1_1h := 13393930428017)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S032 h0 hvc
  · exact node_468 h1 hvc

private lemma node_523 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13113639354184) (13124850997138) (13326660570297) (13349083856204) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 13113639354184) (b0h := 13124850997138) (b1l := 13326660570297) (b1h := 13349083856204) (mid := 13337872213250)
    (c0_0l := 13113639354184) (c0_0h := 13124850997138) (c0_1l := 13326660570297) (c0_1h := 13337872213250)
    (c1_0l := 13113639354184) (c1_0h := 13124850997138) (c1_1l := 13337872213250) (c1_1h := 13349083856204)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S044 h0 hvc
  · exact sound_S045 h1 hvc

private lemma node_524 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13102427711231) (13124850997138) (13326660570297) (13349083856204) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 13102427711231) (b0h := 13124850997138) (b1l := 13326660570297) (b1h := 13349083856204) (mid := 13113639354184)
    (c0_0l := 13102427711231) (c0_0h := 13113639354184) (c0_1l := 13326660570297) (c0_1h := 13349083856204)
    (c1_0l := 13113639354184) (c1_0h := 13124850997138) (c1_1l := 13326660570297) (c1_1h := 13349083856204)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S043 h0 hvc
  · exact node_523 h1 hvc

private lemma node_525 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13102427711231) (13124850997138) (13304237284391) (13349083856204) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 13102427711231) (b0h := 13124850997138) (b1l := 13304237284391) (b1h := 13349083856204) (mid := 13326660570297)
    (c0_0l := 13102427711231) (c0_0h := 13124850997138) (c0_1l := 13304237284391) (c0_1h := 13326660570297)
    (c1_0l := 13102427711231) (c1_0h := 13124850997138) (c1_1l := 13326660570297) (c1_1h := 13349083856204)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S042 h0 hvc
  · exact node_524 h1 hvc

theorem node_526 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13080004425324) (13124850997138) (13304237284391) (13349083856204) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 13080004425324) (b0h := 13124850997138) (b1l := 13304237284391) (b1h := 13349083856204) (mid := 13102427711231)
    (c0_0l := 13080004425324) (c0_0h := 13102427711231) (c0_1l := 13304237284391) (c0_1h := 13349083856204)
    (c1_0l := 13102427711231) (c1_0h := 13124850997138) (c1_1l := 13304237284391) (c1_1h := 13349083856204)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S041 h0 hvc
  · exact node_525 h1 hvc

private lemma node_584 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13091216068277) (13102427711231) (13349083856204) (13371507142110) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 13091216068277) (b0h := 13102427711231) (b1l := 13349083856204) (b1h := 13371507142110) (mid := 13360295499157)
    (c0_0l := 13091216068277) (c0_0h := 13102427711231) (c0_1l := 13349083856204) (c0_1h := 13360295499157)
    (c1_0l := 13091216068277) (c1_0h := 13102427711231) (c1_1l := 13360295499157) (c1_1h := 13371507142110)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S047 h0 hvc
  · exact sound_S048 h1 hvc

private lemma node_585 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13080004425324) (13102427711231) (13349083856204) (13371507142110) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 13080004425324) (b0h := 13102427711231) (b1l := 13349083856204) (b1h := 13371507142110) (mid := 13091216068277)
    (c0_0l := 13080004425324) (c0_0h := 13091216068277) (c0_1l := 13349083856204) (c0_1h := 13371507142110)
    (c1_0l := 13091216068277) (c1_0h := 13102427711231) (c1_1l := 13349083856204) (c1_1h := 13371507142110)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S046 h0 hvc
  · exact node_584 h1 hvc

theorem node_609 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13080004425324) (13102427711231) (13349083856204) (13393930428017) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 13080004425324) (b0h := 13102427711231) (b1l := 13349083856204) (b1h := 13393930428017) (mid := 13371507142110)
    (c0_0l := 13080004425324) (c0_0h := 13102427711231) (c0_1l := 13349083856204) (c0_1h := 13371507142110)
    (c1_0l := 13080004425324) (c1_0h := 13102427711231) (c1_1l := 13371507142110) (c1_1h := 13393930428017)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_585 h0 hvc
  · exact sound_S049 h1 hvc

end Sphere.Work.M631
