import SphereWork.M631.S007
import SphereWork.M631.S008
import SphereWork.M631.S009
import SphereWork.M631.S010
import SphereWork.M631.S011
import SphereWork.M631.S012
import SphereWork.M631.S013
import SphereWork.M631.S014
import SphereWork.M631.S015
import SphereWork.M631.S016
import SphereWork.M631.S017
import SphereWork.M631.S018
import SphereWork.M631.S019
import SphereWork.M631.S020
import SphereWork.M631.S021
import SphereWork.M631.S022
import SphereWork.M631.S023
import SphereWork.M631.S024
import SphereWork.M631.S025
import SphereWork.M631.S026
import SphereWork.M631.S027
import SphereWork.M631.S028
import SphereWork.M631.S029

namespace Sphere.Work.M631

open Sphere Sphere.Tasks

private lemma node_99 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13012734567604) (13023946210557) (13427565356876) (13438776999830) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 13012734567604) (b0h := 13023946210557) (b1l := 13427565356876) (b1h := 13438776999830) (mid := 13433171178353)
    (c0_0l := 13012734567604) (c0_0h := 13023946210557) (c0_1l := 13427565356876) (c0_1h := 13433171178353)
    (c1_0l := 13012734567604) (c1_0h := 13023946210557) (c1_1l := 13433171178353) (c1_1h := 13438776999830)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S011 h0 hvc
  · exact sound_S012 h1 hvc

private lemma node_100 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13012734567604) (13023946210557) (13416353713923) (13438776999830) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 13012734567604) (b0h := 13023946210557) (b1l := 13416353713923) (b1h := 13438776999830) (mid := 13427565356876)
    (c0_0l := 13012734567604) (c0_0h := 13023946210557) (c0_1l := 13416353713923) (c0_1h := 13427565356876)
    (c1_0l := 13012734567604) (c1_0h := 13023946210557) (c1_1l := 13427565356876) (c1_1h := 13438776999830)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S010 h0 hvc
  · exact node_99 h1 hvc

private lemma node_141 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13023946210557) (13035157853511) (13416353713923) (13427565356876) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 13023946210557) (b0h := 13035157853511) (b1l := 13416353713923) (b1h := 13427565356876) (mid := 13029552032034)
    (c0_0l := 13023946210557) (c0_0h := 13029552032034) (c0_1l := 13416353713923) (c0_1h := 13427565356876)
    (c1_0l := 13029552032034) (c1_0h := 13035157853511) (c1_1l := 13416353713923) (c1_1h := 13427565356876)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S013 h0 hvc
  · exact sound_S014 h1 hvc

private lemma node_163 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13023946210557) (13035157853511) (13416353713923) (13438776999830) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 13023946210557) (b0h := 13035157853511) (b1l := 13416353713923) (b1h := 13438776999830) (mid := 13427565356876)
    (c0_0l := 13023946210557) (c0_0h := 13035157853511) (c0_1l := 13416353713923) (c0_1h := 13427565356876)
    (c1_0l := 13023946210557) (c1_0h := 13035157853511) (c1_1l := 13427565356876) (c1_1h := 13438776999830)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_141 h0 hvc
  · exact sound_S015 h1 hvc

private lemma node_164 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13012734567604) (13035157853511) (13416353713923) (13438776999830) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 13012734567604) (b0h := 13035157853511) (b1l := 13416353713923) (b1h := 13438776999830) (mid := 13023946210557)
    (c0_0l := 13012734567604) (c0_0h := 13023946210557) (c0_1l := 13416353713923) (c0_1h := 13438776999830)
    (c1_0l := 13023946210557) (c1_0h := 13035157853511) (c1_1l := 13416353713923) (c1_1h := 13438776999830)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_100 h0 hvc
  · exact node_163 h1 hvc

private lemma node_165 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13012734567604) (13035157853511) (13393930428017) (13438776999830) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 13012734567604) (b0h := 13035157853511) (b1l := 13393930428017) (b1h := 13438776999830) (mid := 13416353713923)
    (c0_0l := 13012734567604) (c0_0h := 13035157853511) (c0_1l := 13393930428017) (c0_1h := 13416353713923)
    (c1_0l := 13012734567604) (c1_0h := 13035157853511) (c1_1l := 13416353713923) (c1_1h := 13438776999830)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S009 h0 hvc
  · exact node_164 h1 hvc

private lemma node_166 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12990311281698) (13035157853511) (13393930428017) (13438776999830) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12990311281698) (b0h := 13035157853511) (b1l := 13393930428017) (b1h := 13438776999830) (mid := 13012734567604)
    (c0_0l := 12990311281698) (c0_0h := 13012734567604) (c0_1l := 13393930428017) (c0_1h := 13438776999830)
    (c1_0l := 13012734567604) (c1_0h := 13035157853511) (c1_1l := 13393930428017) (c1_1h := 13438776999830)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S008 h0 hvc
  · exact node_165 h1 hvc

theorem node_167 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12945464709885) (13035157853511) (13393930428017) (13438776999830) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12945464709885) (b0h := 13035157853511) (b1l := 13393930428017) (b1h := 13438776999830) (mid := 12990311281698)
    (c0_0l := 12945464709885) (c0_0h := 12990311281698) (c0_1l := 13393930428017) (c0_1h := 13438776999830)
    (c1_0l := 12990311281698) (c1_0h := 13035157853511) (c1_1l := 13393930428017) (c1_1h := 13438776999830)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S007 h0 hvc
  · exact node_166 h1 hvc

private lemma node_203 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12967887995791) (12979099638744) (13472411928690) (13483623571644) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12967887995791) (b0h := 12979099638744) (b1l := 13472411928690) (b1h := 13483623571644) (mid := 13478017750167)
    (c0_0l := 12967887995791) (c0_0h := 12979099638744) (c0_1l := 13472411928690) (c0_1h := 13478017750167)
    (c1_0l := 12967887995791) (c1_0h := 12979099638744) (c1_1l := 13478017750167) (c1_1h := 13483623571644)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S019 h0 hvc
  · exact sound_S020 h1 hvc

private lemma node_204 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12967887995791) (12979099638744) (13461200285737) (13483623571644) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12967887995791) (b0h := 12979099638744) (b1l := 13461200285737) (b1h := 13483623571644) (mid := 13472411928690)
    (c0_0l := 12967887995791) (c0_0h := 12979099638744) (c0_1l := 13461200285737) (c0_1h := 13472411928690)
    (c1_0l := 12967887995791) (c1_0h := 12979099638744) (c1_1l := 13472411928690) (c1_1h := 13483623571644)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S018 h0 hvc
  · exact node_203 h1 hvc

private lemma node_237 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12979099638744) (12990311281698) (13461200285737) (13472411928690) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12979099638744) (b0h := 12990311281698) (b1l := 13461200285737) (b1h := 13472411928690) (mid := 12984705460221)
    (c0_0l := 12979099638744) (c0_0h := 12984705460221) (c0_1l := 13461200285737) (c0_1h := 13472411928690)
    (c1_0l := 12984705460221) (c1_0h := 12990311281698) (c1_1l := 13461200285737) (c1_1h := 13472411928690)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S021 h0 hvc
  · exact sound_S022 h1 hvc

private lemma node_251 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12979099638744) (12990311281698) (13461200285737) (13483623571644) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12979099638744) (b0h := 12990311281698) (b1l := 13461200285737) (b1h := 13483623571644) (mid := 13472411928690)
    (c0_0l := 12979099638744) (c0_0h := 12990311281698) (c0_1l := 13461200285737) (c0_1h := 13472411928690)
    (c1_0l := 12979099638744) (c1_0h := 12990311281698) (c1_1l := 13472411928690) (c1_1h := 13483623571644)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_237 h0 hvc
  · exact sound_S023 h1 hvc

private lemma node_252 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12967887995791) (12990311281698) (13461200285737) (13483623571644) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12967887995791) (b0h := 12990311281698) (b1l := 13461200285737) (b1h := 13483623571644) (mid := 12979099638744)
    (c0_0l := 12967887995791) (c0_0h := 12979099638744) (c0_1l := 13461200285737) (c0_1h := 13483623571644)
    (c1_0l := 12979099638744) (c1_0h := 12990311281698) (c1_1l := 13461200285737) (c1_1h := 13483623571644)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_204 h0 hvc
  · exact node_251 h1 hvc

private lemma node_253 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12945464709885) (12990311281698) (13461200285737) (13483623571644) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12945464709885) (b0h := 12990311281698) (b1l := 13461200285737) (b1h := 13483623571644) (mid := 12967887995791)
    (c0_0l := 12945464709885) (c0_0h := 12967887995791) (c0_1l := 13461200285737) (c0_1h := 13483623571644)
    (c1_0l := 12967887995791) (c1_0h := 12990311281698) (c1_1l := 13461200285737) (c1_1h := 13483623571644)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S017 h0 hvc
  · exact node_252 h1 hvc

theorem node_254 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12945464709885) (12990311281698) (13438776999830) (13483623571644) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12945464709885) (b0h := 12990311281698) (b1l := 13438776999830) (b1h := 13483623571644) (mid := 13461200285737)
    (c0_0l := 12945464709885) (c0_0h := 12990311281698) (c0_1l := 13438776999830) (c0_1h := 13461200285737)
    (c1_0l := 12945464709885) (c1_0h := 12990311281698) (c1_1l := 13461200285737) (c1_1h := 13483623571644)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S016 h0 hvc
  · exact node_253 h1 hvc

private lemma node_288 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (13001522924651) (13012734567604) (13438776999830) (13449988642783) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 13001522924651) (b0h := 13012734567604) (b1l := 13438776999830) (b1h := 13449988642783) (mid := 13007128746127)
    (c0_0l := 13001522924651) (c0_0h := 13007128746127) (c0_1l := 13438776999830) (c0_1h := 13449988642783)
    (c1_0l := 13007128746127) (c1_0h := 13012734567604) (c1_1l := 13438776999830) (c1_1h := 13449988642783)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S025 h0 hvc
  · exact sound_S026 h1 hvc

private lemma node_289 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12990311281698) (13012734567604) (13438776999830) (13449988642783) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12990311281698) (b0h := 13012734567604) (b1l := 13438776999830) (b1h := 13449988642783) (mid := 13001522924651)
    (c0_0l := 12990311281698) (c0_0h := 13001522924651) (c0_1l := 13438776999830) (c0_1h := 13449988642783)
    (c1_0l := 13001522924651) (c1_0h := 13012734567604) (c1_1l := 13438776999830) (c1_1h := 13449988642783)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S024 h0 hvc
  · exact node_288 h1 hvc

private lemma node_322 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12990311281698) (13001522924651) (13449988642783) (13461200285737) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12990311281698) (b0h := 13001522924651) (b1l := 13449988642783) (b1h := 13461200285737) (mid := 13455594464260)
    (c0_0l := 12990311281698) (c0_0h := 13001522924651) (c0_1l := 13449988642783) (c0_1h := 13455594464260)
    (c1_0l := 12990311281698) (c1_0h := 13001522924651) (c1_1l := 13455594464260) (c1_1h := 13461200285737)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact sound_S027 h0 hvc
  · exact sound_S028 h1 hvc

private lemma node_338 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12990311281698) (13012734567604) (13449988642783) (13461200285737) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 0) (b0l := 12990311281698) (b0h := 13012734567604) (b1l := 13449988642783) (b1h := 13461200285737) (mid := 13001522924651)
    (c0_0l := 12990311281698) (c0_0h := 13001522924651) (c0_1l := 13449988642783) (c0_1h := 13461200285737)
    (c1_0l := 13001522924651) (c1_0h := 13012734567604) (c1_1l := 13449988642783) (c1_1h := 13461200285737)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_322 h0 hvc
  · exact sound_S029 h1 hvc

theorem node_339 {b0 b1 : ℝ} {φ : Fin 5 → ℝ}
    (hin : InBox (12990311281698) (13012734567604) (13438776999830) (13461200285737) b0 b1) (hvc : ValidMirrorConfig 1 b0 b1 φ) :
    sevenBudget < orbitEnergy 1 b0 b1 φ := by
  have hs := split_box_mem (ax := 1) (b0l := 12990311281698) (b0h := 13012734567604) (b1l := 13438776999830) (b1h := 13461200285737) (mid := 13449988642783)
    (c0_0l := 12990311281698) (c0_0h := 13012734567604) (c0_1l := 13438776999830) (c0_1h := 13449988642783)
    (c1_0l := 12990311281698) (c1_0h := 13012734567604) (c1_1l := 13449988642783) (c1_1h := 13461200285737)
    (by decide) (by decide) hin
  rcases hs with h0 | h1
  · exact node_289 h0 hvc
  · exact node_338 h1 hvc

end Sphere.Work.M631
