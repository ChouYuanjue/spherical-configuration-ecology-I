import SphereWork.M703.S00
import SphereWork.M703.S01
import SphereWork.M703.S02
import SphereWork.M703.S03
import SphereWork.M703.S04
import SphereWork.M703.S05
import SphereWork.M703.S06
import SphereWork.M703.S07
import SphereWork.M703.S08
import SphereWork.M703.S09
import SphereWork.M703.S10
import SphereWork.M703.S11
import SphereWork.M703.S12
import SphereWork.M703.S13
import SphereWork.M703.S14
import SphereWork.M703.S15
import SphereWork.M703.S16
import SphereWork.M703.S17
import SphereWork.M703.S18
import SphereWork.M703.S19
import SphereWork.M703.S20
import SphereWork.M703.S21
import SphereWork.M703.S22
import SphereWork.M703.S23
import SphereWork.M703.S24
import SphereWork.M703.S25
import SphereWork.M703.S26
import SphereWork.M703.S27
import SphereWork.M703.S28
import SphereWork.M703.S29
import SphereWork.M703.S30
import SphereWork.M703.S31
import SphereWork.M703.S32
import SphereWork.M703.S33
import SphereWork.M703.S34
import SphereWork.M703.S35
import SphereWork.M703.S36
import SphereWork.M703.S37
import SphereWork.M703.S38
import SphereWork.M703.S39
import SphereWork.M703.S40
import SphereWork.M703.S41
import SphereWork.M703.S42
import SphereWork.M703.S43
import SphereWork.M703.S44
import SphereWork.M703.S45
import SphereWork.M703.S46
import SphereWork.M703.S47
import SphereWork.M703.S48
import SphereWork.M703.S49
import SphereWork.M703.S50
import SphereWork.M703.S51
import SphereWork.M703.S52
import SphereWork.M703.S53
import SphereWork.M703.S54
import SphereWork.M703.S55
import SphereWork.M703.S56
import SphereWork.M703.S57
import SphereWork.M703.S58
import SphereWork.M703.S59
import SphereWork.M703.S60
import SphereWork.M703.S61
import SphereWork.M703.S62
import SphereWork.M703.S63
import SphereWork.M703.S64
import SphereWork.M703.S65
import SphereWork.M703.S66
import SphereWork.M703.S67
import SphereWork.M703.S68
import SphereWork.M703.S69
import SphereWork.M703.S70
import SphereWork.M703.S71
import SphereWork.M703.S72
import SphereWork.M703.S73
import SphereWork.M703.S74
import SphereWork.M703.S75
import SphereWork.M703.S76
import SphereWork.M703.S77

namespace Sphere.Work.M703

open Sphere.Tasks

abbrev Goal (x : Fin 4 → ℝ) : Prop :=
  let X := signedHeights (x 0) (x 1) (x 2) (x 3)
  ∃ v ∈ heightTable,
    48 * (v - 1 / 3) ^ 2 ≤ moment X 1 + 4 + (moment X 2 - 20 / 3) ∧
    ∀ k : ℕ, 4 ≤ k → shiftSum (antiprism v) k < shiftSum X k

private lemma shard_00 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨0, 1924145349⟩, ⟨0, 3848290698⟩, ⟨0, 3848290698⟩, ⟨0, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S00.box) S00.ok hx hdom

private lemma shard_01 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨1924145349, 3848290698⟩, ⟨0, 3848290698⟩, ⟨0, 3848290698⟩, ⟨0, 1924145349⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S01.box) S01.ok hx hdom

private lemma shard_02 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨1924145349, 2886218023⟩, ⟨0, 1924145349⟩, ⟨0, 962072674⟩, ⟨1924145349, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S02.box) S02.ok hx hdom

private lemma shard_03 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨1924145349, 2886218023⟩, ⟨0, 1924145349⟩, ⟨962072674, 1924145349⟩, ⟨1924145349, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S03.box) S03.ok hx hdom

private lemma shard_04 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨0, 1924145349⟩, ⟨0, 962072674⟩, ⟨1924145349, 2886218023⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S04.box) S04.ok hx hdom

private lemma shard_05 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨0, 962072674⟩, ⟨962072674, 1924145349⟩, ⟨1924145349, 2886218023⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S05.box) S05.ok hx hdom

private lemma shard_06 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨962072674, 1924145349⟩, ⟨962072674, 1924145349⟩, ⟨1924145349, 2405181686⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S06.box) S06.ok hx hdom

private lemma shard_07 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨962072674, 1924145349⟩, ⟨962072674, 1443109011⟩, ⟨2405181686, 2886218023⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S07.box) S07.ok hx hdom

private lemma shard_08 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨962072674, 1443109011⟩, ⟨1443109011, 1924145349⟩, ⟨2405181686, 2886218023⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S08.box) S08.ok hx hdom

private lemma shard_09 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨1443109011, 1924145349⟩, ⟨1443109011, 1924145349⟩, ⟨2405181686, 2886218023⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S09.box) S09.ok hx hdom

private lemma shard_10 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨962072674, 1924145349⟩, ⟨962072674, 1924145349⟩, ⟨2405181686, 2886218023⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S10.box) S10.ok hx hdom

private lemma shard_11 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨0, 962072674⟩, ⟨0, 962072674⟩, ⟨2886218023, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S11.box) S11.ok hx hdom

private lemma shard_12 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨962072674, 1924145349⟩, ⟨0, 962072674⟩, ⟨2886218023, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S12.box) S12.ok hx hdom

private lemma shard_13 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨0, 962072674⟩, ⟨962072674, 1924145349⟩, ⟨2886218023, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S13.box) S13.ok hx hdom

private lemma shard_14 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3126736191⟩, ⟨962072674, 1924145349⟩, ⟨962072674, 1443109011⟩, ⟨2886218023, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S14.box) S14.ok hx hdom

private lemma shard_15 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3126736191, 3367254360⟩, ⟨962072674, 1924145349⟩, ⟨962072674, 1443109011⟩, ⟨2886218023, 3126736191⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S15.box) S15.ok hx hdom

private lemma shard_16 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3126736191, 3367254360⟩, ⟨962072674, 1443109011⟩, ⟨962072674, 1202590842⟩, ⟨3126736191, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S16.box) S16.ok hx hdom

private lemma shard_17 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3126736191, 3367254360⟩, ⟨962072674, 1443109011⟩, ⟨1202590842, 1443109011⟩, ⟨3126736191, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S17.box) S17.ok hx hdom

private lemma shard_18 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3126736191, 3367254360⟩, ⟨1443109011, 1924145349⟩, ⟨962072674, 1443109011⟩, ⟨3126736191, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S18.box) S18.ok hx hdom

private lemma shard_19 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨962072674, 1443109011⟩, ⟨1443109011, 1924145349⟩, ⟨2886218023, 3126736191⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S19.box) S19.ok hx hdom

private lemma shard_20 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨962072674, 1443109011⟩, ⟨1443109011, 1924145349⟩, ⟨3126736191, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S20.box) S20.ok hx hdom

private lemma shard_21 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨1443109011, 1924145349⟩, ⟨1443109011, 1924145349⟩, ⟨2886218023, 3126736191⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S21.box) S21.ok hx hdom

private lemma shard_22 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨1443109011, 1924145349⟩, ⟨1443109011, 1924145349⟩, ⟨3126736191, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S22.box) S22.ok hx hdom

private lemma shard_23 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨0, 1924145349⟩, ⟨0, 481036337⟩, ⟨2886218023, 3367254360⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S23.box) S23.ok hx hdom

private lemma shard_24 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨0, 962072674⟩, ⟨481036337, 962072674⟩, ⟨2886218023, 3367254360⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S24.box) S24.ok hx hdom

private lemma shard_25 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨962072674, 1924145349⟩, ⟨481036337, 962072674⟩, ⟨2886218023, 3367254360⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S25.box) S25.ok hx hdom

private lemma shard_26 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨0, 481036337⟩, ⟨962072674, 1924145349⟩, ⟨2886218023, 3367254360⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S26.box) S26.ok hx hdom

private lemma shard_27 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3607772529⟩, ⟨481036337, 962072674⟩, ⟨962072674, 1924145349⟩, ⟨2886218023, 3126736191⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S27.box) S27.ok hx hdom

private lemma shard_28 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3607772529⟩, ⟨481036337, 962072674⟩, ⟨962072674, 1924145349⟩, ⟨3126736191, 3367254360⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S28.box) S28.ok hx hdom

private lemma shard_29 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3607772529, 3848290698⟩, ⟨481036337, 962072674⟩, ⟨962072674, 1924145349⟩, ⟨2886218023, 3367254360⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S29.box) S29.ok hx hdom

private lemma shard_30 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3607772529⟩, ⟨962072674, 1924145349⟩, ⟨962072674, 1443109011⟩, ⟨2886218023, 3126736191⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S30.box) S30.ok hx hdom

private lemma shard_31 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3607772529⟩, ⟨962072674, 1924145349⟩, ⟨1443109011, 1924145349⟩, ⟨2886218023, 3126736191⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S31.box) S31.ok hx hdom

private lemma shard_32 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3487513444⟩, ⟨962072674, 1443109011⟩, ⟨962072674, 1443109011⟩, ⟨3126736191, 3246995275⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S32.box) S32.ok hx hdom

private lemma shard_33 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3487513444⟩, ⟨962072674, 1443109011⟩, ⟨962072674, 1443109011⟩, ⟨3246995275, 3367254360⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S33.box) S33.ok hx hdom

private lemma shard_34 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3487513444, 3607772529⟩, ⟨962072674, 1443109011⟩, ⟨962072674, 1443109011⟩, ⟨3126736191, 3367254360⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S34.box) S34.ok hx hdom

private lemma shard_35 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3607772529⟩, ⟨1443109011, 1924145349⟩, ⟨962072674, 1443109011⟩, ⟨3126736191, 3367254360⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S35.box) S35.ok hx hdom

private lemma shard_36 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3607772529⟩, ⟨962072674, 1924145349⟩, ⟨1443109011, 1924145349⟩, ⟨3126736191, 3367254360⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S36.box) S36.ok hx hdom

private lemma shard_37 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3607772529, 3848290698⟩, ⟨962072674, 1924145349⟩, ⟨962072674, 1924145349⟩, ⟨2886218023, 3367254360⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S37.box) S37.ok hx hdom

private lemma shard_38 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨0, 481036337⟩, ⟨0, 962072674⟩, ⟨3367254360, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S38.box) S38.ok hx hdom

private lemma shard_39 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨481036337, 962072674⟩, ⟨0, 962072674⟩, ⟨3367254360, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S39.box) S39.ok hx hdom

private lemma shard_40 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨0, 481036337⟩, ⟨962072674, 1443109011⟩, ⟨3367254360, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S40.box) S40.ok hx hdom

private lemma shard_41 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨481036337, 962072674⟩, ⟨962072674, 1443109011⟩, ⟨3367254360, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S41.box) S41.ok hx hdom

private lemma shard_42 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨0, 962072674⟩, ⟨1443109011, 1924145349⟩, ⟨3367254360, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S42.box) S42.ok hx hdom

private lemma shard_43 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨962072674, 1443109011⟩, ⟨0, 962072674⟩, ⟨3367254360, 3607772529⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S43.box) S43.ok hx hdom

private lemma shard_44 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3607772529⟩, ⟨962072674, 1443109011⟩, ⟨962072674, 1443109011⟩, ⟨3367254360, 3607772529⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S44.box) S44.ok hx hdom

private lemma shard_45 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3607772529⟩, ⟨962072674, 1443109011⟩, ⟨1443109011, 1924145349⟩, ⟨3367254360, 3607772529⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S45.box) S45.ok hx hdom

private lemma shard_46 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3607772529, 3848290698⟩, ⟨962072674, 1443109011⟩, ⟨962072674, 1924145349⟩, ⟨3367254360, 3607772529⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S46.box) S46.ok hx hdom

private lemma shard_47 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨962072674, 1443109011⟩, ⟨0, 1924145349⟩, ⟨3607772529, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S47.box) S47.ok hx hdom

private lemma shard_48 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3607772529⟩, ⟨1443109011, 1924145349⟩, ⟨0, 1924145349⟩, ⟨3367254360, 3607772529⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S48.box) S48.ok hx hdom

private lemma shard_49 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3607772529, 3848290698⟩, ⟨1443109011, 1924145349⟩, ⟨0, 1924145349⟩, ⟨3367254360, 3607772529⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S49.box) S49.ok hx hdom

private lemma shard_50 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨1443109011, 1924145349⟩, ⟨0, 1924145349⟩, ⟨3607772529, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S50.box) S50.ok hx hdom

private lemma shard_51 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨1924145349, 2886218023⟩, ⟨0, 1924145349⟩, ⟨1924145349, 3848290698⟩, ⟨1924145349, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S51.box) S51.ok hx hdom

private lemma shard_52 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨0, 962072674⟩, ⟨1924145349, 2886218023⟩, ⟨1924145349, 2886218023⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S52.box) S52.ok hx hdom

private lemma shard_53 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨962072674, 1924145349⟩, ⟨1924145349, 2886218023⟩, ⟨1924145349, 2886218023⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S53.box) S53.ok hx hdom

private lemma shard_54 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨962072674, 1924145349⟩, ⟨1924145349, 2886218023⟩, ⟨1924145349, 2886218023⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S54.box) S54.ok hx hdom

private lemma shard_55 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨0, 962072674⟩, ⟨1924145349, 2886218023⟩, ⟨2886218023, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S55.box) S55.ok hx hdom

private lemma shard_56 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨962072674, 1924145349⟩, ⟨1924145349, 2886218023⟩, ⟨2886218023, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S56.box) S56.ok hx hdom

private lemma shard_57 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨0, 1924145349⟩, ⟨1924145349, 2886218023⟩, ⟨2886218023, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S57.box) S57.ok hx hdom

private lemma shard_58 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨0, 1924145349⟩, ⟨2886218023, 3848290698⟩, ⟨1924145349, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S58.box) S58.ok hx hdom

private lemma shard_59 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨1924145349, 3848290698⟩, ⟨1924145349, 3848290698⟩, ⟨0, 962072674⟩, ⟨1924145349, 2886218023⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S59.box) S59.ok hx hdom

private lemma shard_60 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨1924145349, 2886218023⟩, ⟨1924145349, 2886218023⟩, ⟨962072674, 1924145349⟩, ⟨1924145349, 2886218023⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S60.box) S60.ok hx hdom

private lemma shard_61 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨1924145349, 2886218023⟩, ⟨962072674, 1924145349⟩, ⟨1924145349, 2886218023⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S61.box) S61.ok hx hdom

private lemma shard_62 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨1924145349, 2886218023⟩, ⟨962072674, 1924145349⟩, ⟨1924145349, 2886218023⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S62.box) S62.ok hx hdom

private lemma shard_63 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨1924145349, 3848290698⟩, ⟨2886218023, 3848290698⟩, ⟨962072674, 1924145349⟩, ⟨1924145349, 2886218023⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S63.box) S63.ok hx hdom

private lemma shard_64 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨1924145349, 3848290698⟩, ⟨1924145349, 2886218023⟩, ⟨0, 962072674⟩, ⟨2886218023, 3367254360⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S64.box) S64.ok hx hdom

private lemma shard_65 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨1924145349, 3367254360⟩, ⟨1924145349, 2405181686⟩, ⟨962072674, 1924145349⟩, ⟨2886218023, 3367254360⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S65.box) S65.ok hx hdom

private lemma shard_66 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨1924145349, 3367254360⟩, ⟨2405181686, 2886218023⟩, ⟨962072674, 1924145349⟩, ⟨2886218023, 3367254360⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S66.box) S66.ok hx hdom

private lemma shard_67 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨1924145349, 2886218023⟩, ⟨962072674, 1924145349⟩, ⟨2886218023, 3367254360⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S67.box) S67.ok hx hdom

private lemma shard_68 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨1924145349, 3848290698⟩, ⟨1924145349, 2886218023⟩, ⟨0, 1924145349⟩, ⟨3367254360, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S68.box) S68.ok hx hdom

private lemma shard_69 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨1924145349, 3848290698⟩, ⟨2886218023, 3848290698⟩, ⟨0, 1924145349⟩, ⟨2886218023, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S69.box) S69.ok hx hdom

private lemma shard_70 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨1924145349, 2405181686⟩, ⟨1924145349, 3848290698⟩, ⟨1924145349, 3848290698⟩, ⟨1924145349, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S70.box) S70.ok hx hdom

private lemma shard_71 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2405181686, 2886218023⟩, ⟨1924145349, 3848290698⟩, ⟨1924145349, 3848290698⟩, ⟨1924145349, 2405181686⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S71.box) S71.ok hx hdom

private lemma shard_72 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2405181686, 2886218023⟩, ⟨1924145349, 3848290698⟩, ⟨1924145349, 3848290698⟩, ⟨2405181686, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S72.box) S72.ok hx hdom

private lemma shard_73 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨1924145349, 2886218023⟩, ⟨1924145349, 2886218023⟩, ⟨1924145349, 2886218023⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S73.box) S73.ok hx hdom

private lemma shard_74 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨1924145349, 2886218023⟩, ⟨1924145349, 2886218023⟩, ⟨1924145349, 2886218023⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S74.box) S74.ok hx hdom

private lemma shard_75 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨1924145349, 2886218023⟩, ⟨1924145349, 2886218023⟩, ⟨2886218023, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S75.box) S75.ok hx hdom

private lemma shard_76 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨2886218023, 3848290698⟩, ⟨1924145349, 2886218023⟩, ⟨1924145349, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S76.box) S76.ok hx hdom

private lemma shard_77 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨1924145349, 3848290698⟩, ⟨2886218023, 3848290698⟩, ⟨1924145349, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x :=
  checkTree_sound hM701 (B := S77.box) S77.ok hx hdom

private lemma node_00 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨1924145349, 2886218023⟩, ⟨0, 1924145349⟩, ⟨0, 1924145349⟩, ⟨1924145349, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 2 (962072674) with hl | hr
  · have hl' : InBox4 ⟨⟨1924145349, 2886218023⟩, ⟨0, 1924145349⟩, ⟨0, 962072674⟩, ⟨1924145349, 3848290698⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact shard_02 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨1924145349, 2886218023⟩, ⟨0, 1924145349⟩, ⟨962072674, 1924145349⟩, ⟨1924145349, 3848290698⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact shard_03 hM701 hr' hdom

private lemma node_01 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨962072674, 1924145349⟩, ⟨1443109011, 1924145349⟩, ⟨2405181686, 2886218023⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 1 (1443109011) with hl | hr
  · have hl' : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨962072674, 1443109011⟩, ⟨1443109011, 1924145349⟩, ⟨2405181686, 2886218023⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact shard_08 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨1443109011, 1924145349⟩, ⟨1443109011, 1924145349⟩, ⟨2405181686, 2886218023⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact shard_09 hM701 hr' hdom

private lemma node_02 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨962072674, 1924145349⟩, ⟨962072674, 1924145349⟩, ⟨2405181686, 2886218023⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 2 (1443109011) with hl | hr
  · have hl' : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨962072674, 1924145349⟩, ⟨962072674, 1443109011⟩, ⟨2405181686, 2886218023⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact shard_07 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨962072674, 1924145349⟩, ⟨1443109011, 1924145349⟩, ⟨2405181686, 2886218023⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact node_01 hM701 hr' hdom

private lemma node_03 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨962072674, 1924145349⟩, ⟨962072674, 1924145349⟩, ⟨2405181686, 2886218023⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 0 (3367254360) with hl | hr
  · have hl' : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨962072674, 1924145349⟩, ⟨962072674, 1924145349⟩, ⟨2405181686, 2886218023⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact node_02 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨962072674, 1924145349⟩, ⟨962072674, 1924145349⟩, ⟨2405181686, 2886218023⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact shard_10 hM701 hr' hdom

private lemma node_04 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨962072674, 1924145349⟩, ⟨962072674, 1924145349⟩, ⟨1924145349, 2886218023⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 3 (2405181686) with hl | hr
  · have hl' : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨962072674, 1924145349⟩, ⟨962072674, 1924145349⟩, ⟨1924145349, 2405181686⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact shard_06 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨962072674, 1924145349⟩, ⟨962072674, 1924145349⟩, ⟨2405181686, 2886218023⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact node_03 hM701 hr' hdom

private lemma node_05 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨0, 1924145349⟩, ⟨962072674, 1924145349⟩, ⟨1924145349, 2886218023⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 1 (962072674) with hl | hr
  · have hl' : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨0, 962072674⟩, ⟨962072674, 1924145349⟩, ⟨1924145349, 2886218023⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact shard_05 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨962072674, 1924145349⟩, ⟨962072674, 1924145349⟩, ⟨1924145349, 2886218023⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact node_04 hM701 hr' hdom

private lemma node_06 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨0, 1924145349⟩, ⟨0, 1924145349⟩, ⟨1924145349, 2886218023⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 2 (962072674) with hl | hr
  · have hl' : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨0, 1924145349⟩, ⟨0, 962072674⟩, ⟨1924145349, 2886218023⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact shard_04 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨0, 1924145349⟩, ⟨962072674, 1924145349⟩, ⟨1924145349, 2886218023⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact node_05 hM701 hr' hdom

private lemma node_07 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨0, 1924145349⟩, ⟨0, 962072674⟩, ⟨2886218023, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 1 (962072674) with hl | hr
  · have hl' : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨0, 962072674⟩, ⟨0, 962072674⟩, ⟨2886218023, 3848290698⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact shard_11 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨962072674, 1924145349⟩, ⟨0, 962072674⟩, ⟨2886218023, 3848290698⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact shard_12 hM701 hr' hdom

private lemma node_08 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3126736191, 3367254360⟩, ⟨962072674, 1443109011⟩, ⟨962072674, 1443109011⟩, ⟨3126736191, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 2 (1202590842) with hl | hr
  · have hl' : InBox4 ⟨⟨3126736191, 3367254360⟩, ⟨962072674, 1443109011⟩, ⟨962072674, 1202590842⟩, ⟨3126736191, 3848290698⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact shard_16 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨3126736191, 3367254360⟩, ⟨962072674, 1443109011⟩, ⟨1202590842, 1443109011⟩, ⟨3126736191, 3848290698⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact shard_17 hM701 hr' hdom

private lemma node_09 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3126736191, 3367254360⟩, ⟨962072674, 1924145349⟩, ⟨962072674, 1443109011⟩, ⟨3126736191, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 1 (1443109011) with hl | hr
  · have hl' : InBox4 ⟨⟨3126736191, 3367254360⟩, ⟨962072674, 1443109011⟩, ⟨962072674, 1443109011⟩, ⟨3126736191, 3848290698⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact node_08 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨3126736191, 3367254360⟩, ⟨1443109011, 1924145349⟩, ⟨962072674, 1443109011⟩, ⟨3126736191, 3848290698⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact shard_18 hM701 hr' hdom

private lemma node_10 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3126736191, 3367254360⟩, ⟨962072674, 1924145349⟩, ⟨962072674, 1443109011⟩, ⟨2886218023, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 3 (3126736191) with hl | hr
  · have hl' : InBox4 ⟨⟨3126736191, 3367254360⟩, ⟨962072674, 1924145349⟩, ⟨962072674, 1443109011⟩, ⟨2886218023, 3126736191⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact shard_15 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨3126736191, 3367254360⟩, ⟨962072674, 1924145349⟩, ⟨962072674, 1443109011⟩, ⟨3126736191, 3848290698⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact node_09 hM701 hr' hdom

private lemma node_11 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨962072674, 1924145349⟩, ⟨962072674, 1443109011⟩, ⟨2886218023, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 0 (3126736191) with hl | hr
  · have hl' : InBox4 ⟨⟨2886218023, 3126736191⟩, ⟨962072674, 1924145349⟩, ⟨962072674, 1443109011⟩, ⟨2886218023, 3848290698⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact shard_14 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨3126736191, 3367254360⟩, ⟨962072674, 1924145349⟩, ⟨962072674, 1443109011⟩, ⟨2886218023, 3848290698⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact node_10 hM701 hr' hdom

private lemma node_12 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨962072674, 1443109011⟩, ⟨1443109011, 1924145349⟩, ⟨2886218023, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 3 (3126736191) with hl | hr
  · have hl' : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨962072674, 1443109011⟩, ⟨1443109011, 1924145349⟩, ⟨2886218023, 3126736191⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact shard_19 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨962072674, 1443109011⟩, ⟨1443109011, 1924145349⟩, ⟨3126736191, 3848290698⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact shard_20 hM701 hr' hdom

private lemma node_13 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨1443109011, 1924145349⟩, ⟨1443109011, 1924145349⟩, ⟨2886218023, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 3 (3126736191) with hl | hr
  · have hl' : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨1443109011, 1924145349⟩, ⟨1443109011, 1924145349⟩, ⟨2886218023, 3126736191⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact shard_21 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨1443109011, 1924145349⟩, ⟨1443109011, 1924145349⟩, ⟨3126736191, 3848290698⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact shard_22 hM701 hr' hdom

private lemma node_14 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨962072674, 1924145349⟩, ⟨1443109011, 1924145349⟩, ⟨2886218023, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 1 (1443109011) with hl | hr
  · have hl' : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨962072674, 1443109011⟩, ⟨1443109011, 1924145349⟩, ⟨2886218023, 3848290698⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact node_12 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨1443109011, 1924145349⟩, ⟨1443109011, 1924145349⟩, ⟨2886218023, 3848290698⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact node_13 hM701 hr' hdom

private lemma node_15 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨962072674, 1924145349⟩, ⟨962072674, 1924145349⟩, ⟨2886218023, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 2 (1443109011) with hl | hr
  · have hl' : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨962072674, 1924145349⟩, ⟨962072674, 1443109011⟩, ⟨2886218023, 3848290698⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact node_11 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨962072674, 1924145349⟩, ⟨1443109011, 1924145349⟩, ⟨2886218023, 3848290698⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact node_14 hM701 hr' hdom

private lemma node_16 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨0, 1924145349⟩, ⟨962072674, 1924145349⟩, ⟨2886218023, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 1 (962072674) with hl | hr
  · have hl' : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨0, 962072674⟩, ⟨962072674, 1924145349⟩, ⟨2886218023, 3848290698⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact shard_13 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨962072674, 1924145349⟩, ⟨962072674, 1924145349⟩, ⟨2886218023, 3848290698⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact node_15 hM701 hr' hdom

private lemma node_17 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨0, 1924145349⟩, ⟨0, 1924145349⟩, ⟨2886218023, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 2 (962072674) with hl | hr
  · have hl' : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨0, 1924145349⟩, ⟨0, 962072674⟩, ⟨2886218023, 3848290698⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact node_07 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨0, 1924145349⟩, ⟨962072674, 1924145349⟩, ⟨2886218023, 3848290698⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact node_16 hM701 hr' hdom

private lemma node_18 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨0, 1924145349⟩, ⟨481036337, 962072674⟩, ⟨2886218023, 3367254360⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 1 (962072674) with hl | hr
  · have hl' : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨0, 962072674⟩, ⟨481036337, 962072674⟩, ⟨2886218023, 3367254360⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact shard_24 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨962072674, 1924145349⟩, ⟨481036337, 962072674⟩, ⟨2886218023, 3367254360⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact shard_25 hM701 hr' hdom

private lemma node_19 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨0, 1924145349⟩, ⟨0, 962072674⟩, ⟨2886218023, 3367254360⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 2 (481036337) with hl | hr
  · have hl' : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨0, 1924145349⟩, ⟨0, 481036337⟩, ⟨2886218023, 3367254360⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact shard_23 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨0, 1924145349⟩, ⟨481036337, 962072674⟩, ⟨2886218023, 3367254360⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact node_18 hM701 hr' hdom

private lemma node_20 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3607772529⟩, ⟨481036337, 962072674⟩, ⟨962072674, 1924145349⟩, ⟨2886218023, 3367254360⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 3 (3126736191) with hl | hr
  · have hl' : InBox4 ⟨⟨3367254360, 3607772529⟩, ⟨481036337, 962072674⟩, ⟨962072674, 1924145349⟩, ⟨2886218023, 3126736191⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact shard_27 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨3367254360, 3607772529⟩, ⟨481036337, 962072674⟩, ⟨962072674, 1924145349⟩, ⟨3126736191, 3367254360⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact shard_28 hM701 hr' hdom

private lemma node_21 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨481036337, 962072674⟩, ⟨962072674, 1924145349⟩, ⟨2886218023, 3367254360⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 0 (3607772529) with hl | hr
  · have hl' : InBox4 ⟨⟨3367254360, 3607772529⟩, ⟨481036337, 962072674⟩, ⟨962072674, 1924145349⟩, ⟨2886218023, 3367254360⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact node_20 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨3607772529, 3848290698⟩, ⟨481036337, 962072674⟩, ⟨962072674, 1924145349⟩, ⟨2886218023, 3367254360⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact shard_29 hM701 hr' hdom

private lemma node_22 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨0, 962072674⟩, ⟨962072674, 1924145349⟩, ⟨2886218023, 3367254360⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 1 (481036337) with hl | hr
  · have hl' : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨0, 481036337⟩, ⟨962072674, 1924145349⟩, ⟨2886218023, 3367254360⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact shard_26 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨481036337, 962072674⟩, ⟨962072674, 1924145349⟩, ⟨2886218023, 3367254360⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact node_21 hM701 hr' hdom

private lemma node_23 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3607772529⟩, ⟨962072674, 1924145349⟩, ⟨962072674, 1924145349⟩, ⟨2886218023, 3126736191⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 2 (1443109011) with hl | hr
  · have hl' : InBox4 ⟨⟨3367254360, 3607772529⟩, ⟨962072674, 1924145349⟩, ⟨962072674, 1443109011⟩, ⟨2886218023, 3126736191⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact shard_30 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨3367254360, 3607772529⟩, ⟨962072674, 1924145349⟩, ⟨1443109011, 1924145349⟩, ⟨2886218023, 3126736191⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact shard_31 hM701 hr' hdom

private lemma node_24 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3487513444⟩, ⟨962072674, 1443109011⟩, ⟨962072674, 1443109011⟩, ⟨3126736191, 3367254360⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 3 (3246995275) with hl | hr
  · have hl' : InBox4 ⟨⟨3367254360, 3487513444⟩, ⟨962072674, 1443109011⟩, ⟨962072674, 1443109011⟩, ⟨3126736191, 3246995275⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact shard_32 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨3367254360, 3487513444⟩, ⟨962072674, 1443109011⟩, ⟨962072674, 1443109011⟩, ⟨3246995275, 3367254360⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact shard_33 hM701 hr' hdom

private lemma node_25 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3607772529⟩, ⟨962072674, 1443109011⟩, ⟨962072674, 1443109011⟩, ⟨3126736191, 3367254360⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 0 (3487513444) with hl | hr
  · have hl' : InBox4 ⟨⟨3367254360, 3487513444⟩, ⟨962072674, 1443109011⟩, ⟨962072674, 1443109011⟩, ⟨3126736191, 3367254360⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact node_24 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨3487513444, 3607772529⟩, ⟨962072674, 1443109011⟩, ⟨962072674, 1443109011⟩, ⟨3126736191, 3367254360⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact shard_34 hM701 hr' hdom

private lemma node_26 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3607772529⟩, ⟨962072674, 1924145349⟩, ⟨962072674, 1443109011⟩, ⟨3126736191, 3367254360⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 1 (1443109011) with hl | hr
  · have hl' : InBox4 ⟨⟨3367254360, 3607772529⟩, ⟨962072674, 1443109011⟩, ⟨962072674, 1443109011⟩, ⟨3126736191, 3367254360⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact node_25 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨3367254360, 3607772529⟩, ⟨1443109011, 1924145349⟩, ⟨962072674, 1443109011⟩, ⟨3126736191, 3367254360⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact shard_35 hM701 hr' hdom

private lemma node_27 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3607772529⟩, ⟨962072674, 1924145349⟩, ⟨962072674, 1924145349⟩, ⟨3126736191, 3367254360⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 2 (1443109011) with hl | hr
  · have hl' : InBox4 ⟨⟨3367254360, 3607772529⟩, ⟨962072674, 1924145349⟩, ⟨962072674, 1443109011⟩, ⟨3126736191, 3367254360⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact node_26 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨3367254360, 3607772529⟩, ⟨962072674, 1924145349⟩, ⟨1443109011, 1924145349⟩, ⟨3126736191, 3367254360⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact shard_36 hM701 hr' hdom

private lemma node_28 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3607772529⟩, ⟨962072674, 1924145349⟩, ⟨962072674, 1924145349⟩, ⟨2886218023, 3367254360⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 3 (3126736191) with hl | hr
  · have hl' : InBox4 ⟨⟨3367254360, 3607772529⟩, ⟨962072674, 1924145349⟩, ⟨962072674, 1924145349⟩, ⟨2886218023, 3126736191⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact node_23 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨3367254360, 3607772529⟩, ⟨962072674, 1924145349⟩, ⟨962072674, 1924145349⟩, ⟨3126736191, 3367254360⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact node_27 hM701 hr' hdom

private lemma node_29 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨962072674, 1924145349⟩, ⟨962072674, 1924145349⟩, ⟨2886218023, 3367254360⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 0 (3607772529) with hl | hr
  · have hl' : InBox4 ⟨⟨3367254360, 3607772529⟩, ⟨962072674, 1924145349⟩, ⟨962072674, 1924145349⟩, ⟨2886218023, 3367254360⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact node_28 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨3607772529, 3848290698⟩, ⟨962072674, 1924145349⟩, ⟨962072674, 1924145349⟩, ⟨2886218023, 3367254360⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact shard_37 hM701 hr' hdom

private lemma node_30 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨0, 1924145349⟩, ⟨962072674, 1924145349⟩, ⟨2886218023, 3367254360⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 1 (962072674) with hl | hr
  · have hl' : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨0, 962072674⟩, ⟨962072674, 1924145349⟩, ⟨2886218023, 3367254360⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact node_22 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨962072674, 1924145349⟩, ⟨962072674, 1924145349⟩, ⟨2886218023, 3367254360⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact node_29 hM701 hr' hdom

private lemma node_31 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨0, 1924145349⟩, ⟨0, 1924145349⟩, ⟨2886218023, 3367254360⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 2 (962072674) with hl | hr
  · have hl' : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨0, 1924145349⟩, ⟨0, 962072674⟩, ⟨2886218023, 3367254360⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact node_19 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨0, 1924145349⟩, ⟨962072674, 1924145349⟩, ⟨2886218023, 3367254360⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact node_30 hM701 hr' hdom

private lemma node_32 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨0, 962072674⟩, ⟨0, 962072674⟩, ⟨3367254360, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 1 (481036337) with hl | hr
  · have hl' : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨0, 481036337⟩, ⟨0, 962072674⟩, ⟨3367254360, 3848290698⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact shard_38 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨481036337, 962072674⟩, ⟨0, 962072674⟩, ⟨3367254360, 3848290698⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact shard_39 hM701 hr' hdom

private lemma node_33 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨0, 962072674⟩, ⟨962072674, 1443109011⟩, ⟨3367254360, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 1 (481036337) with hl | hr
  · have hl' : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨0, 481036337⟩, ⟨962072674, 1443109011⟩, ⟨3367254360, 3848290698⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact shard_40 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨481036337, 962072674⟩, ⟨962072674, 1443109011⟩, ⟨3367254360, 3848290698⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact shard_41 hM701 hr' hdom

private lemma node_34 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨0, 962072674⟩, ⟨962072674, 1924145349⟩, ⟨3367254360, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 2 (1443109011) with hl | hr
  · have hl' : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨0, 962072674⟩, ⟨962072674, 1443109011⟩, ⟨3367254360, 3848290698⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact node_33 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨0, 962072674⟩, ⟨1443109011, 1924145349⟩, ⟨3367254360, 3848290698⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact shard_42 hM701 hr' hdom

private lemma node_35 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨0, 962072674⟩, ⟨0, 1924145349⟩, ⟨3367254360, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 2 (962072674) with hl | hr
  · have hl' : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨0, 962072674⟩, ⟨0, 962072674⟩, ⟨3367254360, 3848290698⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact node_32 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨0, 962072674⟩, ⟨962072674, 1924145349⟩, ⟨3367254360, 3848290698⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact node_34 hM701 hr' hdom

private lemma node_36 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3607772529⟩, ⟨962072674, 1443109011⟩, ⟨962072674, 1924145349⟩, ⟨3367254360, 3607772529⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 2 (1443109011) with hl | hr
  · have hl' : InBox4 ⟨⟨3367254360, 3607772529⟩, ⟨962072674, 1443109011⟩, ⟨962072674, 1443109011⟩, ⟨3367254360, 3607772529⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact shard_44 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨3367254360, 3607772529⟩, ⟨962072674, 1443109011⟩, ⟨1443109011, 1924145349⟩, ⟨3367254360, 3607772529⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact shard_45 hM701 hr' hdom

private lemma node_37 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨962072674, 1443109011⟩, ⟨962072674, 1924145349⟩, ⟨3367254360, 3607772529⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 0 (3607772529) with hl | hr
  · have hl' : InBox4 ⟨⟨3367254360, 3607772529⟩, ⟨962072674, 1443109011⟩, ⟨962072674, 1924145349⟩, ⟨3367254360, 3607772529⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact node_36 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨3607772529, 3848290698⟩, ⟨962072674, 1443109011⟩, ⟨962072674, 1924145349⟩, ⟨3367254360, 3607772529⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact shard_46 hM701 hr' hdom

private lemma node_38 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨962072674, 1443109011⟩, ⟨0, 1924145349⟩, ⟨3367254360, 3607772529⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 2 (962072674) with hl | hr
  · have hl' : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨962072674, 1443109011⟩, ⟨0, 962072674⟩, ⟨3367254360, 3607772529⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact shard_43 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨962072674, 1443109011⟩, ⟨962072674, 1924145349⟩, ⟨3367254360, 3607772529⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact node_37 hM701 hr' hdom

private lemma node_39 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨962072674, 1443109011⟩, ⟨0, 1924145349⟩, ⟨3367254360, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 3 (3607772529) with hl | hr
  · have hl' : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨962072674, 1443109011⟩, ⟨0, 1924145349⟩, ⟨3367254360, 3607772529⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact node_38 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨962072674, 1443109011⟩, ⟨0, 1924145349⟩, ⟨3607772529, 3848290698⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact shard_47 hM701 hr' hdom

private lemma node_40 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨1443109011, 1924145349⟩, ⟨0, 1924145349⟩, ⟨3367254360, 3607772529⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 0 (3607772529) with hl | hr
  · have hl' : InBox4 ⟨⟨3367254360, 3607772529⟩, ⟨1443109011, 1924145349⟩, ⟨0, 1924145349⟩, ⟨3367254360, 3607772529⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact shard_48 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨3607772529, 3848290698⟩, ⟨1443109011, 1924145349⟩, ⟨0, 1924145349⟩, ⟨3367254360, 3607772529⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact shard_49 hM701 hr' hdom

private lemma node_41 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨1443109011, 1924145349⟩, ⟨0, 1924145349⟩, ⟨3367254360, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 3 (3607772529) with hl | hr
  · have hl' : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨1443109011, 1924145349⟩, ⟨0, 1924145349⟩, ⟨3367254360, 3607772529⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact node_40 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨1443109011, 1924145349⟩, ⟨0, 1924145349⟩, ⟨3607772529, 3848290698⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact shard_50 hM701 hr' hdom

private lemma node_42 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨962072674, 1924145349⟩, ⟨0, 1924145349⟩, ⟨3367254360, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 1 (1443109011) with hl | hr
  · have hl' : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨962072674, 1443109011⟩, ⟨0, 1924145349⟩, ⟨3367254360, 3848290698⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact node_39 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨1443109011, 1924145349⟩, ⟨0, 1924145349⟩, ⟨3367254360, 3848290698⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact node_41 hM701 hr' hdom

private lemma node_43 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨0, 1924145349⟩, ⟨0, 1924145349⟩, ⟨3367254360, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 1 (962072674) with hl | hr
  · have hl' : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨0, 962072674⟩, ⟨0, 1924145349⟩, ⟨3367254360, 3848290698⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact node_35 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨962072674, 1924145349⟩, ⟨0, 1924145349⟩, ⟨3367254360, 3848290698⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact node_42 hM701 hr' hdom

private lemma node_44 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨0, 1924145349⟩, ⟨0, 1924145349⟩, ⟨2886218023, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 3 (3367254360) with hl | hr
  · have hl' : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨0, 1924145349⟩, ⟨0, 1924145349⟩, ⟨2886218023, 3367254360⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact node_31 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨0, 1924145349⟩, ⟨0, 1924145349⟩, ⟨3367254360, 3848290698⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact node_43 hM701 hr' hdom

private lemma node_45 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨0, 1924145349⟩, ⟨0, 1924145349⟩, ⟨2886218023, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 0 (3367254360) with hl | hr
  · have hl' : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨0, 1924145349⟩, ⟨0, 1924145349⟩, ⟨2886218023, 3848290698⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact node_17 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨0, 1924145349⟩, ⟨0, 1924145349⟩, ⟨2886218023, 3848290698⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact node_44 hM701 hr' hdom

private lemma node_46 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨0, 1924145349⟩, ⟨0, 1924145349⟩, ⟨1924145349, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 3 (2886218023) with hl | hr
  · have hl' : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨0, 1924145349⟩, ⟨0, 1924145349⟩, ⟨1924145349, 2886218023⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact node_06 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨0, 1924145349⟩, ⟨0, 1924145349⟩, ⟨2886218023, 3848290698⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact node_45 hM701 hr' hdom

private lemma node_47 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨1924145349, 3848290698⟩, ⟨0, 1924145349⟩, ⟨0, 1924145349⟩, ⟨1924145349, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 0 (2886218023) with hl | hr
  · have hl' : InBox4 ⟨⟨1924145349, 2886218023⟩, ⟨0, 1924145349⟩, ⟨0, 1924145349⟩, ⟨1924145349, 3848290698⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact node_00 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨0, 1924145349⟩, ⟨0, 1924145349⟩, ⟨1924145349, 3848290698⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact node_46 hM701 hr' hdom

private lemma node_48 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨962072674, 1924145349⟩, ⟨1924145349, 2886218023⟩, ⟨1924145349, 2886218023⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 0 (3367254360) with hl | hr
  · have hl' : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨962072674, 1924145349⟩, ⟨1924145349, 2886218023⟩, ⟨1924145349, 2886218023⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact shard_53 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨962072674, 1924145349⟩, ⟨1924145349, 2886218023⟩, ⟨1924145349, 2886218023⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact shard_54 hM701 hr' hdom

private lemma node_49 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨0, 1924145349⟩, ⟨1924145349, 2886218023⟩, ⟨1924145349, 2886218023⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 1 (962072674) with hl | hr
  · have hl' : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨0, 962072674⟩, ⟨1924145349, 2886218023⟩, ⟨1924145349, 2886218023⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact shard_52 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨962072674, 1924145349⟩, ⟨1924145349, 2886218023⟩, ⟨1924145349, 2886218023⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact node_48 hM701 hr' hdom

private lemma node_50 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨0, 1924145349⟩, ⟨1924145349, 2886218023⟩, ⟨2886218023, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 1 (962072674) with hl | hr
  · have hl' : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨0, 962072674⟩, ⟨1924145349, 2886218023⟩, ⟨2886218023, 3848290698⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact shard_55 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨962072674, 1924145349⟩, ⟨1924145349, 2886218023⟩, ⟨2886218023, 3848290698⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact shard_56 hM701 hr' hdom

private lemma node_51 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨0, 1924145349⟩, ⟨1924145349, 2886218023⟩, ⟨2886218023, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 0 (3367254360) with hl | hr
  · have hl' : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨0, 1924145349⟩, ⟨1924145349, 2886218023⟩, ⟨2886218023, 3848290698⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact node_50 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨0, 1924145349⟩, ⟨1924145349, 2886218023⟩, ⟨2886218023, 3848290698⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact shard_57 hM701 hr' hdom

private lemma node_52 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨0, 1924145349⟩, ⟨1924145349, 2886218023⟩, ⟨1924145349, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 3 (2886218023) with hl | hr
  · have hl' : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨0, 1924145349⟩, ⟨1924145349, 2886218023⟩, ⟨1924145349, 2886218023⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact node_49 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨0, 1924145349⟩, ⟨1924145349, 2886218023⟩, ⟨2886218023, 3848290698⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact node_51 hM701 hr' hdom

private lemma node_53 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨0, 1924145349⟩, ⟨1924145349, 3848290698⟩, ⟨1924145349, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 2 (2886218023) with hl | hr
  · have hl' : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨0, 1924145349⟩, ⟨1924145349, 2886218023⟩, ⟨1924145349, 3848290698⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact node_52 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨0, 1924145349⟩, ⟨2886218023, 3848290698⟩, ⟨1924145349, 3848290698⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact shard_58 hM701 hr' hdom

private lemma node_54 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨1924145349, 3848290698⟩, ⟨0, 1924145349⟩, ⟨1924145349, 3848290698⟩, ⟨1924145349, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 0 (2886218023) with hl | hr
  · have hl' : InBox4 ⟨⟨1924145349, 2886218023⟩, ⟨0, 1924145349⟩, ⟨1924145349, 3848290698⟩, ⟨1924145349, 3848290698⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact shard_51 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨0, 1924145349⟩, ⟨1924145349, 3848290698⟩, ⟨1924145349, 3848290698⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact node_53 hM701 hr' hdom

private lemma node_55 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨1924145349, 3848290698⟩, ⟨0, 1924145349⟩, ⟨0, 3848290698⟩, ⟨1924145349, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 2 (1924145349) with hl | hr
  · have hl' : InBox4 ⟨⟨1924145349, 3848290698⟩, ⟨0, 1924145349⟩, ⟨0, 1924145349⟩, ⟨1924145349, 3848290698⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact node_47 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨1924145349, 3848290698⟩, ⟨0, 1924145349⟩, ⟨1924145349, 3848290698⟩, ⟨1924145349, 3848290698⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact node_54 hM701 hr' hdom

private lemma node_56 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨1924145349, 2886218023⟩, ⟨962072674, 1924145349⟩, ⟨1924145349, 2886218023⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 0 (3367254360) with hl | hr
  · have hl' : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨1924145349, 2886218023⟩, ⟨962072674, 1924145349⟩, ⟨1924145349, 2886218023⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact shard_61 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨1924145349, 2886218023⟩, ⟨962072674, 1924145349⟩, ⟨1924145349, 2886218023⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact shard_62 hM701 hr' hdom

private lemma node_57 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨1924145349, 3848290698⟩, ⟨1924145349, 2886218023⟩, ⟨962072674, 1924145349⟩, ⟨1924145349, 2886218023⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 0 (2886218023) with hl | hr
  · have hl' : InBox4 ⟨⟨1924145349, 2886218023⟩, ⟨1924145349, 2886218023⟩, ⟨962072674, 1924145349⟩, ⟨1924145349, 2886218023⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact shard_60 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨1924145349, 2886218023⟩, ⟨962072674, 1924145349⟩, ⟨1924145349, 2886218023⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact node_56 hM701 hr' hdom

private lemma node_58 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨1924145349, 3848290698⟩, ⟨1924145349, 3848290698⟩, ⟨962072674, 1924145349⟩, ⟨1924145349, 2886218023⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 1 (2886218023) with hl | hr
  · have hl' : InBox4 ⟨⟨1924145349, 3848290698⟩, ⟨1924145349, 2886218023⟩, ⟨962072674, 1924145349⟩, ⟨1924145349, 2886218023⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact node_57 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨1924145349, 3848290698⟩, ⟨2886218023, 3848290698⟩, ⟨962072674, 1924145349⟩, ⟨1924145349, 2886218023⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact shard_63 hM701 hr' hdom

private lemma node_59 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨1924145349, 3848290698⟩, ⟨1924145349, 3848290698⟩, ⟨0, 1924145349⟩, ⟨1924145349, 2886218023⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 2 (962072674) with hl | hr
  · have hl' : InBox4 ⟨⟨1924145349, 3848290698⟩, ⟨1924145349, 3848290698⟩, ⟨0, 962072674⟩, ⟨1924145349, 2886218023⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact shard_59 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨1924145349, 3848290698⟩, ⟨1924145349, 3848290698⟩, ⟨962072674, 1924145349⟩, ⟨1924145349, 2886218023⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact node_58 hM701 hr' hdom

private lemma node_60 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨1924145349, 3367254360⟩, ⟨1924145349, 2886218023⟩, ⟨962072674, 1924145349⟩, ⟨2886218023, 3367254360⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 1 (2405181686) with hl | hr
  · have hl' : InBox4 ⟨⟨1924145349, 3367254360⟩, ⟨1924145349, 2405181686⟩, ⟨962072674, 1924145349⟩, ⟨2886218023, 3367254360⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact shard_65 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨1924145349, 3367254360⟩, ⟨2405181686, 2886218023⟩, ⟨962072674, 1924145349⟩, ⟨2886218023, 3367254360⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact shard_66 hM701 hr' hdom

private lemma node_61 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨1924145349, 3848290698⟩, ⟨1924145349, 2886218023⟩, ⟨962072674, 1924145349⟩, ⟨2886218023, 3367254360⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 0 (3367254360) with hl | hr
  · have hl' : InBox4 ⟨⟨1924145349, 3367254360⟩, ⟨1924145349, 2886218023⟩, ⟨962072674, 1924145349⟩, ⟨2886218023, 3367254360⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact node_60 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨1924145349, 2886218023⟩, ⟨962072674, 1924145349⟩, ⟨2886218023, 3367254360⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact shard_67 hM701 hr' hdom

private lemma node_62 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨1924145349, 3848290698⟩, ⟨1924145349, 2886218023⟩, ⟨0, 1924145349⟩, ⟨2886218023, 3367254360⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 2 (962072674) with hl | hr
  · have hl' : InBox4 ⟨⟨1924145349, 3848290698⟩, ⟨1924145349, 2886218023⟩, ⟨0, 962072674⟩, ⟨2886218023, 3367254360⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact shard_64 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨1924145349, 3848290698⟩, ⟨1924145349, 2886218023⟩, ⟨962072674, 1924145349⟩, ⟨2886218023, 3367254360⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact node_61 hM701 hr' hdom

private lemma node_63 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨1924145349, 3848290698⟩, ⟨1924145349, 2886218023⟩, ⟨0, 1924145349⟩, ⟨2886218023, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 3 (3367254360) with hl | hr
  · have hl' : InBox4 ⟨⟨1924145349, 3848290698⟩, ⟨1924145349, 2886218023⟩, ⟨0, 1924145349⟩, ⟨2886218023, 3367254360⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact node_62 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨1924145349, 3848290698⟩, ⟨1924145349, 2886218023⟩, ⟨0, 1924145349⟩, ⟨3367254360, 3848290698⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact shard_68 hM701 hr' hdom

private lemma node_64 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨1924145349, 3848290698⟩, ⟨1924145349, 3848290698⟩, ⟨0, 1924145349⟩, ⟨2886218023, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 1 (2886218023) with hl | hr
  · have hl' : InBox4 ⟨⟨1924145349, 3848290698⟩, ⟨1924145349, 2886218023⟩, ⟨0, 1924145349⟩, ⟨2886218023, 3848290698⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact node_63 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨1924145349, 3848290698⟩, ⟨2886218023, 3848290698⟩, ⟨0, 1924145349⟩, ⟨2886218023, 3848290698⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact shard_69 hM701 hr' hdom

private lemma node_65 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨1924145349, 3848290698⟩, ⟨1924145349, 3848290698⟩, ⟨0, 1924145349⟩, ⟨1924145349, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 3 (2886218023) with hl | hr
  · have hl' : InBox4 ⟨⟨1924145349, 3848290698⟩, ⟨1924145349, 3848290698⟩, ⟨0, 1924145349⟩, ⟨1924145349, 2886218023⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact node_59 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨1924145349, 3848290698⟩, ⟨1924145349, 3848290698⟩, ⟨0, 1924145349⟩, ⟨2886218023, 3848290698⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact node_64 hM701 hr' hdom

private lemma node_66 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2405181686, 2886218023⟩, ⟨1924145349, 3848290698⟩, ⟨1924145349, 3848290698⟩, ⟨1924145349, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 3 (2405181686) with hl | hr
  · have hl' : InBox4 ⟨⟨2405181686, 2886218023⟩, ⟨1924145349, 3848290698⟩, ⟨1924145349, 3848290698⟩, ⟨1924145349, 2405181686⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact shard_71 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨2405181686, 2886218023⟩, ⟨1924145349, 3848290698⟩, ⟨1924145349, 3848290698⟩, ⟨2405181686, 3848290698⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact shard_72 hM701 hr' hdom

private lemma node_67 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨1924145349, 2886218023⟩, ⟨1924145349, 3848290698⟩, ⟨1924145349, 3848290698⟩, ⟨1924145349, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 0 (2405181686) with hl | hr
  · have hl' : InBox4 ⟨⟨1924145349, 2405181686⟩, ⟨1924145349, 3848290698⟩, ⟨1924145349, 3848290698⟩, ⟨1924145349, 3848290698⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact shard_70 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨2405181686, 2886218023⟩, ⟨1924145349, 3848290698⟩, ⟨1924145349, 3848290698⟩, ⟨1924145349, 3848290698⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact node_66 hM701 hr' hdom

private lemma node_68 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨1924145349, 2886218023⟩, ⟨1924145349, 2886218023⟩, ⟨1924145349, 2886218023⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 0 (3367254360) with hl | hr
  · have hl' : InBox4 ⟨⟨2886218023, 3367254360⟩, ⟨1924145349, 2886218023⟩, ⟨1924145349, 2886218023⟩, ⟨1924145349, 2886218023⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact shard_73 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨3367254360, 3848290698⟩, ⟨1924145349, 2886218023⟩, ⟨1924145349, 2886218023⟩, ⟨1924145349, 2886218023⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact shard_74 hM701 hr' hdom

private lemma node_69 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨1924145349, 2886218023⟩, ⟨1924145349, 2886218023⟩, ⟨1924145349, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 3 (2886218023) with hl | hr
  · have hl' : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨1924145349, 2886218023⟩, ⟨1924145349, 2886218023⟩, ⟨1924145349, 2886218023⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact node_68 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨1924145349, 2886218023⟩, ⟨1924145349, 2886218023⟩, ⟨2886218023, 3848290698⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact shard_75 hM701 hr' hdom

private lemma node_70 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨1924145349, 3848290698⟩, ⟨1924145349, 2886218023⟩, ⟨1924145349, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 1 (2886218023) with hl | hr
  · have hl' : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨1924145349, 2886218023⟩, ⟨1924145349, 2886218023⟩, ⟨1924145349, 3848290698⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact node_69 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨2886218023, 3848290698⟩, ⟨1924145349, 2886218023⟩, ⟨1924145349, 3848290698⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact shard_76 hM701 hr' hdom

private lemma node_71 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨1924145349, 3848290698⟩, ⟨1924145349, 3848290698⟩, ⟨1924145349, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 2 (2886218023) with hl | hr
  · have hl' : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨1924145349, 3848290698⟩, ⟨1924145349, 2886218023⟩, ⟨1924145349, 3848290698⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact node_70 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨1924145349, 3848290698⟩, ⟨2886218023, 3848290698⟩, ⟨1924145349, 3848290698⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact shard_77 hM701 hr' hdom

private lemma node_72 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨1924145349, 3848290698⟩, ⟨1924145349, 3848290698⟩, ⟨1924145349, 3848290698⟩, ⟨1924145349, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 0 (2886218023) with hl | hr
  · have hl' : InBox4 ⟨⟨1924145349, 2886218023⟩, ⟨1924145349, 3848290698⟩, ⟨1924145349, 3848290698⟩, ⟨1924145349, 3848290698⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact node_67 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨2886218023, 3848290698⟩, ⟨1924145349, 3848290698⟩, ⟨1924145349, 3848290698⟩, ⟨1924145349, 3848290698⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact node_71 hM701 hr' hdom

private lemma node_73 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨1924145349, 3848290698⟩, ⟨1924145349, 3848290698⟩, ⟨0, 3848290698⟩, ⟨1924145349, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 2 (1924145349) with hl | hr
  · have hl' : InBox4 ⟨⟨1924145349, 3848290698⟩, ⟨1924145349, 3848290698⟩, ⟨0, 1924145349⟩, ⟨1924145349, 3848290698⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact node_65 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨1924145349, 3848290698⟩, ⟨1924145349, 3848290698⟩, ⟨1924145349, 3848290698⟩, ⟨1924145349, 3848290698⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact node_72 hM701 hr' hdom

private lemma node_74 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨1924145349, 3848290698⟩, ⟨0, 3848290698⟩, ⟨0, 3848290698⟩, ⟨1924145349, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 1 (1924145349) with hl | hr
  · have hl' : InBox4 ⟨⟨1924145349, 3848290698⟩, ⟨0, 1924145349⟩, ⟨0, 3848290698⟩, ⟨1924145349, 3848290698⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact node_55 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨1924145349, 3848290698⟩, ⟨1924145349, 3848290698⟩, ⟨0, 3848290698⟩, ⟨1924145349, 3848290698⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact node_73 hM701 hr' hdom

private lemma node_75 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨1924145349, 3848290698⟩, ⟨0, 3848290698⟩, ⟨0, 3848290698⟩, ⟨0, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 3 (1924145349) with hl | hr
  · have hl' : InBox4 ⟨⟨1924145349, 3848290698⟩, ⟨0, 3848290698⟩, ⟨0, 3848290698⟩, ⟨0, 1924145349⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact shard_01 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨1924145349, 3848290698⟩, ⟨0, 3848290698⟩, ⟨0, 3848290698⟩, ⟨1924145349, 3848290698⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact node_74 hM701 hr' hdom

private lemma node_76 (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 ⟨⟨0, 3848290698⟩, ⟨0, 3848290698⟩, ⟨0, 3848290698⟩, ⟨0, 3848290698⟩⟩ x) (hdom : Dom x) : Goal x := by
  rcases inBox4_split hx 0 (1924145349) with hl | hr
  · have hl' : InBox4 ⟨⟨0, 1924145349⟩, ⟨0, 3848290698⟩, ⟨0, 3848290698⟩, ⟨0, 3848290698⟩⟩ x := by dsimp [splitLo] at hl; norm_num at hl; exact hl
    exact shard_00 hM701 hl' hdom
  · have hr' : InBox4 ⟨⟨1924145349, 3848290698⟩, ⟨0, 3848290698⟩, ⟨0, 3848290698⟩, ⟨0, 3848290698⟩⟩ x := by dsimp [splitHi] at hr; norm_num at hr; exact hr
    exact node_75 hM701 hr' hdom

lemma root_sound (hM701 : M701) {x : Fin 4 → ℝ} (hx : InBox4 startBox4 x) (hdom : Dom x) : Goal x := by
  have hx' : InBox4 ⟨⟨0, 3848290698⟩, ⟨0, 3848290698⟩, ⟨0, 3848290698⟩, ⟨0, 3848290698⟩⟩ x := hx
  exact node_76 hM701 hx' hdom

end Sphere.Work.M703
