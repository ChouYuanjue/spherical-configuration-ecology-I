import SphereWork.M633.TreeCore
import SphereWork.M633.S00
import SphereWork.M633.S01
import SphereWork.M633.S02
import SphereWork.M633.S03
import SphereWork.M633.S04
import SphereWork.M633.S05
import SphereWork.M633.S06
import SphereWork.M633.S07
import SphereWork.M633.S08
import SphereWork.M633.S09
import SphereWork.M633.S10
import SphereWork.M633.S11
import SphereWork.M633.S12
import SphereWork.M633.S13
import SphereWork.M633.S14
import SphereWork.M633.S15
import SphereWork.M633.S16
import SphereWork.M633.S17
import SphereWork.M633.S18
import SphereWork.M633.S19
import SphereWork.M633.S20
import SphereWork.M633.S21
import SphereWork.M633.S22
import SphereWork.M633.S23
import SphereWork.M633.S24
import SphereWork.M633.S25
import SphereWork.M633.S26
import SphereWork.M633.S27
import SphereWork.M633.S28
import SphereWork.M633.S29
import SphereWork.M633.S30
import SphereWork.M633.S31
import SphereWork.M633.S32
import SphereWork.M633.S33
import SphereWork.M633.S34
import SphereWork.M633.S35
import SphereWork.M633.S36
import SphereWork.M633.S37
import SphereWork.M633.S38
import SphereWork.M633.S39
import SphereWork.M633.S40
import SphereWork.M633.S41
import SphereWork.M633.S42
import SphereWork.M633.S43
import SphereWork.M633.S44
import SphereWork.M633.S45
import SphereWork.M633.S46
import SphereWork.M633.S47
import SphereWork.M633.S48
import SphereWork.M633.S49
import SphereWork.M633.S50
import SphereWork.M633.S51
import SphereWork.M633.S52
import SphereWork.M633.S53
import SphereWork.M633.S54
import SphereWork.M633.S55
import SphereWork.M633.S56
import SphereWork.M633.S57
import SphereWork.M633.S58
import SphereWork.M633.S59
import SphereWork.M633.S60
import SphereWork.M633.S61
import SphereWork.M633.S62
import SphereWork.M633.S63
import SphereWork.M633.S64
import SphereWork.M633.S65
import SphereWork.M633.S66
import SphereWork.M633.S67
import SphereWork.M633.S68
import SphereWork.M633.S69
import SphereWork.M633.S70
import SphereWork.M633.S71
import SphereWork.M633.S72
import SphereWork.M633.S73
import SphereWork.M633.S74
import SphereWork.M633.S75
import SphereWork.M633.S76
import SphereWork.M633.S77
import SphereWork.M633.S78
import SphereWork.M633.S79
import SphereWork.M633.S80
import SphereWork.M633.S81
import SphereWork.M633.S82
import SphereWork.M633.S83
import SphereWork.M633.S84
import SphereWork.M633.S85
import SphereWork.M633.S86
import SphereWork.M633.S87
import SphereWork.M633.S88
import SphereWork.M633.S89
import SphereWork.M633.S90
import SphereWork.M633.S91
import SphereWork.M633.S92
import SphereWork.M633.S93
import SphereWork.M633.S94
import SphereWork.M633.S95
import SphereWork.M633.S96
import SphereWork.M633.S97
import SphereWork.M633.S98
import SphereWork.M633.S99
import SphereWork.M633.S100
import SphereWork.M633.S101
import SphereWork.M633.S102
import SphereWork.M633.S103

namespace Sphere.Work.M633

private lemma split0L_flat {i0 w0 iL wL i1 w1 i2 w2 : ℕ} {x : ℝ × ℝ × ℝ}
    (hi : iL = 2 * i0) (hw : wL = 2 * w0) (h : InUBox i0 w0 i1 w1 i2 w2 x)
    (hx : x.1 ≤ ((2 * i0 + 1 : ℕ) : ℝ) / (2 * w0)) : InUBox iL wL i1 w1 i2 w2 x := by
  subst hi hw; exact inUBox_split0L h hx

private lemma split0R_flat {i0 w0 iR wR i1 w1 i2 w2 : ℕ} {x : ℝ × ℝ × ℝ}
    (hi : iR = 2 * i0 + 1) (hw : wR = 2 * w0) (h : InUBox i0 w0 i1 w1 i2 w2 x)
    (hx : ((2 * i0 + 1 : ℕ) : ℝ) / (2 * w0) ≤ x.1) : InUBox iR wR i1 w1 i2 w2 x := by
  subst hi hw; exact inUBox_split0R h hx

private lemma split1L_flat {i0 w0 i1 w1 iL wL i2 w2 : ℕ} {x : ℝ × ℝ × ℝ}
    (hi : iL = 2 * i1) (hw : wL = 2 * w1) (h : InUBox i0 w0 i1 w1 i2 w2 x)
    (hx : x.2.1 ≤ ((2 * i1 + 1 : ℕ) : ℝ) / (2 * w1)) : InUBox i0 w0 iL wL i2 w2 x := by
  subst hi hw; exact inUBox_split1L h hx

private lemma split1R_flat {i0 w0 i1 w1 iR wR i2 w2 : ℕ} {x : ℝ × ℝ × ℝ}
    (hi : iR = 2 * i1 + 1) (hw : wR = 2 * w1) (h : InUBox i0 w0 i1 w1 i2 w2 x)
    (hx : ((2 * i1 + 1 : ℕ) : ℝ) / (2 * w1) ≤ x.2.1) : InUBox i0 w0 iR wR i2 w2 x := by
  subst hi hw; exact inUBox_split1R h hx

private lemma split2L_flat {i0 w0 i1 w1 i2 w2 iL wL : ℕ} {x : ℝ × ℝ × ℝ}
    (hi : iL = 2 * i2) (hw : wL = 2 * w2) (h : InUBox i0 w0 i1 w1 i2 w2 x)
    (hx : x.2.2 ≤ ((2 * i2 + 1 : ℕ) : ℝ) / (2 * w2)) : InUBox i0 w0 i1 w1 iL wL x := by
  subst hi hw; exact inUBox_split2L h hx

private lemma split2R_flat {i0 w0 i1 w1 i2 w2 iR wR : ℕ} {x : ℝ × ℝ × ℝ}
    (hi : iR = 2 * i2 + 1) (hw : wR = 2 * w2) (h : InUBox i0 w0 i1 w1 i2 w2 x)
    (hx : ((2 * i2 + 1 : ℕ) : ℝ) / (2 * w2) ≤ x.2.2) : InUBox i0 w0 i1 w1 iR wR x := by
  subst hi hw; exact inUBox_split2R h hx

private lemma node_0 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 8 1 4 1 4 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.1 (((2 * (1 : ℕ) + 1 : ℕ) : ℝ) / (2 * (4 : ℕ))) with hle | hgt
  · exact sound_S02 (split1L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S03 (split1R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_1 {x : ℝ × ℝ × ℝ} (hx : InUBox 3 16 4 16 2 8 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.2 (((2 * (2 : ℕ) + 1 : ℕ) : ℝ) / (2 * (8 : ℕ))) with hle | hgt
  · exact sound_S05 (split2L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S06 (split2R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_2 {x : ℝ × ℝ × ℝ} (hx : InUBox 3 16 2 8 2 8 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.1 (((2 * (2 : ℕ) + 1 : ℕ) : ℝ) / (2 * (8 : ℕ))) with hle | hgt
  · exact node_1 (split1L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S07 (split1R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_3 {x : ℝ × ℝ × ℝ} (hx : InUBox 1 8 2 8 2 8 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.1 (((2 * (1 : ℕ) + 1 : ℕ) : ℝ) / (2 * (8 : ℕ))) with hle | hgt
  · exact sound_S04 (split0L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_2 (split0R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_4 {x : ℝ × ℝ × ℝ} (hx : InUBox 3 16 2 8 3 8 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.1 (((2 * (2 : ℕ) + 1 : ℕ) : ℝ) / (2 * (8 : ℕ))) with hle | hgt
  · exact sound_S09 (split1L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S10 (split1R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_5 {x : ℝ × ℝ × ℝ} (hx : InUBox 1 8 2 8 3 8 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.1 (((2 * (1 : ℕ) + 1 : ℕ) : ℝ) / (2 * (8 : ℕ))) with hle | hgt
  · exact sound_S08 (split0L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_4 (split0R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_6 {x : ℝ × ℝ × ℝ} (hx : InUBox 1 8 2 8 1 4 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.2 (((2 * (1 : ℕ) + 1 : ℕ) : ℝ) / (2 * (4 : ℕ))) with hle | hgt
  · exact node_3 (split2L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_5 (split2R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_7 {x : ℝ × ℝ × ℝ} (hx : InUBox 1 8 1 4 1 4 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.1 (((2 * (1 : ℕ) + 1 : ℕ) : ℝ) / (2 * (4 : ℕ))) with hle | hgt
  · exact node_6 (split1L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S11 (split1R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_8 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 4 1 4 1 4 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.1 (((2 * (0 : ℕ) + 1 : ℕ) : ℝ) / (2 * (4 : ℕ))) with hle | hgt
  · exact node_0 (split0L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_7 (split0R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_9 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 4 1 4 0 2 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.2 (((2 * (0 : ℕ) + 1 : ℕ) : ℝ) / (2 * (2 : ℕ))) with hle | hgt
  · exact sound_S01 (split2L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_8 (split2R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_10 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 4 0 2 0 2 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.1 (((2 * (0 : ℕ) + 1 : ℕ) : ℝ) / (2 * (2 : ℕ))) with hle | hgt
  · exact sound_S00 (split1L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_9 (split1R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_11 {x : ℝ × ℝ × ℝ} (hx : InUBox 8 32 4 16 4 16 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.1 (((2 * (4 : ℕ) + 1 : ℕ) : ℝ) / (2 * (16 : ℕ))) with hle | hgt
  · exact sound_S14 (split1L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S15 (split1R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_12 {x : ℝ × ℝ × ℝ} (hx : InUBox 4 16 4 16 4 16 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.1 (((2 * (4 : ℕ) + 1 : ℕ) : ℝ) / (2 * (16 : ℕ))) with hle | hgt
  · exact node_11 (split0L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S16 (split0R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_13 {x : ℝ × ℝ × ℝ} (hx : InUBox 4 16 4 16 5 16 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.1 (((2 * (4 : ℕ) + 1 : ℕ) : ℝ) / (2 * (16 : ℕ))) with hle | hgt
  · exact sound_S17 (split0L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S18 (split0R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_14 {x : ℝ × ℝ × ℝ} (hx : InUBox 4 16 4 16 2 8 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.2 (((2 * (2 : ℕ) + 1 : ℕ) : ℝ) / (2 * (8 : ℕ))) with hle | hgt
  · exact node_12 (split2L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_13 (split2R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_15 {x : ℝ × ℝ × ℝ} (hx : InUBox 4 16 5 16 5 16 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.2 (((2 * (5 : ℕ) + 1 : ℕ) : ℝ) / (2 * (16 : ℕ))) with hle | hgt
  · exact sound_S20 (split2L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S21 (split2R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_16 {x : ℝ × ℝ × ℝ} (hx : InUBox 4 16 5 16 2 8 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.2 (((2 * (2 : ℕ) + 1 : ℕ) : ℝ) / (2 * (8 : ℕ))) with hle | hgt
  · exact sound_S19 (split2L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_15 (split2R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_17 {x : ℝ × ℝ × ℝ} (hx : InUBox 4 16 2 8 2 8 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.1 (((2 * (2 : ℕ) + 1 : ℕ) : ℝ) / (2 * (8 : ℕ))) with hle | hgt
  · exact node_14 (split1L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_16 (split1R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_18 {x : ℝ × ℝ × ℝ} (hx : InUBox 2 8 2 8 2 8 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.1 (((2 * (2 : ℕ) + 1 : ℕ) : ℝ) / (2 * (8 : ℕ))) with hle | hgt
  · exact node_17 (split0L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S22 (split0R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_19 {x : ℝ × ℝ × ℝ} (hx : InUBox 4 16 2 8 3 8 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.1 (((2 * (2 : ℕ) + 1 : ℕ) : ℝ) / (2 * (8 : ℕ))) with hle | hgt
  · exact sound_S23 (split1L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S24 (split1R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_20 {x : ℝ × ℝ × ℝ} (hx : InUBox 2 8 2 8 3 8 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.1 (((2 * (2 : ℕ) + 1 : ℕ) : ℝ) / (2 * (8 : ℕ))) with hle | hgt
  · exact node_19 (split0L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S25 (split0R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_21 {x : ℝ × ℝ × ℝ} (hx : InUBox 2 8 2 8 1 4 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.2 (((2 * (1 : ℕ) + 1 : ℕ) : ℝ) / (2 * (4 : ℕ))) with hle | hgt
  · exact node_18 (split2L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_20 (split2R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_22 {x : ℝ × ℝ × ℝ} (hx : InUBox 2 8 1 4 1 4 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.1 (((2 * (1 : ℕ) + 1 : ℕ) : ℝ) / (2 * (4 : ℕ))) with hle | hgt
  · exact node_21 (split1L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S26 (split1R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_23 {x : ℝ × ℝ × ℝ} (hx : InUBox 1 4 1 4 1 4 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.1 (((2 * (1 : ℕ) + 1 : ℕ) : ℝ) / (2 * (4 : ℕ))) with hle | hgt
  · exact node_22 (split0L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S27 (split0R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_24 {x : ℝ × ℝ × ℝ} (hx : InUBox 1 4 1 4 0 2 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.2 (((2 * (0 : ℕ) + 1 : ℕ) : ℝ) / (2 * (2 : ℕ))) with hle | hgt
  · exact sound_S13 (split2L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_23 (split2R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_25 {x : ℝ × ℝ × ℝ} (hx : InUBox 1 4 0 2 0 2 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.1 (((2 * (0 : ℕ) + 1 : ℕ) : ℝ) / (2 * (2 : ℕ))) with hle | hgt
  · exact sound_S12 (split1L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_24 (split1R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_26 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 2 0 2 0 2 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.1 (((2 * (0 : ℕ) + 1 : ℕ) : ℝ) / (2 * (2 : ℕ))) with hle | hgt
  · exact node_10 (split0L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_25 (split0R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_27 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 8 1 8 2 4 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.2 (((2 * (2 : ℕ) + 1 : ℕ) : ℝ) / (2 * (4 : ℕ))) with hle | hgt
  · exact sound_S29 (split2L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S30 (split2R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_28 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 8 0 4 2 4 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.1 (((2 * (0 : ℕ) + 1 : ℕ) : ℝ) / (2 * (4 : ℕ))) with hle | hgt
  · exact sound_S28 (split1L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_27 (split1R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_29 {x : ℝ × ℝ × ℝ} (hx : InUBox 1 8 0 4 2 4 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.1 (((2 * (0 : ℕ) + 1 : ℕ) : ℝ) / (2 * (4 : ℕ))) with hle | hgt
  · exact sound_S31 (split1L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S32 (split1R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_30 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 4 0 4 2 4 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.1 (((2 * (0 : ℕ) + 1 : ℕ) : ℝ) / (2 * (4 : ℕ))) with hle | hgt
  · exact node_28 (split0L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_29 (split0R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_31 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 8 0 8 6 8 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.1 (((2 * (0 : ℕ) + 1 : ℕ) : ℝ) / (2 * (8 : ℕ))) with hle | hgt
  · exact sound_S33 (split0L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S34 (split0R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_32 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 32 0 16 14 16 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.1 (((2 * (0 : ℕ) + 1 : ℕ) : ℝ) / (2 * (16 : ℕ))) with hle | hgt
  · exact sound_S35 (split1L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S36 (split1R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_33 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 16 0 16 14 16 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.1 (((2 * (0 : ℕ) + 1 : ℕ) : ℝ) / (2 * (16 : ℕ))) with hle | hgt
  · exact node_32 (split0L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S37 (split0R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_34 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 32 0 32 15 16 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.2 (((2 * (15 : ℕ) + 1 : ℕ) : ℝ) / (2 * (16 : ℕ))) with hle | hgt
  · exact sound_S38 (split2L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S39 (split2R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_35 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 32 0 16 15 16 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.1 (((2 * (0 : ℕ) + 1 : ℕ) : ℝ) / (2 * (16 : ℕ))) with hle | hgt
  · exact node_34 (split1L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S40 (split1R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_36 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 16 0 16 15 16 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.1 (((2 * (0 : ℕ) + 1 : ℕ) : ℝ) / (2 * (16 : ℕ))) with hle | hgt
  · exact node_35 (split0L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S41 (split0R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_37 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 16 0 16 7 8 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.2 (((2 * (7 : ℕ) + 1 : ℕ) : ℝ) / (2 * (8 : ℕ))) with hle | hgt
  · exact node_33 (split2L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_36 (split2R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_38 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 16 0 8 7 8 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.1 (((2 * (0 : ℕ) + 1 : ℕ) : ℝ) / (2 * (8 : ℕ))) with hle | hgt
  · exact node_37 (split1L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S42 (split1R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_39 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 8 0 8 7 8 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.1 (((2 * (0 : ℕ) + 1 : ℕ) : ℝ) / (2 * (8 : ℕ))) with hle | hgt
  · exact node_38 (split0L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S43 (split0R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_40 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 8 0 8 3 4 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.2 (((2 * (3 : ℕ) + 1 : ℕ) : ℝ) / (2 * (4 : ℕ))) with hle | hgt
  · exact node_31 (split2L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_39 (split2R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_41 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 8 1 8 7 8 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.1 (((2 * (0 : ℕ) + 1 : ℕ) : ℝ) / (2 * (8 : ℕ))) with hle | hgt
  · exact sound_S45 (split0L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S46 (split0R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_42 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 8 1 8 3 4 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.2 (((2 * (3 : ℕ) + 1 : ℕ) : ℝ) / (2 * (4 : ℕ))) with hle | hgt
  · exact sound_S44 (split2L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_41 (split2R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_43 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 8 0 4 3 4 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.1 (((2 * (0 : ℕ) + 1 : ℕ) : ℝ) / (2 * (4 : ℕ))) with hle | hgt
  · exact node_40 (split1L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_42 (split1R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_44 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 4 0 4 3 4 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.1 (((2 * (0 : ℕ) + 1 : ℕ) : ℝ) / (2 * (4 : ℕ))) with hle | hgt
  · exact node_43 (split0L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S47 (split0R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_45 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 4 0 4 1 2 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.2 (((2 * (1 : ℕ) + 1 : ℕ) : ℝ) / (2 * (2 : ℕ))) with hle | hgt
  · exact node_30 (split2L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_44 (split2R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_46 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 8 2 8 2 4 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.2 (((2 * (2 : ℕ) + 1 : ℕ) : ℝ) / (2 * (4 : ℕ))) with hle | hgt
  · exact sound_S48 (split2L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S49 (split2R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_47 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 8 3 8 4 8 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.1 (((2 * (0 : ℕ) + 1 : ℕ) : ℝ) / (2 * (8 : ℕ))) with hle | hgt
  · exact sound_S50 (split0L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S51 (split0R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_48 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 8 3 8 2 4 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.2 (((2 * (2 : ℕ) + 1 : ℕ) : ℝ) / (2 * (4 : ℕ))) with hle | hgt
  · exact node_47 (split2L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S52 (split2R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_49 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 8 1 4 2 4 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.1 (((2 * (1 : ℕ) + 1 : ℕ) : ℝ) / (2 * (4 : ℕ))) with hle | hgt
  · exact node_46 (split1L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_48 (split1R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_50 {x : ℝ × ℝ × ℝ} (hx : InUBox 1 8 1 4 2 4 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.1 (((2 * (1 : ℕ) + 1 : ℕ) : ℝ) / (2 * (4 : ℕ))) with hle | hgt
  · exact sound_S53 (split1L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S54 (split1R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_51 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 4 1 4 2 4 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.1 (((2 * (0 : ℕ) + 1 : ℕ) : ℝ) / (2 * (4 : ℕ))) with hle | hgt
  · exact node_49 (split0L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_50 (split0R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_52 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 8 2 8 3 4 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.2 (((2 * (3 : ℕ) + 1 : ℕ) : ℝ) / (2 * (4 : ℕ))) with hle | hgt
  · exact sound_S55 (split2L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S56 (split2R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_53 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 8 1 4 3 4 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.1 (((2 * (1 : ℕ) + 1 : ℕ) : ℝ) / (2 * (4 : ℕ))) with hle | hgt
  · exact node_52 (split1L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S57 (split1R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_54 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 4 1 4 3 4 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.1 (((2 * (0 : ℕ) + 1 : ℕ) : ℝ) / (2 * (4 : ℕ))) with hle | hgt
  · exact node_53 (split0L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S58 (split0R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_55 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 4 1 4 1 2 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.2 (((2 * (1 : ℕ) + 1 : ℕ) : ℝ) / (2 * (2 : ℕ))) with hle | hgt
  · exact node_51 (split2L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_54 (split2R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_56 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 4 0 2 1 2 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.1 (((2 * (0 : ℕ) + 1 : ℕ) : ℝ) / (2 * (2 : ℕ))) with hle | hgt
  · exact node_45 (split1L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_55 (split1R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_57 {x : ℝ × ℝ × ℝ} (hx : InUBox 1 4 1 4 1 2 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.2 (((2 * (1 : ℕ) + 1 : ℕ) : ℝ) / (2 * (2 : ℕ))) with hle | hgt
  · exact sound_S60 (split2L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S61 (split2R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_58 {x : ℝ × ℝ × ℝ} (hx : InUBox 1 4 0 2 1 2 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.1 (((2 * (0 : ℕ) + 1 : ℕ) : ℝ) / (2 * (2 : ℕ))) with hle | hgt
  · exact sound_S59 (split1L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_57 (split1R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_59 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 2 0 2 1 2 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.1 (((2 * (0 : ℕ) + 1 : ℕ) : ℝ) / (2 * (2 : ℕ))) with hle | hgt
  · exact node_56 (split0L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_58 (split0R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_60 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 2 0 2 0 1 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.2 (((2 * (0 : ℕ) + 1 : ℕ) : ℝ) / (2 * (1 : ℕ))) with hle | hgt
  · exact node_26 (split2L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_59 (split2R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_61 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 8 4 8 4 8 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.1 (((2 * (0 : ℕ) + 1 : ℕ) : ℝ) / (2 * (8 : ℕ))) with hle | hgt
  · exact sound_S63 (split0L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S64 (split0R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_62 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 8 4 8 2 4 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.2 (((2 * (2 : ℕ) + 1 : ℕ) : ℝ) / (2 * (4 : ℕ))) with hle | hgt
  · exact node_61 (split2L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S65 (split2R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_63 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 8 2 4 2 4 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.1 (((2 * (2 : ℕ) + 1 : ℕ) : ℝ) / (2 * (4 : ℕ))) with hle | hgt
  · exact node_62 (split1L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S66 (split1R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_64 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 4 2 4 2 4 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.1 (((2 * (0 : ℕ) + 1 : ℕ) : ℝ) / (2 * (4 : ℕ))) with hle | hgt
  · exact node_63 (split0L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S67 (split0R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_65 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 8 2 4 3 4 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.1 (((2 * (2 : ℕ) + 1 : ℕ) : ℝ) / (2 * (4 : ℕ))) with hle | hgt
  · exact sound_S68 (split1L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S69 (split1R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_66 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 4 2 4 3 4 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.1 (((2 * (0 : ℕ) + 1 : ℕ) : ℝ) / (2 * (4 : ℕ))) with hle | hgt
  · exact node_65 (split0L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S70 (split0R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_67 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 4 2 4 1 2 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.2 (((2 * (1 : ℕ) + 1 : ℕ) : ℝ) / (2 * (2 : ℕ))) with hle | hgt
  · exact node_64 (split2L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_66 (split2R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_68 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 8 6 8 15 16 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.1 (((2 * (6 : ℕ) + 1 : ℕ) : ℝ) / (2 * (8 : ℕ))) with hle | hgt
  · exact sound_S74 (split1L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S75 (split1R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_69 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 8 6 8 7 8 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.2 (((2 * (7 : ℕ) + 1 : ℕ) : ℝ) / (2 * (8 : ℕ))) with hle | hgt
  · exact sound_S73 (split2L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_68 (split2R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_70 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 4 6 8 7 8 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.1 (((2 * (0 : ℕ) + 1 : ℕ) : ℝ) / (2 * (4 : ℕ))) with hle | hgt
  · exact node_69 (split0L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S76 (split0R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_71 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 8 7 8 15 16 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.1 (((2 * (7 : ℕ) + 1 : ℕ) : ℝ) / (2 * (8 : ℕ))) with hle | hgt
  · exact sound_S78 (split1L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S79 (split1R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_72 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 8 7 8 7 8 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.2 (((2 * (7 : ℕ) + 1 : ℕ) : ℝ) / (2 * (8 : ℕ))) with hle | hgt
  · exact sound_S77 (split2L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_71 (split2R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_73 {x : ℝ × ℝ × ℝ} (hx : InUBox 1 8 7 8 7 8 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.2 (((2 * (7 : ℕ) + 1 : ℕ) : ℝ) / (2 * (8 : ℕ))) with hle | hgt
  · exact sound_S80 (split2L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S81 (split2R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_74 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 4 7 8 7 8 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.1 (((2 * (0 : ℕ) + 1 : ℕ) : ℝ) / (2 * (4 : ℕ))) with hle | hgt
  · exact node_72 (split0L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_73 (split0R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_75 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 4 3 4 7 8 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.1 (((2 * (3 : ℕ) + 1 : ℕ) : ℝ) / (2 * (4 : ℕ))) with hle | hgt
  · exact node_70 (split1L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_74 (split1R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_76 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 4 3 4 3 4 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.2 (((2 * (3 : ℕ) + 1 : ℕ) : ℝ) / (2 * (4 : ℕ))) with hle | hgt
  · exact sound_S72 (split2L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_75 (split2R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_77 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 4 3 4 1 2 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.2 (((2 * (1 : ℕ) + 1 : ℕ) : ℝ) / (2 * (2 : ℕ))) with hle | hgt
  · exact sound_S71 (split2L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_76 (split2R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_78 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 4 1 2 1 2 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.1 (((2 * (1 : ℕ) + 1 : ℕ) : ℝ) / (2 * (2 : ℕ))) with hle | hgt
  · exact node_67 (split1L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_77 (split1R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_79 {x : ℝ × ℝ × ℝ} (hx : InUBox 1 4 2 4 3 4 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.1 (((2 * (1 : ℕ) + 1 : ℕ) : ℝ) / (2 * (4 : ℕ))) with hle | hgt
  · exact sound_S83 (split0L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S84 (split0R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_80 {x : ℝ × ℝ × ℝ} (hx : InUBox 1 4 2 4 1 2 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.2 (((2 * (1 : ℕ) + 1 : ℕ) : ℝ) / (2 * (2 : ℕ))) with hle | hgt
  · exact sound_S82 (split2L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_79 (split2R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_81 {x : ℝ × ℝ × ℝ} (hx : InUBox 1 4 6 8 7 8 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.1 (((2 * (1 : ℕ) + 1 : ℕ) : ℝ) / (2 * (4 : ℕ))) with hle | hgt
  · exact sound_S87 (split0L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S88 (split0R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_82 {x : ℝ × ℝ × ℝ} (hx : InUBox 1 4 7 8 7 8 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.1 (((2 * (1 : ℕ) + 1 : ℕ) : ℝ) / (2 * (4 : ℕ))) with hle | hgt
  · exact sound_S89 (split0L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S90 (split0R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_83 {x : ℝ × ℝ × ℝ} (hx : InUBox 1 4 3 4 7 8 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.1 (((2 * (3 : ℕ) + 1 : ℕ) : ℝ) / (2 * (4 : ℕ))) with hle | hgt
  · exact node_81 (split1L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_82 (split1R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_84 {x : ℝ × ℝ × ℝ} (hx : InUBox 1 4 3 4 3 4 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.2 (((2 * (3 : ℕ) + 1 : ℕ) : ℝ) / (2 * (4 : ℕ))) with hle | hgt
  · exact sound_S86 (split2L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_83 (split2R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_85 {x : ℝ × ℝ × ℝ} (hx : InUBox 1 4 3 4 1 2 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.2 (((2 * (1 : ℕ) + 1 : ℕ) : ℝ) / (2 * (2 : ℕ))) with hle | hgt
  · exact sound_S85 (split2L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_84 (split2R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_86 {x : ℝ × ℝ × ℝ} (hx : InUBox 1 4 1 2 1 2 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.1 (((2 * (1 : ℕ) + 1 : ℕ) : ℝ) / (2 * (2 : ℕ))) with hle | hgt
  · exact node_80 (split1L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_85 (split1R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_87 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 2 1 2 1 2 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.1 (((2 * (0 : ℕ) + 1 : ℕ) : ℝ) / (2 * (2 : ℕ))) with hle | hgt
  · exact node_78 (split0L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_86 (split0R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_88 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 2 1 2 0 1 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.2 (((2 * (0 : ℕ) + 1 : ℕ) : ℝ) / (2 * (1 : ℕ))) with hle | hgt
  · exact sound_S62 (split2L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_87 (split2R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_89 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 2 0 1 0 1 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.1 (((2 * (0 : ℕ) + 1 : ℕ) : ℝ) / (2 * (1 : ℕ))) with hle | hgt
  · exact node_60 (split1L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_88 (split1R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_90 {x : ℝ × ℝ × ℝ} (hx : InUBox 2 4 2 4 3 4 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.1 (((2 * (2 : ℕ) + 1 : ℕ) : ℝ) / (2 * (4 : ℕ))) with hle | hgt
  · exact sound_S94 (split0L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S95 (split0R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_91 {x : ℝ × ℝ × ℝ} (hx : InUBox 2 4 2 4 1 2 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.2 (((2 * (1 : ℕ) + 1 : ℕ) : ℝ) / (2 * (2 : ℕ))) with hle | hgt
  · exact sound_S93 (split2L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_90 (split2R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_92 {x : ℝ × ℝ × ℝ} (hx : InUBox 2 4 3 4 7 8 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.1 (((2 * (3 : ℕ) + 1 : ℕ) : ℝ) / (2 * (4 : ℕ))) with hle | hgt
  · exact sound_S98 (split1L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S99 (split1R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_93 {x : ℝ × ℝ × ℝ} (hx : InUBox 2 4 3 4 3 4 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.2 (((2 * (3 : ℕ) + 1 : ℕ) : ℝ) / (2 * (4 : ℕ))) with hle | hgt
  · exact sound_S97 (split2L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_92 (split2R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_94 {x : ℝ × ℝ × ℝ} (hx : InUBox 2 4 3 4 1 2 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.2 (((2 * (1 : ℕ) + 1 : ℕ) : ℝ) / (2 * (2 : ℕ))) with hle | hgt
  · exact sound_S96 (split2L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_93 (split2R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_95 {x : ℝ × ℝ × ℝ} (hx : InUBox 2 4 1 2 1 2 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.1 (((2 * (1 : ℕ) + 1 : ℕ) : ℝ) / (2 * (2 : ℕ))) with hle | hgt
  · exact node_91 (split1L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_94 (split1R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_96 {x : ℝ × ℝ × ℝ} (hx : InUBox 3 4 3 4 3 4 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.1 (((2 * (3 : ℕ) + 1 : ℕ) : ℝ) / (2 * (4 : ℕ))) with hle | hgt
  · exact sound_S102 (split0L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact sound_S103 (split0R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_97 {x : ℝ × ℝ × ℝ} (hx : InUBox 3 4 3 4 1 2 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.2 (((2 * (1 : ℕ) + 1 : ℕ) : ℝ) / (2 * (2 : ℕ))) with hle | hgt
  · exact sound_S101 (split2L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_96 (split2R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_98 {x : ℝ × ℝ × ℝ} (hx : InUBox 3 4 1 2 1 2 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.1 (((2 * (1 : ℕ) + 1 : ℕ) : ℝ) / (2 * (2 : ℕ))) with hle | hgt
  · exact sound_S100 (split1L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_97 (split1R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_99 {x : ℝ × ℝ × ℝ} (hx : InUBox 1 2 1 2 1 2 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.1 (((2 * (1 : ℕ) + 1 : ℕ) : ℝ) / (2 * (2 : ℕ))) with hle | hgt
  · exact node_95 (split0L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_98 (split0R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_100 {x : ℝ × ℝ × ℝ} (hx : InUBox 1 2 1 2 0 1 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.2 (((2 * (0 : ℕ) + 1 : ℕ) : ℝ) / (2 * (1 : ℕ))) with hle | hgt
  · exact sound_S92 (split2L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_99 (split2R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_101 {x : ℝ × ℝ × ℝ} (hx : InUBox 1 2 0 1 0 1 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.2.1 (((2 * (0 : ℕ) + 1 : ℕ) : ℝ) / (2 * (1 : ℕ))) with hle | hgt
  · exact sound_S91 (split1L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_100 (split1R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

private lemma node_102 {x : ℝ × ℝ × ℝ} (hx : InUBox 0 1 0 1 0 1 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 := by
  rcases le_or_gt x.1 (((2 * (0 : ℕ) + 1 : ℕ) : ℝ) / (2 * (1 : ℕ))) with hle | hgt
  · exact node_89 (split0L_flat (by decide) (by decide) hx hle) ho01 ho12 hgram
  · exact node_101 (split0R_flat (by decide) (by decide) hx hgt.le) ho01 ho12 hgram

theorem m633_tree_sound {x : ℝ × ℝ × ℝ} (hx : InUBox 0 1 0 1 0 1 x)
    (ho01 : x.1 ≤ x.2.1) (ho12 : x.2.1 ≤ x.2.2) (hgram : 0 ≤ gramJ2R.v x) :
    F_j2r.v x < 0 :=
  node_102 hx ho01 ho12 hgram

end Sphere.Work.M633
