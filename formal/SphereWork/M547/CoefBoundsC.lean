import SphereWork.M547.BoundsC

namespace Sphere.Work.M547C
noncomputable section
open Sphere Sphere.Tasks

lemma rawH2_0_1_10_bounds :
    (-2704079864181 : ℝ) / 1000000000000 ≤ rawH2_0 ((1 / 10)) ∧ rawH2_0 ((1 / 10)) ≤ (-2704079864180 : ℝ) / 1000000000000 := by
  unfold rawH2_0 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawH2_0_5_bounds :
    (1192976410667 : ℝ) / 1000000000000 ≤ rawH2_0 (5) ∧ rawH2_0 (5) ≤ (1192976410668 : ℝ) / 1000000000000 := by
  unfold rawH2_0 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawH2_0_200_bounds :
    (156279909797464 : ℝ) / 1000000000000 ≤ rawH2_0 (200) ∧ rawH2_0 (200) ≤ (156279909797465 : ℝ) / 1000000000000 := by
  unfold rawH2_0 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawH2_1_1_10_bounds :
    (696321821625 : ℝ) / 1000000000000 ≤ rawH2_1 ((1 / 10)) ∧ rawH2_1 ((1 / 10)) ≤ (696321821626 : ℝ) / 1000000000000 := by
  unfold rawH2_1 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawH2_1_5_bounds :
    (811040447386 : ℝ) / 1000000000000 ≤ rawH2_1 (5) ∧ rawH2_1 (5) ≤ (811040447387 : ℝ) / 1000000000000 := by
  unfold rawH2_1 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawH2_1_200_bounds :
    (5376373513401 : ℝ) / 1000000000000 ≤ rawH2_1 (200) ∧ rawH2_1 (200) ≤ (5376373513405 : ℝ) / 1000000000000 := by
  unfold rawH2_1 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawH2_2_1_10_bounds :
    (2198794942583 : ℝ) / 1000000000000 ≤ rawH2_2 ((1 / 10)) ∧ rawH2_2 ((1 / 10)) ≤ (2198794942584 : ℝ) / 1000000000000 := by
  unfold rawH2_2 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawH2_2_5_bounds :
    (7547828143395 : ℝ) / 1000000000000 ≤ rawH2_2 (5) ∧ rawH2_2 (5) ≤ (7547828143396 : ℝ) / 1000000000000 := by
  unfold rawH2_2 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawH2_2_200_bounds :
    (220417516747145 : ℝ) / 1000000000000 ≤ rawH2_2 (200) ∧ rawH2_2 (200) ≤ (220417516747148 : ℝ) / 1000000000000 := by
  unfold rawH2_2 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawU_0_1_10_bounds :
    (-1374396198955 : ℝ) / 1000000000000 ≤ rawU_0 ((1 / 10)) ∧ rawU_0 ((1 / 10)) ≤ (-1374396198954 : ℝ) / 1000000000000 := by
  unfold rawU_0 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawU_0_5_bounds :
    (-13319631197 : ℝ) / 1000000000000 ≤ rawU_0 (5) ∧ rawU_0 (5) ≤ (-13319631196 : ℝ) / 1000000000000 := by
  unfold rawU_0 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawU_0_200_bounds :
    (94621487100650621 : ℝ) / 1000000000000 ≤ rawU_0 (200) ∧ rawU_0 (200) ≤ (94621487100650951 : ℝ) / 1000000000000 := by
  unfold rawU_0 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawU_1_1_10_bounds :
    (1326255589715 : ℝ) / 1000000000000 ≤ rawU_1 ((1 / 10)) ∧ rawU_1 ((1 / 10)) ≤ (1326255589716 : ℝ) / 1000000000000 := by
  unfold rawU_1 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawU_1_5_bounds :
    (1056756662774 : ℝ) / 1000000000000 ≤ rawU_1 (5) ∧ rawU_1 (5) ≤ (1056756662775 : ℝ) / 1000000000000 := by
  unfold rawU_1 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawU_1_200_bounds :
    (160793628607381 : ℝ) / 1000000000000 ≤ rawU_1 (200) ∧ rawU_1 (200) ≤ (160793628614840 : ℝ) / 1000000000000 := by
  unfold rawU_1 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawU_2_1_10_bounds :
    (962764457616 : ℝ) / 1000000000000 ≤ rawU_2 ((1 / 10)) ∧ rawU_2 ((1 / 10)) ≤ (962764457617 : ℝ) / 1000000000000 := by
  unfold rawU_2 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawU_2_5_bounds :
    (54359680244831 : ℝ) / 1000000000000 ≤ rawU_2 (5) ∧ rawU_2 (5) ≤ (54359680244832 : ℝ) / 1000000000000 := by
  unfold rawU_2 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawU_2_200_bounds :
    (840583695008710520 : ℝ) / 1000000000000 ≤ rawU_2 (200) ∧ rawU_2 (200) ≤ (840583695008760064 : ℝ) / 1000000000000 := by
  unfold rawU_2 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawP4_0_1_10_bounds :
    (-2405779603408 : ℝ) / 1000000000000 ≤ rawP4_0 ((1 / 10)) ∧ rawP4_0 ((1 / 10)) ≤ (-2405779603407 : ℝ) / 1000000000000 := by
  unfold rawP4_0 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawP4_0_5_bounds :
    (-4041169932846 : ℝ) / 1000000000000 ≤ rawP4_0 (5) ∧ rawP4_0 (5) ≤ (-4041169932845 : ℝ) / 1000000000000 := by
  unfold rawP4_0 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawP4_0_200_bounds :
    (787471435980435695 : ℝ) / 1000000000000 ≤ rawP4_0 (200) ∧ rawP4_0 (200) ≤ (787471435980438420 : ℝ) / 1000000000000 := by
  unfold rawP4_0 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawP4_1_1_10_bounds :
    (1480614560919 : ℝ) / 1000000000000 ≤ rawP4_1 ((1 / 10)) ∧ rawP4_1 ((1 / 10)) ≤ (1480614560920 : ℝ) / 1000000000000 := by
  unfold rawP4_1 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawP4_1_5_bounds :
    (4298346001872 : ℝ) / 1000000000000 ≤ rawP4_1 (5) ∧ rawP4_1 (5) ≤ (4298346001875 : ℝ) / 1000000000000 := by
  unfold rawP4_1 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawP4_1_200_bounds :
    (567517110440834 : ℝ) / 1000000000000 ≤ rawP4_1 (200) ∧ rawP4_1 (200) ≤ (567517110499998 : ℝ) / 1000000000000 := by
  unfold rawP4_1 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawP4_2_1_10_bounds :
    (1925528915232 : ℝ) / 1000000000000 ≤ rawP4_2 ((1 / 10)) ∧ rawP4_2 ((1 / 10)) ≤ (1925528915233 : ℝ) / 1000000000000 := by
  unfold rawP4_2 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawP4_2_5_bounds :
    (108719360489663 : ℝ) / 1000000000000 ≤ rawP4_2 (5) ∧ rawP4_2 (5) ≤ (108719360489664 : ℝ) / 1000000000000 := by
  unfold rawP4_2 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawP4_2_200_bounds :
    (1681167390017421040 : ℝ) / 1000000000000 ≤ rawP4_2 (200) ∧ rawP4_2 (200) ≤ (1681167390017520127 : ℝ) / 1000000000000 := by
  unfold rawP4_2 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawD_0_1_10_bounds :
    (-1980467056837 : ℝ) / 1000000000000 ≤ rawD_0 ((1 / 10)) ∧ rawD_0 ((1 / 10)) ≤ (-1980467056836 : ℝ) / 1000000000000 := by
  unfold rawD_0 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawD_0_5_bounds :
    (3368566143975 : ℝ) / 1000000000000 ≤ rawD_0 (5) ∧ rawD_0 (5) ≤ (3368566143977 : ℝ) / 1000000000000 := by
  unfold rawD_0 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawD_0_200_bounds :
    (216238254747725 : ℝ) / 1000000000000 ≤ rawD_0 (200) ∧ rawD_0 (200) ≤ (216238254747728 : ℝ) / 1000000000000 := by
  unfold rawD_0 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawD_1_1_10_bounds :
    (2198794942583 : ℝ) / 1000000000000 ≤ rawD_1 ((1 / 10)) ∧ rawD_1 ((1 / 10)) ≤ (2198794942584 : ℝ) / 1000000000000 := by
  unfold rawD_1 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawD_1_5_bounds :
    (7547828143395 : ℝ) / 1000000000000 ≤ rawD_1 (5) ∧ rawD_1 (5) ≤ (7547828143396 : ℝ) / 1000000000000 := by
  unfold rawD_1 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawD_1_200_bounds :
    (220417516747145 : ℝ) / 1000000000000 ≤ rawD_1 (200) ∧ rawD_1 (200) ≤ (220417516747148 : ℝ) / 1000000000000 := by
  unfold rawD_1 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawPlus4_0_1_10_bounds :
    (-4966863590353 : ℝ) / 1000000000000 ≤ rawPlus4_0 ((1 / 10)) ∧ rawPlus4_0 ((1 / 10)) ≤ (-4966863590352 : ℝ) / 1000000000000 := by
  unfold rawPlus4_0 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawPlus4_0_5_bounds :
    (-24463994546678 : ℝ) / 1000000000000 ≤ rawPlus4_0 (5) ∧ rawPlus4_0 (5) ≤ (-24463994546676 : ℝ) / 1000000000000 := by
  unfold rawPlus4_0 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawPlus4_0_200_bounds :
    (754348946141618377 : ℝ) / 1000000000000 ≤ rawPlus4_0 (200) ∧ rawPlus4_0 (200) ≤ (754348946141620947 : ℝ) / 1000000000000 := by
  unfold rawPlus4_0 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawPlus4_1_1_10_bounds :
    (4088215529501 : ℝ) / 1000000000000 ≤ rawPlus4_1 ((1 / 10)) ∧ rawPlus4_1 ((1 / 10)) ≤ (4088215529502 : ℝ) / 1000000000000 := by
  unfold rawPlus4_1 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawPlus4_1_5_bounds :
    (7287794690352 : ℝ) / 1000000000000 ≤ rawPlus4_1 (5) ∧ rawPlus4_1 (5) ≤ (7287794690354 : ℝ) / 1000000000000 := by
  unfold rawPlus4_1 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawPlus4_1_200_bounds :
    (1539211696619488 : ℝ) / 1000000000000 ≤ rawPlus4_1 (200) ∧ rawPlus4_1 (200) ≤ (1539211696677565 : ℝ) / 1000000000000 := by
  unfold rawPlus4_1 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawPlus4_2_1_10_bounds :
    (1925528915232 : ℝ) / 1000000000000 ≤ rawPlus4_2 ((1 / 10)) ∧ rawPlus4_2 ((1 / 10)) ≤ (1925528915233 : ℝ) / 1000000000000 := by
  unfold rawPlus4_2 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawPlus4_2_5_bounds :
    (108719360489663 : ℝ) / 1000000000000 ≤ rawPlus4_2 (5) ∧ rawPlus4_2 (5) ≤ (108719360489664 : ℝ) / 1000000000000 := by
  unfold rawPlus4_2 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawPlus4_2_200_bounds :
    (1681167390017421040 : ℝ) / 1000000000000 ≤ rawPlus4_2 (200) ∧ rawPlus4_2 (200) ≤ (1681167390017520127 : ℝ) / 1000000000000 := by
  unfold rawPlus4_2 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawMinus4_0_1_10_bounds :
    (-3805629730136 : ℝ) / 1000000000000 ≤ rawMinus4_0 ((1 / 10)) ∧ rawMinus4_0 ((1 / 10)) ≤ (-3805629730135 : ℝ) / 1000000000000 := by
  unfold rawMinus4_0 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawMinus4_0_5_bounds :
    (23118786968938 : ℝ) / 1000000000000 ≤ rawMinus4_0 (5) ∧ rawMinus4_0 (5) ≤ (23118786968939 : ℝ) / 1000000000000 := by
  unfold rawMinus4_0 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawMinus4_0_200_bounds :
    (821026402328748468 : ℝ) / 1000000000000 ≤ rawMinus4_0 (200) ∧ rawMinus4_0 (200) ≤ (821026402328751344 : ℝ) / 1000000000000 := by
  unfold rawMinus4_0 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawMinus4_1_1_10_bounds :
    (3270603477504 : ℝ) / 1000000000000 ≤ rawMinus4_1 ((1 / 10)) ∧ rawMinus4_1 ((1 / 10)) ≤ (3270603477505 : ℝ) / 1000000000000 := by
  unfold rawMinus4_1 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawMinus4_1_5_bounds :
    (16404553600184 : ℝ) / 1000000000000 ≤ rawMinus4_1 (5) ∧ rawMinus4_1 (5) ≤ (16404553600188 : ℝ) / 1000000000000 := by
  unfold rawMinus4_1 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawMinus4_1_200_bounds :
    (36657557756469 : ℝ) / 1000000000000 ≤ rawMinus4_1 (200) ∧ rawMinus4_1 (200) ≤ (36657557816726 : ℝ) / 1000000000000 := by
  unfold rawMinus4_1 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawMinus4_2_1_10_bounds :
    (1925528915232 : ℝ) / 1000000000000 ≤ rawMinus4_2 ((1 / 10)) ∧ rawMinus4_2 ((1 / 10)) ≤ (1925528915233 : ℝ) / 1000000000000 := by
  unfold rawMinus4_2 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawMinus4_2_5_bounds :
    (108719360489663 : ℝ) / 1000000000000 ≤ rawMinus4_2 (5) ∧ rawMinus4_2 (5) ≤ (108719360489664 : ℝ) / 1000000000000 := by
  unfold rawMinus4_2 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawMinus4_2_200_bounds :
    (1681167390017421040 : ℝ) / 1000000000000 ≤ rawMinus4_2 (200) ∧ rawMinus4_2 (200) ≤ (1681167390017520127 : ℝ) / 1000000000000 := by
  unfold rawMinus4_2 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawC_0_1_10_bounds :
    (-580616930109 : ℝ) / 1000000000000 ≤ rawC_0 ((1 / 10)) ∧ rawC_0 ((1 / 10)) ≤ (-580616930108 : ℝ) / 1000000000000 := by
  unfold rawC_0 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawC_0_5_bounds :
    (-23791390757809 : ℝ) / 1000000000000 ≤ rawC_0 (5) ∧ rawC_0 (5) ≤ (-23791390757807 : ℝ) / 1000000000000 := by
  unfold rawC_0 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawC_0_200_bounds :
    (-33338728093565199 : ℝ) / 1000000000000 ≤ rawC_0 (200) ∧ rawC_0 (200) ≤ (-33338728093565045 : ℝ) / 1000000000000 := by
  unfold rawC_0 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawC_1_1_10_bounds :
    (408806025998 : ℝ) / 1000000000000 ≤ rawC_1 ((1 / 10)) ∧ rawC_1 ((1 / 10)) ≤ (408806025999 : ℝ) / 1000000000000 := by
  unfold rawC_1 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawC_1_5_bounds :
    (-4558379454917 : ℝ) / 1000000000000 ≤ rawC_1 (5) ∧ rawC_1 (5) ≤ (-4558379454916 : ℝ) / 1000000000000 := by
  unfold rawC_1 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

lemma rawC_1_200_bounds :
    (751277069430419 : ℝ) / 1000000000000 ≤ rawC_1 (200) ∧ rawC_1 (200) ≤ (751277069431510 : ℝ) / 1000000000000 := by
  unfold rawC_1 r2
  norm_num
  constructor <;> nlinarith [sqrt2_lo_C, sqrt2_hi_C]

end
end Sphere.Work.M547C
