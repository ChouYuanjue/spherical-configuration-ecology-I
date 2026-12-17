import SphereWork.M547.CoefBoundsC
import SphereWork.M547.IVExtra

namespace Sphere.Work.M547C
noncomputable section
open Sphere Sphere.Tasks
open Sphere.Work.M547

lemma exp1_1_10_mem : InIV ((3961722547167 : ℤ), (3961722549474 : ℤ)) (exp1 (1 / 10)) := by
  unfold exp1
  exact inIV_of_rat_bounds (l := 3961722547167) (u := 3961722549474) (by simpa using exp1_01_bounds.1) (by simpa using exp1_01_bounds.2)

lemma exp2_1_10_mem : InIV ((4084833034981 : ℤ), (4084833037357 : ℤ)) (exp2 (1 / 10)) := by
  unfold exp2
  exact inIV_of_rat_bounds (l := 4084833034981) (u := 4084833037357) (by simpa using exp2_01_bounds.1) (by simpa using exp2_01_bounds.2)

lemma exp1_5_mem : InIV ((23684912615 : ℤ), (23684912630 : ℤ)) (exp1 (5)) := by
  unfold exp1
  exact inIV_of_rat_bounds (l := 23684912615) (u := 23684912630) (by simpa using exp1_5_bounds.1) (by simpa using exp1_5_bounds.2)

lemma exp2_5_mem : InIV ((109391711200 : ℤ), (109391711264 : ℤ)) (exp2 (5)) := by
  unfold exp2
  exact inIV_of_rat_bounds (l := 109391711200) (u := 109391711264) (by simpa using exp2_5_bounds.1) (by simpa using exp2_5_bounds.2)

lemma exp1_200_mem : InIV ((0 : ℤ), (1 : ℤ)) (exp1 (200)) := by
  unfold exp1
  exact inIV_of_rat_bounds (l := 0) (u := 1) (by simpa using exp1_200_bounds.1) (by simpa using exp1_200_bounds.2)

lemma exp2_200_mem : InIV ((0 : ℤ), (1 : ℤ)) (exp2 (200)) := by
  unfold exp2
  exact inIV_of_rat_bounds (l := 0) (u := 1) (by simpa using exp2_200_bounds.1) (by simpa using exp2_200_bounds.2)

lemma rawH2_1_10_mem : InIV (ivRaw3 (ivIf12 (-2704079864181) (-2704079864180)) (ivIf12 (696321821625) (696321821626)) (ivIf12 (2198794942583) (2198794942584)) (3961722547167, 3961722549474) (4084833034981, 4084833037357)) (rawH2 (1 / 10)) := by
  unfold rawH2
  exact inIV_ivRaw3 (inIV_ivIf12 (-2704079864181) (-2704079864180) (by simpa using rawH2_0_1_10_bounds)) (inIV_ivIf12 (696321821625) (696321821626) (by simpa using rawH2_1_1_10_bounds)) (inIV_ivIf12 (2198794942583) (2198794942584) (by simpa using rawH2_2_1_10_bounds)) exp1_1_10_mem exp2_1_10_mem

lemma rawH2_5_mem : InIV (ivRaw3 (ivIf12 (1192976410667) (1192976410668)) (ivIf12 (811040447386) (811040447387)) (ivIf12 (7547828143395) (7547828143396)) (23684912615, 23684912630) (109391711200, 109391711264)) (rawH2 (5)) := by
  unfold rawH2
  exact inIV_ivRaw3 (inIV_ivIf12 (1192976410667) (1192976410668) (by simpa using rawH2_0_5_bounds)) (inIV_ivIf12 (811040447386) (811040447387) (by simpa using rawH2_1_5_bounds)) (inIV_ivIf12 (7547828143395) (7547828143396) (by simpa using rawH2_2_5_bounds)) exp1_5_mem exp2_5_mem

lemma rawH2_200_mem : InIV (ivRaw3 (ivIf12 (156279909797464) (156279909797465)) (ivIf12 (5376373513401) (5376373513405)) (ivIf12 (220417516747145) (220417516747148)) (0, 1) (0, 1)) (rawH2 (200)) := by
  unfold rawH2
  exact inIV_ivRaw3 (inIV_ivIf12 (156279909797464) (156279909797465) (by simpa using rawH2_0_200_bounds)) (inIV_ivIf12 (5376373513401) (5376373513405) (by simpa using rawH2_1_200_bounds)) (inIV_ivIf12 (220417516747145) (220417516747148) (by simpa using rawH2_2_200_bounds)) exp1_200_mem exp2_200_mem

lemma rawU_1_10_mem : InIV (ivRaw3 (ivIf12 (-1374396198955) (-1374396198954)) (ivIf12 (1326255589715) (1326255589716)) (ivIf12 (962764457616) (962764457617)) (3961722547167, 3961722549474) (4084833034981, 4084833037357)) (rawU (1 / 10)) := by
  unfold rawU
  exact inIV_ivRaw3 (inIV_ivIf12 (-1374396198955) (-1374396198954) (by simpa using rawU_0_1_10_bounds)) (inIV_ivIf12 (1326255589715) (1326255589716) (by simpa using rawU_1_1_10_bounds)) (inIV_ivIf12 (962764457616) (962764457617) (by simpa using rawU_2_1_10_bounds)) exp1_1_10_mem exp2_1_10_mem

lemma rawU_5_mem : InIV (ivRaw3 (ivIf12 (-13319631197) (-13319631196)) (ivIf12 (1056756662774) (1056756662775)) (ivIf12 (54359680244831) (54359680244832)) (23684912615, 23684912630) (109391711200, 109391711264)) (rawU (5)) := by
  unfold rawU
  exact inIV_ivRaw3 (inIV_ivIf12 (-13319631197) (-13319631196) (by simpa using rawU_0_5_bounds)) (inIV_ivIf12 (1056756662774) (1056756662775) (by simpa using rawU_1_5_bounds)) (inIV_ivIf12 (54359680244831) (54359680244832) (by simpa using rawU_2_5_bounds)) exp1_5_mem exp2_5_mem

lemma rawU_200_mem : InIV (ivRaw3 (ivIf12 (94621487100650621) (94621487100650951)) (ivIf12 (160793628607381) (160793628614840)) (ivIf12 (840583695008710520) (840583695008760064)) (0, 1) (0, 1)) (rawU (200)) := by
  unfold rawU
  exact inIV_ivRaw3 (inIV_ivIf12 (94621487100650621) (94621487100650951) (by simpa using rawU_0_200_bounds)) (inIV_ivIf12 (160793628607381) (160793628614840) (by simpa using rawU_1_200_bounds)) (inIV_ivIf12 (840583695008710520) (840583695008760064) (by simpa using rawU_2_200_bounds)) exp1_200_mem exp2_200_mem

lemma rawP4_1_10_mem : InIV (ivRaw3 (ivIf12 (-2405779603408) (-2405779603407)) (ivIf12 (1480614560919) (1480614560920)) (ivIf12 (1925528915232) (1925528915233)) (3961722547167, 3961722549474) (4084833034981, 4084833037357)) (rawP4 (1 / 10)) := by
  unfold rawP4
  exact inIV_ivRaw3 (inIV_ivIf12 (-2405779603408) (-2405779603407) (by simpa using rawP4_0_1_10_bounds)) (inIV_ivIf12 (1480614560919) (1480614560920) (by simpa using rawP4_1_1_10_bounds)) (inIV_ivIf12 (1925528915232) (1925528915233) (by simpa using rawP4_2_1_10_bounds)) exp1_1_10_mem exp2_1_10_mem

lemma rawP4_5_mem : InIV (ivRaw3 (ivIf12 (-4041169932846) (-4041169932845)) (ivIf12 (4298346001872) (4298346001875)) (ivIf12 (108719360489663) (108719360489664)) (23684912615, 23684912630) (109391711200, 109391711264)) (rawP4 (5)) := by
  unfold rawP4
  exact inIV_ivRaw3 (inIV_ivIf12 (-4041169932846) (-4041169932845) (by simpa using rawP4_0_5_bounds)) (inIV_ivIf12 (4298346001872) (4298346001875) (by simpa using rawP4_1_5_bounds)) (inIV_ivIf12 (108719360489663) (108719360489664) (by simpa using rawP4_2_5_bounds)) exp1_5_mem exp2_5_mem

lemma rawP4_200_mem : InIV (ivRaw3 (ivIf12 (787471435980435695) (787471435980438420)) (ivIf12 (567517110440834) (567517110499998)) (ivIf12 (1681167390017421040) (1681167390017520127)) (0, 1) (0, 1)) (rawP4 (200)) := by
  unfold rawP4
  exact inIV_ivRaw3 (inIV_ivIf12 (787471435980435695) (787471435980438420) (by simpa using rawP4_0_200_bounds)) (inIV_ivIf12 (567517110440834) (567517110499998) (by simpa using rawP4_1_200_bounds)) (inIV_ivIf12 (1681167390017421040) (1681167390017520127) (by simpa using rawP4_2_200_bounds)) exp1_200_mem exp2_200_mem

lemma rawD_1_10_mem : InIV (ivRaw2 (ivIf12 (-1980467056837) (-1980467056836)) (ivIf12 (2198794942583) (2198794942584)) (3961722547167, 3961722549474)) (rawD (1 / 10)) := by
  unfold rawD
  exact inIV_ivRaw2 (inIV_ivIf12 (-1980467056837) (-1980467056836) (by simpa using rawD_0_1_10_bounds)) (inIV_ivIf12 (2198794942583) (2198794942584) (by simpa using rawD_1_1_10_bounds)) exp1_1_10_mem

lemma rawD_5_mem : InIV (ivRaw2 (ivIf12 (3368566143975) (3368566143977)) (ivIf12 (7547828143395) (7547828143396)) (23684912615, 23684912630)) (rawD (5)) := by
  unfold rawD
  exact inIV_ivRaw2 (inIV_ivIf12 (3368566143975) (3368566143977) (by simpa using rawD_0_5_bounds)) (inIV_ivIf12 (7547828143395) (7547828143396) (by simpa using rawD_1_5_bounds)) exp1_5_mem

lemma rawD_200_mem : InIV (ivRaw2 (ivIf12 (216238254747725) (216238254747728)) (ivIf12 (220417516747145) (220417516747148)) (0, 1)) (rawD (200)) := by
  unfold rawD
  exact inIV_ivRaw2 (inIV_ivIf12 (216238254747725) (216238254747728) (by simpa using rawD_0_200_bounds)) (inIV_ivIf12 (220417516747145) (220417516747148) (by simpa using rawD_1_200_bounds)) exp1_200_mem

lemma rawC_1_10_mem : InIV (ivRaw2 (ivIf12 (-580616930109) (-580616930108)) (ivIf12 (408806025998) (408806025999)) (3961722547167, 3961722549474)) (rawC (1 / 10)) := by
  unfold rawC
  exact inIV_ivRaw2 (inIV_ivIf12 (-580616930109) (-580616930108) (by simpa using rawC_0_1_10_bounds)) (inIV_ivIf12 (408806025998) (408806025999) (by simpa using rawC_1_1_10_bounds)) exp1_1_10_mem

lemma rawC_5_mem : InIV (ivRaw2 (ivIf12 (-23791390757809) (-23791390757807)) (ivIf12 (-4558379454917) (-4558379454916)) (23684912615, 23684912630)) (rawC (5)) := by
  unfold rawC
  exact inIV_ivRaw2 (inIV_ivIf12 (-23791390757809) (-23791390757807) (by simpa using rawC_0_5_bounds)) (inIV_ivIf12 (-4558379454917) (-4558379454916) (by simpa using rawC_1_5_bounds)) exp1_5_mem

lemma rawC_200_mem : InIV (ivRaw2 (ivIf12 (-33338728093565199) (-33338728093565045)) (ivIf12 (751277069430419) (751277069431510)) (0, 1)) (rawC (200)) := by
  unfold rawC
  exact inIV_ivRaw2 (inIV_ivIf12 (-33338728093565199) (-33338728093565045) (by simpa using rawC_0_200_bounds)) (inIV_ivIf12 (751277069430419) (751277069431510) (by simpa using rawC_1_200_bounds)) exp1_200_mem

end
end Sphere.Work.M547C
