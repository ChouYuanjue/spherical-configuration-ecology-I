import SphereWork.M547.RawBoundsC
import SphereWork.M547.IVExtra

namespace Sphere.Work.M547C
noncomputable section
open Sphere Sphere.Tasks
open Sphere.Work.M547

def ivH_01 : IV := ivRaw3 (ivIf12 (-2704079864181) (-2704079864180)) (ivIf12 (696321821625) (696321821626)) (ivIf12 (2198794942583) (2198794942584)) (3961722547167, 3961722549474) (4084833034981, 4084833037357)
lemma ivH_01_mem : InIV ivH_01 (rawH2 (1 / 10)) := by
  simpa [ivH_01] using rawH2_1_10_mem

def ivU_01 : IV := ivRaw3 (ivIf12 (-1374396198955) (-1374396198954)) (ivIf12 (1326255589715) (1326255589716)) (ivIf12 (962764457616) (962764457617)) (3961722547167, 3961722549474) (4084833034981, 4084833037357)
lemma ivU_01_mem : InIV ivU_01 (rawU (1 / 10)) := by
  simpa [ivU_01] using rawU_1_10_mem

def ivP_01 : IV := ivRaw3 (ivIf12 (-2405779603408) (-2405779603407)) (ivIf12 (1480614560919) (1480614560920)) (ivIf12 (1925528915232) (1925528915233)) (3961722547167, 3961722549474) (4084833034981, 4084833037357)
lemma ivP_01_mem : InIV ivP_01 (rawP4 (1 / 10)) := by
  simpa [ivP_01] using rawP4_1_10_mem

def ivD_01 : IV := ivRaw2 (ivIf12 (-1980467056837) (-1980467056836)) (ivIf12 (2198794942583) (2198794942584)) (3961722547167, 3961722549474)
lemma ivD_01_mem : InIV ivD_01 (rawD (1 / 10)) := by
  simpa [ivD_01] using rawD_1_10_mem

def ivC_01 : IV := ivRaw2 (ivIf12 (-580616930109) (-580616930108)) (ivIf12 (408806025998) (408806025999)) (3961722547167, 3961722549474)
lemma ivC_01_mem : InIV ivC_01 (rawC (1 / 10)) := by
  simpa [ivC_01] using rawC_1_10_mem

def ivH_5 : IV := ivRaw3 (ivIf12 (1192976410667) (1192976410668)) (ivIf12 (811040447386) (811040447387)) (ivIf12 (7547828143395) (7547828143396)) (23684912615, 23684912630) (109391711200, 109391711264)
lemma ivH_5_mem : InIV ivH_5 (rawH2 (5)) := by
  simpa [ivH_5] using rawH2_5_mem

def ivU_5 : IV := ivRaw3 (ivIf12 (-13319631197) (-13319631196)) (ivIf12 (1056756662774) (1056756662775)) (ivIf12 (54359680244831) (54359680244832)) (23684912615, 23684912630) (109391711200, 109391711264)
lemma ivU_5_mem : InIV ivU_5 (rawU (5)) := by
  simpa [ivU_5] using rawU_5_mem

def ivP_5 : IV := ivRaw3 (ivIf12 (-4041169932846) (-4041169932845)) (ivIf12 (4298346001872) (4298346001875)) (ivIf12 (108719360489663) (108719360489664)) (23684912615, 23684912630) (109391711200, 109391711264)
lemma ivP_5_mem : InIV ivP_5 (rawP4 (5)) := by
  simpa [ivP_5] using rawP4_5_mem

def ivD_5 : IV := ivRaw2 (ivIf12 (3368566143975) (3368566143977)) (ivIf12 (7547828143395) (7547828143396)) (23684912615, 23684912630)
lemma ivD_5_mem : InIV ivD_5 (rawD (5)) := by
  simpa [ivD_5] using rawD_5_mem

def ivC_5 : IV := ivRaw2 (ivIf12 (-23791390757809) (-23791390757807)) (ivIf12 (-4558379454917) (-4558379454916)) (23684912615, 23684912630)
lemma ivC_5_mem : InIV ivC_5 (rawC (5)) := by
  simpa [ivC_5] using rawC_5_mem

def ivH_200 : IV := ivRaw3 (ivIf12 (156279909797464) (156279909797465)) (ivIf12 (5376373513401) (5376373513405)) (ivIf12 (220417516747145) (220417516747148)) (0, 1) (0, 1)
lemma ivH_200_mem : InIV ivH_200 (rawH2 (200)) := by
  simpa [ivH_200] using rawH2_200_mem

def ivU_200 : IV := ivRaw3 (ivIf12 (94621487100650621) (94621487100650951)) (ivIf12 (160793628607381) (160793628614840)) (ivIf12 (840583695008710520) (840583695008760064)) (0, 1) (0, 1)
lemma ivU_200_mem : InIV ivU_200 (rawU (200)) := by
  simpa [ivU_200] using rawU_200_mem

def ivP_200 : IV := ivRaw3 (ivIf12 (787471435980435695) (787471435980438420)) (ivIf12 (567517110440834) (567517110499998)) (ivIf12 (1681167390017421040) (1681167390017520127)) (0, 1) (0, 1)
lemma ivP_200_mem : InIV ivP_200 (rawP4 (200)) := by
  simpa [ivP_200] using rawP4_200_mem

def ivD_200 : IV := ivRaw2 (ivIf12 (216238254747725) (216238254747728)) (ivIf12 (220417516747145) (220417516747148)) (0, 1)
lemma ivD_200_mem : InIV ivD_200 (rawD (200)) := by
  simpa [ivD_200] using rawD_200_mem

def ivC_200 : IV := ivRaw2 (ivIf12 (-33338728093565199) (-33338728093565045)) (ivIf12 (751277069430419) (751277069431510)) (0, 1)
lemma ivC_200_mem : InIV ivC_200 (rawC (200)) := by
  simpa [ivC_200] using rawC_200_mem


def ivMix3 (R0 R1 R2 C1 C2 : IV) : IV :=
  ivAdd (ivAdd R0 (ivMul C1 R1)) (ivMul C2 R2)

lemma inIV_ivMix3 {R0 R1 R2 C1 C2 : IV} {x0 x1 x2 c1 c2 : ℝ}
    (h0 : InIV R0 x0) (h1 : InIV R1 x1) (h2 : InIV R2 x2)
    (hc1 : InIV C1 c1) (hc2 : InIV C2 c2) :
    InIV (ivMix3 R0 R1 R2 C1 C2) (x0 + c1 * x1 + c2 * x2) := by
  unfold ivMix3
  exact inIV_ivAdd (inIV_ivAdd h0 (inIV_ivMul hc1 h1)) (inIV_ivMul hc2 h2)

def coeff5I (pn pd : ℕ) : IV :=
  ivDivPos (ivMul (ivRat ((pd : ℤ) - (pn : ℤ)) (pd : ℕ)) (ivNeg ivH_01)) ivH_5

def coeff200I (pn pd : ℕ) : IV :=
  ivDivPos (ivMul (ivRat (pn : ℤ) (pd : ℕ)) (ivNeg ivH_01)) ivH_200

lemma ivH_5_pos : 0 < ivH_5.1 := by decide +kernel
lemma ivH_200_pos : 0 < ivH_200.1 := by decide +kernel

lemma coeff5I_mem (pn pd : ℕ) (hpd : 0 < pd) :
    InIV (coeff5I pn pd) ((((pd : ℝ) - (pn : ℝ)) / (pd : ℝ)) * (-rawH2 (1 / 10)) / rawH2 5) := by
  unfold coeff5I
  have hr : InIV (ivRat ((pd : ℤ) - (pn : ℤ)) pd) (((pd : ℝ) - (pn : ℝ)) / (pd : ℝ)) := by
    have h := inIV_ivRat (p := ((pd : ℤ) - (pn : ℤ))) (q := pd) hpd
    simpa using h
  have hnum := inIV_ivMul hr (inIV_ivNeg ivH_01_mem)
  simpa [div_eq_mul_inv] using inIV_ivDivPos hnum ivH_5_mem ivH_5_pos

lemma coeff200I_mem (pn pd : ℕ) (hpd : 0 < pd) :
    InIV (coeff200I pn pd) (((pn : ℝ) / (pd : ℝ)) * (-rawH2 (1 / 10)) / rawH2 200) := by
  unfold coeff200I
  have hr : InIV (ivRat (pn : ℤ) pd) ((pn : ℝ) / (pd : ℝ)) := by
    have h := inIV_ivRat (p := (pn : ℤ)) (q := pd) hpd
    simpa using h
  have hnum := inIV_ivMul hr (inIV_ivNeg ivH_01_mem)
  simpa [div_eq_mul_inv] using inIV_ivDivPos hnum ivH_200_mem ivH_200_pos

def ivU_mix (pn pd : ℕ) : IV :=
  ivMix3 ivU_01 ivU_5 ivU_200 (coeff5I pn pd) (coeff200I pn pd)
def ivP4_mix (pn pd : ℕ) : IV :=
  ivMix3 ivP_01 ivP_5 ivP_200 (coeff5I pn pd) (coeff200I pn pd)
def ivD_mix (pn pd : ℕ) : IV :=
  ivMix3 ivD_01 ivD_5 ivD_200 (coeff5I pn pd) (coeff200I pn pd)
def ivC_mix (pn pd : ℕ) : IV :=
  ivMix3 ivC_01 ivC_5 ivC_200 (coeff5I pn pd) (coeff200I pn pd)

lemma ivU_mix_mem (pn pd : ℕ) (hpd : 0 < pd) :
    InIV (ivU_mix pn pd) (rawU (1 / 10) + ((((pd : ℝ) - (pn : ℝ)) / (pd : ℝ)) * (-rawH2 (1 / 10)) / rawH2 5) * rawU 5
      + (((pn : ℝ) / (pd : ℝ)) * (-rawH2 (1 / 10)) / rawH2 200) * rawU 200) := by
  unfold ivU_mix
  exact inIV_ivMix3 ivU_01_mem ivU_5_mem ivU_200_mem (coeff5I_mem pn pd hpd) (coeff200I_mem pn pd hpd)

lemma ivP4_mix_mem (pn pd : ℕ) (hpd : 0 < pd) :
    InIV (ivP4_mix pn pd) (rawP4 (1 / 10) + ((((pd : ℝ) - (pn : ℝ)) / (pd : ℝ)) * (-rawH2 (1 / 10)) / rawH2 5) * rawP4 5
      + (((pn : ℝ) / (pd : ℝ)) * (-rawH2 (1 / 10)) / rawH2 200) * rawP4 200) := by
  unfold ivP4_mix
  exact inIV_ivMix3 ivP_01_mem ivP_5_mem ivP_200_mem (coeff5I_mem pn pd hpd) (coeff200I_mem pn pd hpd)

lemma ivD_mix_mem (pn pd : ℕ) (hpd : 0 < pd) :
    InIV (ivD_mix pn pd) (rawD (1 / 10) + ((((pd : ℝ) - (pn : ℝ)) / (pd : ℝ)) * (-rawH2 (1 / 10)) / rawH2 5) * rawD 5
      + (((pn : ℝ) / (pd : ℝ)) * (-rawH2 (1 / 10)) / rawH2 200) * rawD 200) := by
  unfold ivD_mix
  exact inIV_ivMix3 ivD_01_mem ivD_5_mem ivD_200_mem (coeff5I_mem pn pd hpd) (coeff200I_mem pn pd hpd)

lemma ivC_mix_mem (pn pd : ℕ) (hpd : 0 < pd) :
    InIV (ivC_mix pn pd) (rawC (1 / 10) + ((((pd : ℝ) - (pn : ℝ)) / (pd : ℝ)) * (-rawH2 (1 / 10)) / rawH2 5) * rawC 5
      + (((pn : ℝ) / (pd : ℝ)) * (-rawH2 (1 / 10)) / rawH2 200) * rawC 200) := by
  unfold ivC_mix
  exact inIV_ivMix3 ivC_01_mem ivC_5_mem ivC_200_mem (coeff5I_mem pn pd hpd) (coeff200I_mem pn pd hpd)

end
end Sphere.Work.M547C

