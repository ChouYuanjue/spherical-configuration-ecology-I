import SphereWork.M547.IntervalDataC

namespace Sphere.Work.M547C
noncomputable section
open Sphere Sphere.Tasks
open Sphere.Work.M547

def mixC5 (pn pd : ℕ) : ℝ :=
  ((((pd : ℝ) - (pn : ℝ)) / (pd : ℝ)) * (-rawH2 (1 / 10)) / rawH2 5)
def mixC200 (pn pd : ℕ) : ℝ :=
  (((pn : ℝ) / (pd : ℝ)) * (-rawH2 (1 / 10)) / rawH2 200)
def mixUval (pn pd : ℕ) : ℝ :=
  rawU (1 / 10) + mixC5 pn pd * rawU 5 + mixC200 pn pd * rawU 200
def mixP4val (pn pd : ℕ) : ℝ :=
  rawP4 (1 / 10) + mixC5 pn pd * rawP4 5 + mixC200 pn pd * rawP4 200
def mixDval (pn pd : ℕ) : ℝ :=
  rawD (1 / 10) + mixC5 pn pd * rawD 5 + mixC200 pn pd * rawD 200
def mixCval (pn pd : ℕ) : ℝ :=
  rawC (1 / 10) + mixC5 pn pd * rawC 5 + mixC200 pn pd * rawC 200

lemma ivU_mix_mem' (pn pd : ℕ) (hpd : 0 < pd) :
    InIV (ivU_mix pn pd) (mixUval pn pd) := by
  simpa [mixUval, mixC5, mixC200] using ivU_mix_mem pn pd hpd
lemma ivP4_mix_mem' (pn pd : ℕ) (hpd : 0 < pd) :
    InIV (ivP4_mix pn pd) (mixP4val pn pd) := by
  simpa [mixP4val, mixC5, mixC200] using ivP4_mix_mem pn pd hpd
lemma ivD_mix_mem' (pn pd : ℕ) (hpd : 0 < pd) :
    InIV (ivD_mix pn pd) (mixDval pn pd) := by
  simpa [mixDval, mixC5, mixC200] using ivD_mix_mem pn pd hpd
lemma ivC_mix_mem' (pn pd : ℕ) (hpd : 0 < pd) :
    InIV (ivC_mix pn pd) (mixCval pn pd) := by
  simpa [mixCval, mixC5, mixC200] using ivC_mix_mem pn pd hpd

def ivV_mix (pn pd : ℕ) : IV :=
  ivSub (ivP4_mix pn pd) (ivScale (ivU_mix pn pd) 2)
def ivRatio_mix (pn pd : ℕ) : IV :=
  ivDivPos (ivSq (ivC_mix pn pd)) (ivScale (ivD_mix pn pd) 4)
def ivR_mix (pn pd : ℕ) : IV :=
  ivSub (ivV_mix pn pd) (ivRatio_mix pn pd)

lemma ivV_mix_mem (pn pd : ℕ) (hpd : 0 < pd) :
    InIV (ivV_mix pn pd) (mixP4val pn pd - 2 * mixUval pn pd) := by
  unfold ivV_mix
  exact inIV_ivSub (ivP4_mix_mem' pn pd hpd) (inIV_ivScale 2 (ivU_mix_mem' pn pd hpd))

lemma ivRatio_mix_mem (pn pd : ℕ) (hpd : 0 < pd)
    (hDpos : 0 < (ivScale (ivD_mix pn pd) 4).1) :
    InIV (ivRatio_mix pn pd) ((mixCval pn pd) ^ 2 / (4 * mixDval pn pd)) := by
  unfold ivRatio_mix
  exact inIV_ivDivPos (inIV_ivSq (ivC_mix_mem' pn pd hpd))
    (inIV_ivScale 4 (ivD_mix_mem' pn pd hpd)) hDpos

lemma ivR_mix_mem (pn pd : ℕ) (hpd : 0 < pd)
    (hDpos : 0 < (ivScale (ivD_mix pn pd) 4).1) :
    InIV (ivR_mix pn pd) (mixP4val pn pd - 2 * mixUval pn pd -
      (mixCval pn pd) ^ 2 / (4 * mixDval pn pd)) := by
  unfold ivR_mix
  exact inIV_ivSub (ivV_mix_mem pn pd hpd) (ivRatio_mix_mem pn pd hpd hDpos)

def ivA_mix (pn pd : ℕ) : IV :=
  ivDivNat (ivAdd (ivScale (ivU_mix pn pd) 2) (ivR_mix pn pd)) 16
def ivB_mix (pn pd : ℕ) : IV :=
  ivDivNat (ivSub (ivScale (ivU_mix pn pd) 12) (ivScale (ivR_mix pn pd) 2)) 16

lemma ivA_mix_mem (pn pd : ℕ) (hpd : 0 < pd)
    (hDpos : 0 < (ivScale (ivD_mix pn pd) 4).1) :
    InIV (ivA_mix pn pd) ((2 * mixUval pn pd +
      (mixP4val pn pd - 2 * mixUval pn pd - (mixCval pn pd) ^ 2 / (4 * mixDval pn pd))) / 16) := by
  unfold ivA_mix
  exact inIV_ivDivNat (by decide : 0 < 16)
    (inIV_ivAdd (inIV_ivScale 2 (ivU_mix_mem' pn pd hpd)) (ivR_mix_mem pn pd hpd hDpos))

lemma ivB_mix_mem (pn pd : ℕ) (hpd : 0 < pd)
    (hDpos : 0 < (ivScale (ivD_mix pn pd) 4).1) :
    InIV (ivB_mix pn pd) ((12 * mixUval pn pd - 2 *
      (mixP4val pn pd - 2 * mixUval pn pd - (mixCval pn pd) ^ 2 / (4 * mixDval pn pd))) / 16) := by
  unfold ivB_mix
  exact inIV_ivDivNat (by decide : 0 < 16)
    (inIV_ivSub (inIV_ivScale 12 (ivU_mix_mem' pn pd hpd))
      (inIV_ivScale 2 (ivR_mix_mem pn pd hpd hDpos)))

lemma ivD_mix_20_pos : 0 < (ivScale (ivD_mix 1 20) 4).1 := by decide +kernel
lemma ivD_mix_5_pos : 0 < (ivScale (ivD_mix 1 5) 4).1 := by decide +kernel

lemma ivA_mix_20_eq : ivA_mix 1 20 = ((1504061940422 : ℤ), (1504062318476 : ℤ)) := by decide +kernel
lemma ivB_mix_20_eq : ivB_mix 1 20 = ((4886014203053 : ℤ), (4886015106985 : ℤ)) := by decide +kernel
lemma ivA_mix_5_eq : ivA_mix 1 5 = ((5647269363433 : ℤ), (5647270718454 : ℤ)) := by decide +kernel
lemma ivB_mix_5_eq : ivB_mix 1 5 = ((10411453506739 : ℤ), (10411456695290 : ℤ)) := by decide +kernel

end
end Sphere.Work.M547C

namespace Sphere.Work.M547C
noncomputable section
open Sphere Sphere.Tasks
open Sphere.Work.M547

def mixRval (pn pd : ℕ) : ℝ :=
  (mixP4val pn pd - 2 * mixUval pn pd) -
    (mixCval pn pd) ^ 2 / (4 * mixDval pn pd)
def mixAval (pn pd : ℕ) : ℝ := (2 * mixUval pn pd + mixRval pn pd) / 16
def mixBval (pn pd : ℕ) : ℝ := (12 * mixUval pn pd - 2 * mixRval pn pd) / 16

lemma ivA_mix_mem' (pn pd : ℕ) (hpd : 0 < pd)
    (hDpos : 0 < (ivScale (ivD_mix pn pd) 4).1) :
    InIV (ivA_mix pn pd) (mixAval pn pd) := by
  simpa [mixAval, mixRval] using ivA_mix_mem pn pd hpd hDpos

lemma ivB_mix_mem' (pn pd : ℕ) (hpd : 0 < pd)
    (hDpos : 0 < (ivScale (ivD_mix pn pd) 4).1) :
    InIV (ivB_mix pn pd) (mixBval pn pd) := by
  simpa [mixBval, mixRval] using ivB_mix_mem pn pd hpd hDpos

lemma mixAval_20_bounds :
    (0.34198 : ℝ) < mixAval 1 20 ∧ mixAval 1 20 < 0.34199 := by
  have hA0 := ivA_mix_mem' 1 20 (by norm_num) ivD_mix_20_pos
  have hA : InIV ((1504061940422 : ℤ), (1504062318476 : ℤ)) (mixAval 1 20) := by
    simpa [ivA_mix_20_eq] using hA0
  have hA := bounds_of_inIV hA
  have hlo : (0.34198 : ℝ) < (1504061940422 : ℝ) / (S_nat : ℝ) := by
    norm_num [S_nat]
  have hhi : (1504062318476 : ℝ) / (S_nat : ℝ) < 0.34199 := by
    norm_num [S_nat]
  exact ⟨hlo.trans_le hA.1, hA.2.trans_lt hhi⟩

lemma mixBval_20_bounds :
    (1.11095 : ℝ) < mixBval 1 20 ∧ mixBval 1 20 < 1.11096 := by
  have hB0 := ivB_mix_mem' 1 20 (by norm_num) ivD_mix_20_pos
  have hB : InIV ((4886014203053 : ℤ), (4886015106985 : ℤ)) (mixBval 1 20) := by
    simpa [ivB_mix_20_eq] using hB0
  have hB := bounds_of_inIV hB
  have hlo : (1.11095 : ℝ) < (4886014203053 : ℝ) / (S_nat : ℝ) := by
    norm_num [S_nat]
  have hhi : (4886015106985 : ℝ) / (S_nat : ℝ) < 1.11096 := by
    norm_num [S_nat]
  exact ⟨hlo.trans_le hB.1, hB.2.trans_lt hhi⟩

lemma mixAval_5_bounds :
    (1.28404 : ℝ) < mixAval 1 5 ∧ mixAval 1 5 < 1.28405 := by
  have hA0 := ivA_mix_mem' 1 5 (by norm_num) ivD_mix_5_pos
  have hA : InIV ((5647269363433 : ℤ), (5647270718454 : ℤ)) (mixAval 1 5) := by
    simpa [ivA_mix_5_eq] using hA0
  have hA := bounds_of_inIV hA
  have hlo : (1.28404 : ℝ) < (5647269363433 : ℝ) / (S_nat : ℝ) := by
    norm_num [S_nat]
  have hhi : (5647270718454 : ℝ) / (S_nat : ℝ) < 1.28405 := by
    norm_num [S_nat]
  exact ⟨hlo.trans_le hA.1, hA.2.trans_lt hhi⟩

lemma mixBval_5_bounds :
    (2.36729 : ℝ) < mixBval 1 5 ∧ mixBval 1 5 < 2.36730 := by
  have hB0 := ivB_mix_mem' 1 5 (by norm_num) ivD_mix_5_pos
  have hB : InIV ((10411453506739 : ℤ), (10411456695290 : ℤ)) (mixBval 1 5) := by
    simpa [ivB_mix_5_eq] using hB0
  have hB := bounds_of_inIV hB
  have hlo : (2.36729 : ℝ) < (10411453506739 : ℝ) / (S_nat : ℝ) := by
    norm_num [S_nat]
  have hhi : (10411456695290 : ℝ) / (S_nat : ℝ) < 2.36730 := by
    norm_num [S_nat]
  exact ⟨hlo.trans_le hB.1, hB.2.trans_lt hhi⟩

end
end Sphere.Work.M547C
