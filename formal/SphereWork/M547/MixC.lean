import SphereWork.M547.EvalRawC

namespace Sphere.Work.M547C
noncomputable section
open scoped BigOperators RealInnerProductSpace
open Sphere Sphere.Tasks

def mixF (c0 c1 c2 s0 s1 s2 : ℝ) : ℝ → ℝ :=
  fun t => c0 * scaledAtom s0 t + c1 * scaledAtom s1 t + c2 * scaledAtom s2 t

lemma energy_lin3 (c0 c1 c2 s0 s1 s2 : ℝ) (X : Points 8) :
    Energy (dot (mixF c0 c1 c2 s0 s1 s2)) X =
      c0 * Energy (dot (scaledAtom s0)) X +
      c1 * Energy (dot (scaledAtom s1)) X +
      c2 * Energy (dot (scaledAtom s2)) X := by
  unfold Energy dot mixF
  simp only [Finset.sum_add_distrib, Finset.mul_sum]

lemma linear3_deriv2 (s0 s1 s2 c0 c1 c2 cu cv b cc : ℝ) :
    iteratedDeriv 2 (fun x => Energy (dot (mixF c0 c1 c2 s0 s1 s2))
      (inHalf codeQ (cu * x) (cv * x) (b * x + cc * x ^ 2))) 0 =
      c0 * (curveEnergyJet s0 cu cv b cc).c2 + c1 * (curveEnergyJet s1 cu cv b cc).c2 +
        c2 * (curveEnergyJet s2 cu cv b cc).c2 := by
  obtain ⟨J0, h02, h04⟩ := curveEnergyJet_sound s0 cu cv b cc
  obtain ⟨J1, h12, h14⟩ := curveEnergyJet_sound s1 cu cv b cc
  obtain ⟨J2, h22, h24⟩ := curveEnergyJet_sound s2 cu cv b cc
  let J : Jet4 (fun x => Energy (dot (mixF c0 c1 c2 s0 s1 s2))
      (inHalf codeQ (cu * x) (cv * x) (b * x + cc * x ^ 2))) :=
    Jet4.congr (fun x => energy_lin3 c0 c1 c2 s0 s1 s2 (inHalf codeQ (cu * x) (cv * x) (b * x + cc * x ^ 2)))
      (Jet4.add (Jet4.add (J0.smul c0) (J1.smul c1)) (J2.smul c2))
  rw [J.eq_iteratedDeriv_two]
  simp only [J, Jet4.congr, Jet4.add, Jet4.smul, h02, h12, h22]

lemma linear3_deriv4 (s0 s1 s2 c0 c1 c2 cu cv b cc : ℝ) :
    iteratedDeriv 4 (fun x => Energy (dot (mixF c0 c1 c2 s0 s1 s2))
      (inHalf codeQ (cu * x) (cv * x) (b * x + cc * x ^ 2))) 0 =
      c0 * (curveEnergyJet s0 cu cv b cc).c4 + c1 * (curveEnergyJet s1 cu cv b cc).c4 +
        c2 * (curveEnergyJet s2 cu cv b cc).c4 := by
  obtain ⟨J0, h02, h04⟩ := curveEnergyJet_sound s0 cu cv b cc
  obtain ⟨J1, h12, h14⟩ := curveEnergyJet_sound s1 cu cv b cc
  obtain ⟨J2, h22, h24⟩ := curveEnergyJet_sound s2 cu cv b cc
  let J : Jet4 (fun x => Energy (dot (mixF c0 c1 c2 s0 s1 s2))
      (inHalf codeQ (cu * x) (cv * x) (b * x + cc * x ^ 2))) :=
    Jet4.congr (fun x => energy_lin3 c0 c1 c2 s0 s1 s2 (inHalf codeQ (cu * x) (cv * x) (b * x + cc * x ^ 2)))
      (Jet4.add (Jet4.add (J0.smul c0) (J1.smul c1)) (J2.smul c2))
  rw [J.eq_iteratedDeriv_four]
  simp only [J, Jet4.congr, Jet4.add, Jet4.smul, h04, h14, h24]

lemma heightCoef_linear3 (s0 s1 s2 c0 c1 c2 : ℝ) (hs0 : s0 ≠ 0) (hs1 : s1 ≠ 0) (hs2 : s2 ≠ 0) :
    heightCoef (mixF c0 c1 c2 s0 s1 s2) codeQ =
      c0 * rawH2 s0 + c1 * rawH2 s1 + c2 * rawH2 s2 := by
  simp only [heightCoef, cfLine, id_eq, Pi.zero_apply, one_mul, zero_mul, zero_add, add_zero]
  have h := linear3_deriv2 s0 s1 s2 c0 c1 c2 1 0 0 0
  simp only [one_mul, zero_mul, zero_add, add_zero] at h
  rw [h]
  simp only [eval_height_c2 s0 hs0, eval_height_c2 s1 hs1, eval_height_c2 s2 hs2]
  norm_num
  ring

lemma u4_linear3 (s0 s1 s2 c0 c1 c2 : ℝ) (hs0 : s0 ≠ 0) (hs1 : s1 ≠ 0) (hs2 : s2 ≠ 0) :
    cfLine 4 (mixF c0 c1 c2 s0 s1 s2) codeQ id (0 : ℝ → ℝ) (0 : ℝ → ℝ) =
      c0 * rawU s0 + c1 * rawU s1 + c2 * rawU s2 := by
  simp only [cfLine, id_eq, Pi.zero_apply, one_mul, zero_mul, zero_add, add_zero]
  have h := linear3_deriv4 s0 s1 s2 c0 c1 c2 1 0 0 0
  simp only [one_mul, zero_mul, zero_add, add_zero] at h
  rw [h]
  simp only [eval_height_c4 s0 hs0, eval_height_c4 s1 hs1, eval_height_c4 s2 hs2]
  norm_num
  ring

lemma p4_linear3 (s0 s1 s2 c0 c1 c2 : ℝ) (hs0 : s0 ≠ 0) (hs1 : s1 ≠ 0) (hs2 : s2 ≠ 0) :
    cfLine 4 (mixF c0 c1 c2 s0 s1 s2) codeQ id id (0 : ℝ → ℝ) =
      c0 * rawP4 s0 + c1 * rawP4 s1 + c2 * rawP4 s2 := by
  simp only [cfLine, id_eq, Pi.zero_apply, one_mul, zero_mul, zero_add, add_zero]
  have h := linear3_deriv4 s0 s1 s2 c0 c1 c2 1 1 0 0
  simp only [one_mul, zero_mul, zero_add, add_zero] at h
  rw [h]
  simp only [eval_p4_c4 s0 hs0, eval_p4_c4 s1 hs1, eval_p4_c4 s2 hs2]
  norm_num
  ring

lemma d2_linear3 (s0 s1 s2 c0 c1 c2 : ℝ) (hs0 : s0 ≠ 0) (hs1 : s1 ≠ 0) (hs2 : s2 ≠ 0) :
    cfLine 2 (mixF c0 c1 c2 s0 s1 s2) codeQ (0 : ℝ → ℝ) (0 : ℝ → ℝ) id =
      c0 * rawD s0 + c1 * rawD s1 + c2 * rawD s2 := by
  simp only [cfLine, id_eq, Pi.zero_apply, one_mul, zero_mul, zero_add, add_zero]
  have h := linear3_deriv2 s0 s1 s2 c0 c1 c2 0 0 1 0
  simp only [one_mul, zero_mul, zero_add, add_zero] at h
  rw [h]
  simp only [eval_d2_c2 s0 hs0, eval_d2_c2 s1 hs1, eval_d2_c2 s2 hs2]
  norm_num
  ring

lemma plus4_linear3 (s0 s1 s2 c0 c1 c2 : ℝ) (hs0 : s0 ≠ 0) (hs1 : s1 ≠ 0) (hs2 : s2 ≠ 0) :
    cfLine 4 (mixF c0 c1 c2 s0 s1 s2) codeQ id id (fun t => t^2) =
      c0 * rawPlus4 s0 + c1 * rawPlus4 s1 + c2 * rawPlus4 s2 := by
  simp only [cfLine, id_eq, Pi.zero_apply, one_mul, zero_mul, zero_add, add_zero]
  have h := linear3_deriv4 s0 s1 s2 c0 c1 c2 1 1 0 1
  simp only [one_mul, zero_mul, zero_add, add_zero] at h
  rw [h]
  simp only [eval_plus4_c4 s0 hs0, eval_plus4_c4 s1 hs1, eval_plus4_c4 s2 hs2]
  norm_num
  ring

lemma minus4_linear3 (s0 s1 s2 c0 c1 c2 : ℝ) (hs0 : s0 ≠ 0) (hs1 : s1 ≠ 0) (hs2 : s2 ≠ 0) :
    cfLine 4 (mixF c0 c1 c2 s0 s1 s2) codeQ id id (fun t => -(t^2)) =
      c0 * rawMinus4 s0 + c1 * rawMinus4 s1 + c2 * rawMinus4 s2 := by
  simp only [cfLine, id_eq, Pi.zero_apply, one_mul, zero_mul, zero_add, add_zero, neg_mul]
  have h := linear3_deriv4 s0 s1 s2 c0 c1 c2 1 1 0 (-1)
  simp only [one_mul, zero_mul, zero_add, add_zero, neg_mul] at h
  rw [h]
  simp only [eval_minus4_c4 s0 hs0, eval_minus4_c4 s1 hs1, eval_minus4_c4 s2 hs2]
  norm_num
  ring

lemma rawC_eq (s : ℝ) : rawC s = (rawPlus4 s - rawMinus4 s) / 2 := by
  unfold rawC rawC_0 rawC_1 rawPlus4 rawPlus4_0 rawPlus4_1 rawPlus4_2
    rawMinus4 rawMinus4_0 rawMinus4_1 rawMinus4_2 exp1 exp2 r2
  ring

def mixU (s0 s1 s2 c0 c1 c2 : ℝ) : ℝ := c0 * rawU s0 + c1 * rawU s1 + c2 * rawU s2
def mixP4 (s0 s1 s2 c0 c1 c2 : ℝ) : ℝ := c0 * rawP4 s0 + c1 * rawP4 s1 + c2 * rawP4 s2
def mixD (s0 s1 s2 c0 c1 c2 : ℝ) : ℝ := c0 * rawD s0 + c1 * rawD s1 + c2 * rawD s2
def mixC (s0 s1 s2 c0 c1 c2 : ℝ) : ℝ := c0 * rawC s0 + c1 * rawC s1 + c2 * rawC s2

lemma quarticData_linear3 (s0 s1 s2 c0 c1 c2 : ℝ)
    (hs0 : s0 ≠ 0) (hs1 : s1 ≠ 0) (hs2 : s2 ≠ 0) :
    quarticData (mixF c0 c1 c2 s0 s1 s2) =
      let u := mixU s0 s1 s2 c0 c1 c2
      let v := mixP4 s0 s1 s2 c0 c1 c2 - 2 * u
      let d := mixD s0 s1 s2 c0 c1 c2
      let c := mixC s0 s1 s2 c0 c1 c2
      let r := v - c^2/(4*d)
      ((2*u+r)/16, (12*u-2*r)/16) := by
  unfold quarticData
  dsimp only
  have hu := u4_linear3 s0 s1 s2 c0 c1 c2 hs0 hs1 hs2
  have hp := p4_linear3 s0 s1 s2 c0 c1 c2 hs0 hs1 hs2
  have hd := d2_linear3 s0 s1 s2 c0 c1 c2 hs0 hs1 hs2
  have hpl := plus4_linear3 s0 s1 s2 c0 c1 c2 hs0 hs1 hs2
  have hmi := minus4_linear3 s0 s1 s2 c0 c1 c2 hs0 hs1 hs2
  rw [hu, hp, hd, hpl, hmi]
  unfold mixU mixP4 mixD mixC
  rw [rawC_eq s0, rawC_eq s1, rawC_eq s2]
  ring

lemma heightCoef_scaledAtom (s : ℝ) (hs : s ≠ 0) :
    heightCoef (scaledAtom s) codeQ = rawH2 s := by
  have h := heightCoef_linear3 s 1 2 1 0 0 hs (by norm_num) (by norm_num)
  have hfun : mixF 1 0 0 s 1 2 = scaledAtom s := by
    funext t; simp [mixF]
  rw [hfun] at h
  simpa using h

def critC5 (p : ℝ) : ℝ := -(1 - p) * rawH2 (1 / 10) / rawH2 5
def critC200 (p : ℝ) : ℝ := -p * rawH2 (1 / 10) / rawH2 200

lemma criticalMix_eq_mixF (p : ℝ) :
    criticalMix p = mixF 1 (critC5 p) (critC200 p) (1 / 10) 5 200 := by
  funext t
  unfold criticalMix critC5 critC200
  dsimp only
  rw [heightCoef_scaledAtom (1 / 10) (by norm_num),
      heightCoef_scaledAtom 5 (by norm_num),
      heightCoef_scaledAtom 200 (by norm_num)]
  unfold mixF
  ring

lemma quarticData_criticalMix (p : ℝ) :
    quarticData (criticalMix p) =
      let u := rawU (1 / 10) + critC5 p * rawU 5 + critC200 p * rawU 200
      let v := rawP4 (1 / 10) + critC5 p * rawP4 5 + critC200 p * rawP4 200 - 2 * u
      let d := rawD (1 / 10) + critC5 p * rawD 5 + critC200 p * rawD 200
      let c := rawC (1 / 10) + critC5 p * rawC 5 + critC200 p * rawC 200
      let r := v - c^2/(4*d)
      ((2*u+r)/16, (12*u-2*r)/16) := by
  rw [criticalMix_eq_mixF p]
  have h := quarticData_linear3 (1 / 10) 5 200 1 (critC5 p) (critC200 p)
    (by norm_num) (by norm_num) (by norm_num)
  simpa [mixU, mixP4, mixD, mixC] using h

end
end Sphere.Work.M547C
