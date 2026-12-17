import SphereWork.M547.RawFormulasC
import SphereWork.M547.ExpIV
import SphereWork.M547.EvalRawC

namespace Sphere.Work.M547C
noncomputable section
open Sphere Sphere.Tasks
open Sphere.Work.M547

lemma sqrt2_lo_C : (141421356237309 / 100000000000000 : ℝ) < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

lemma sqrt2_hi_C : Real.sqrt 2 < (141421356237310 / 100000000000000 : ℝ) := by
  rw [Real.sqrt_lt (by norm_num) (by norm_num)]
  norm_num

lemma codeQ_lo_C : (2 * (141421356237309 / 100000000000000 : ℝ) - 1) / 7 ≤ codeQ := by
  rw [codeQ_eq_r2]
  unfold r2
  linarith [sqrt2_lo_C]

lemma codeQ_hi_C : codeQ ≤ (2 * (141421356237310 / 100000000000000 : ℝ) - 1) / 7 := by
  rw [codeQ_eq_r2]
  unfold r2
  linarith [sqrt2_hi_C]

def ivOf13 (a b : ℤ) : Sphere.Work.M547.IV :=
  (Sphere.Work.M547.idivDn (a * Sphere.Work.M547.S_val) 10000000000000,
   Sphere.Work.M547.idivUp (b * Sphere.Work.M547.S_val) 10000000000000)

lemma exp_bound_iv13 (a b l u : ℤ) {x : ℝ}
    (hlo : (a : ℝ) / 10000000000000 ≤ x)
    (hhi : x ≤ (b : ℝ) / 10000000000000)
    (hiv : Sphere.Work.M547.ivExp (ivOf13 a b) = (l, u))
    (hb : -256 * Sphere.Work.M547.S_val ≤ (ivOf13 a b).1 ∧
      (ivOf13 a b).2 ≤ 256 * Sphere.Work.M547.S_val) :
    (l : ℝ) / (Sphere.Work.M547.S_nat : ℝ) ≤ Real.exp x ∧
      Real.exp x ≤ (u : ℝ) / (Sphere.Work.M547.S_nat : ℝ) := by
  have hI : Sphere.Work.M547.InIV (ivOf13 a b) x :=
    Sphere.Work.M547.inIV_bounds (p1 := a) (p2 := b) (q := 10000000000000) (by norm_num) hlo hhi
  have h := Sphere.Work.M547.inIV_ivExp hI hb
  rw [hiv] at h
  constructor
  · exact (div_le_iff₀ Sphere.Work.M547.S_posR).2 (by simpa [mul_comm] using h.1)
  · exact (le_div_iff₀ Sphere.Work.M547.S_posR).2 (by simpa [mul_comm] using h.2)


open Sphere Sphere.Tasks
open Sphere.Work.M547

lemma exp1_01_bounds :
    (3961722547167 : ℝ) / (Sphere.Work.M547.S_nat : ℝ) ≤
        Real.exp (-4 * codeQ * (1 / 10)) ∧
      Real.exp (-4 * codeQ * (1 / 10)) ≤
        (3961722549474 : ℝ) / (Sphere.Work.M547.S_nat : ℝ) := by
  have h := exp_bound_iv13 (-1044815499905) (-1044815499804) 3961722547167 3961722549474
    (x := -4 * codeQ * (1 / 10))
    (by nlinarith [codeQ_lo_C, codeQ_hi_C])
    (by nlinarith [codeQ_lo_C, codeQ_hi_C])
    (by decide +kernel)
    (by decide)
  simpa using h


lemma exp2_01_bounds :
    (4084833034981 : ℝ) / (Sphere.Work.M547.S_nat : ℝ) ≤ Real.exp ((codeQ - 1) * (1 / 10)) ∧
      Real.exp ((codeQ - 1) * (1 / 10)) ≤ (4084833037357 : ℝ) / (Sphere.Work.M547.S_nat : ℝ) := by
  have h := exp_bound_iv13 (-738796125087) (-738796124986) 4084833034981 4084833037357 (x := ((codeQ - 1) * (1 / 10)))
    (by nlinarith [codeQ_lo_C, codeQ_hi_C])
    (by nlinarith [codeQ_lo_C, codeQ_hi_C])
    (by decide +kernel)
    (by decide)
  simpa using h

lemma exp1_5_bounds :
    (23684912615 : ℝ) / (Sphere.Work.M547.S_nat : ℝ) ≤ Real.exp (-4 * codeQ * 5) ∧
      Real.exp (-4 * codeQ * 5) ≤ (23684912630 : ℝ) / (Sphere.Work.M547.S_nat : ℝ) := by
  have h := exp_bound_iv13 (-52240774992799) (-52240774992698) 23684912615 23684912630 (x := (-4 * codeQ * 5))
    (by nlinarith [codeQ_lo_C, codeQ_hi_C])
    (by nlinarith [codeQ_lo_C, codeQ_hi_C])
    (by decide +kernel)
    (by decide)
  simpa using h

lemma exp2_5_bounds :
    (109391711200 : ℝ) / (Sphere.Work.M547.S_nat : ℝ) ≤ Real.exp ((codeQ - 1) * 5) ∧
      Real.exp ((codeQ - 1) * 5) ≤ (109391711264 : ℝ) / (Sphere.Work.M547.S_nat : ℝ) := by
  have h := exp_bound_iv13 (-36939806251863) (-36939806251762) 109391711200 109391711264 (x := ((codeQ - 1) * 5))
    (by nlinarith [codeQ_lo_C, codeQ_hi_C])
    (by nlinarith [codeQ_lo_C, codeQ_hi_C])
    (by decide +kernel)
    (by decide)
  simpa using h

lemma exp1_200_bounds :
    (0 : ℝ) / (Sphere.Work.M547.S_nat : ℝ) ≤ Real.exp (-4 * codeQ * 200) ∧
      Real.exp (-4 * codeQ * 200) ≤ (1 : ℝ) / (Sphere.Work.M547.S_nat : ℝ) := by
  have h := exp_bound_iv13 (-2089630999709982) (-2089630999709881) 0 1 (x := (-4 * codeQ * 200))
    (by nlinarith [codeQ_lo_C, codeQ_hi_C])
    (by nlinarith [codeQ_lo_C, codeQ_hi_C])
    (by decide +kernel)
    (by decide)
  simpa using h

lemma exp2_200_bounds :
    (0 : ℝ) / (Sphere.Work.M547.S_nat : ℝ) ≤ Real.exp ((codeQ - 1) * 200) ∧
      Real.exp ((codeQ - 1) * 200) ≤ (1 : ℝ) / (Sphere.Work.M547.S_nat : ℝ) := by
  have h := exp_bound_iv13 (-1477592250072568) (-1477592250072467) 0 1 (x := ((codeQ - 1) * 200))
    (by nlinarith [codeQ_lo_C, codeQ_hi_C])
    (by nlinarith [codeQ_lo_C, codeQ_hi_C])
    (by decide +kernel)
    (by decide)
  simpa using h


def ivIf12 (L U : ℤ) : Sphere.Work.M547.IV :=
  (Sphere.Work.M547.idivDn (L * Sphere.Work.M547.S_val) 1000000000000,
   Sphere.Work.M547.idivUp (U * Sphere.Work.M547.S_val) 1000000000000)

lemma inIV_ivIf12 (L U : ℤ) {x : ℝ}
    (h : (L : ℝ) / 1000000000000 ≤ x ∧ x ≤ (U : ℝ) / 1000000000000) :
    Sphere.Work.M547.InIV (ivIf12 L U) x :=
  Sphere.Work.M547.inIV_bounds (p1 := L) (p2 := U) (q := 1000000000000) (by norm_num) h.1 h.2

lemma inIV_of_rat_bounds {l u : ℤ} {y : ℝ}
    (h1 : (l : ℝ) / (Sphere.Work.M547.S_nat : ℝ) ≤ y)
    (h2 : y ≤ (u : ℝ) / (Sphere.Work.M547.S_nat : ℝ)) :
    Sphere.Work.M547.InIV (l, u) y := by
  constructor
  · have h := mul_le_mul_of_nonneg_left h1 Sphere.Work.M547.S_posR.le
    have h' : (Sphere.Work.M547.S_nat : ℝ) * ((l : ℝ) / (Sphere.Work.M547.S_nat : ℝ)) = (l : ℝ) := by
      field_simp [Sphere.Work.M547.S_posR.ne']
    rw [h'] at h
    simpa [mul_comm] using h
  · have h := mul_le_mul_of_nonneg_left h2 Sphere.Work.M547.S_posR.le
    have h' : (Sphere.Work.M547.S_nat : ℝ) * ((u : ℝ) / (Sphere.Work.M547.S_nat : ℝ)) = (u : ℝ) := by
      field_simp [Sphere.Work.M547.S_posR.ne']
    rw [h'] at h
    simpa [mul_comm] using h

def ivRaw3 (C0 C1 C2 E1 E2 : Sphere.Work.M547.IV) : Sphere.Work.M547.IV :=
  Sphere.Work.M547.ivAdd (Sphere.Work.M547.ivAdd C0 (Sphere.Work.M547.ivMul C1 E1))
    (Sphere.Work.M547.ivMul C2 E2)

def ivRaw2 (C0 C1 E1 : Sphere.Work.M547.IV) : Sphere.Work.M547.IV :=
  Sphere.Work.M547.ivAdd C0 (Sphere.Work.M547.ivMul C1 E1)

lemma inIV_ivRaw3 {C0 C1 C2 E1 E2 : Sphere.Work.M547.IV} {c0 c1 c2 e1 e2 : ℝ}
    (h0 : Sphere.Work.M547.InIV C0 c0) (h1 : Sphere.Work.M547.InIV C1 c1)
    (h2 : Sphere.Work.M547.InIV C2 c2) (h3 : Sphere.Work.M547.InIV E1 e1)
    (h4 : Sphere.Work.M547.InIV E2 e2) :
    Sphere.Work.M547.InIV (ivRaw3 C0 C1 C2 E1 E2) (c0 + c1 * e1 + c2 * e2) := by
  unfold ivRaw3
  exact Sphere.Work.M547.inIV_ivAdd
    (Sphere.Work.M547.inIV_ivAdd h0 (Sphere.Work.M547.inIV_ivMul h1 h3))
    (Sphere.Work.M547.inIV_ivMul h2 h4)

lemma inIV_ivRaw2 {C0 C1 E1 : Sphere.Work.M547.IV} {c0 c1 e1 : ℝ}
    (h0 : Sphere.Work.M547.InIV C0 c0) (h1 : Sphere.Work.M547.InIV C1 c1)
    (h2 : Sphere.Work.M547.InIV E1 e1) :
    Sphere.Work.M547.InIV (ivRaw2 C0 C1 E1) (c0 + c1 * e1) := by
  unfold ivRaw2
  exact Sphere.Work.M547.inIV_ivAdd h0 (Sphere.Work.M547.inIV_ivMul h1 h2)

lemma bounds_of_inIV {l u : ℤ} {y : ℝ} (h : Sphere.Work.M547.InIV (l, u) y) :
    (l : ℝ) / (Sphere.Work.M547.S_nat : ℝ) ≤ y ∧
      y ≤ (u : ℝ) / (Sphere.Work.M547.S_nat : ℝ) := by
  constructor
  · exact (div_le_iff₀ Sphere.Work.M547.S_posR).2 (by simpa [mul_comm] using h.1)
  · exact (le_div_iff₀ Sphere.Work.M547.S_posR).2 (by simpa [mul_comm] using h.2)

end
end Sphere.Work.M547C
