-- Adapted from formal/SphereWork/M547/RawFormulasC.lean at 51f875e1d5f9121d7e5706634e5beea0a985829f.
-- ChouYuanjue, repository CC BY-NC 4.0. Moved to the independent M546 namespace.
import SphereWork.M546.EnergyJetC

namespace Sphere.Work.M546.Reused
noncomputable section
open Sphere Sphere.Tasks

def r2 : ℝ := Real.sqrt 2
def exp1 (s : ℝ) : ℝ := Real.exp (-4 * codeQ * s)
def exp2 (s : ℝ) : ℝ := Real.exp ((codeQ - 1) * s)

def rawH2_0 (s : ℝ) : ℝ := ((6 * r2 + 11) * (2 * s - 7)) / 49
def rawH2_1 (s : ℝ) : ℝ := -(-86 * s + 60 * r2 * s - 133 + 70 * r2) / 49
def rawH2_2 (s : ℝ) : ℝ := -8 * (-18 * s + 8 * r2 * s - 14 * r2 + 7) / 49
def rawH2 (s : ℝ) : ℝ := rawH2_0 s + rawH2_1 s * exp1 s + rawH2_2 s * exp2 s

def rawU_0 (s : ℝ) : ℝ :=
  (1056 * r2 * s ^ 3 + 1544 * s ^ 3 - 32424 * s ^ 2 - 22176 * r2 * s ^ 2 + 148862 * s + 115248 * r2 * s - 181447 - 117306 * r2) / 230496
def rawU_1 (s : ℝ) : ℝ :=
  -(-29192 * s ^ 3 + 20640 * r2 * s ^ 3 - 238056 * s ^ 2 + 168000 * r2 * s ^ 2 - 357406 * s + 263424 * r2 * s - 203399 - 73402 * r2) / 230496
def rawU_2 (s : ℝ) : ℝ :=
  -8 * (-904 * s ^ 3 + 576 * r2 * s ^ 3 - 3696 * r2 * s ^ 2 + 4200 * s ^ 2 - 6174 * s + 2744 * r2 * s - 686 * r2 + 343) / 7203
def rawU (s : ℝ) : ℝ := rawU_0 s + rawU_1 s * exp1 s + rawU_2 s * exp2 s

def rawP4_0 (s : ℝ) : ℝ :=
  (1056 * r2 * s ^ 3 + 1544 * s ^ 3 - 15120 * r2 * s ^ 2 - 19488 * s ^ 2 + 32928 * r2 * s + 74774 * s - 30870 * r2 - 37387) / 28812
def rawP4_1 (s : ℝ) : ℝ :=
  -(-29192 * s ^ 3 + 20640 * r2 * s ^ 3 - 187488 * s ^ 2 + 132720 * r2 * s ^ 2 - 250390 * s + 164640 * r2 * s - 59339 + 13034 * r2) / 28812
def rawP4_2 (s : ℝ) : ℝ :=
  -16 * (-904 * s ^ 3 + 576 * r2 * s ^ 3 - 3696 * r2 * s ^ 2 + 4200 * s ^ 2 - 6174 * s + 2744 * r2 * s - 686 * r2 + 343) / 7203
def rawP4 (s : ℝ) : ℝ := rawP4_0 s + rawP4_1 s * exp1 s + rawP4_2 s * exp2 s

def rawD_0 (s : ℝ) : ℝ := -8 * (-18 * s + 8 * r2 * s - 7 + 14 * r2) / 49
def rawD_1 (s : ℝ) : ℝ := -8 * (-18 * s + 8 * r2 * s - 14 * r2 + 7) / 49
def rawD (s : ℝ) : ℝ := rawD_0 s + rawD_1 s * exp1 s

def rawV (s : ℝ) : ℝ := rawP4 s - 2 * rawU s

def rawPlus4_0 (s : ℝ) : ℝ :=
  (1056 * r2 * s ^ 3 + 1544 * s ^ 3 - 25872 * r2 * s ^ 2 - 28224 * s ^ 2 - 56448 * r2 * s + 218246 * s - 113190 * r2 + 3773) / 28812
def rawPlus4_1 (s : ℝ) : ℝ :=
  -(-29192 * s ^ 3 + 20640 * r2 * s ^ 3 - 77952 * s ^ 2 + 54768 * r2 * s ^ 2 - 149254 * s + 94080 * r2 * s - 69286 * r2 - 18179) / 28812
def rawPlus4_2 (s : ℝ) : ℝ :=
  -16 * (-904 * s ^ 3 + 576 * r2 * s ^ 3 - 3696 * r2 * s ^ 2 + 4200 * s ^ 2 - 6174 * s + 2744 * r2 * s - 686 * r2 + 343) / 7203
def rawPlus4 (s : ℝ) : ℝ := rawPlus4_0 s + rawPlus4_1 s * exp1 s + rawPlus4_2 s * exp2 s

def rawMinus4_0 (s : ℝ) : ℝ :=
  (1056 * r2 * s ^ 3 + 1544 * s ^ 3 - 10752 * s ^ 2 - 4368 * r2 * s ^ 2 + 47040 * r2 * s + 100646 * s - 80262 * r2 - 12691) / 28812
def rawMinus4_1 (s : ℝ) : ℝ :=
  -(-29192 * s ^ 3 + 20640 * r2 * s ^ 3 - 297024 * s ^ 2 + 210672 * r2 * s ^ 2 - 520870 * s + 310464 * r2 * s - 36358 * r2 - 34643) / 28812
def rawMinus4_2 (s : ℝ) : ℝ :=
  -16 * (-904 * s ^ 3 + 576 * r2 * s ^ 3 - 3696 * r2 * s ^ 2 + 4200 * s ^ 2 - 6174 * s + 2744 * r2 * s - 686 * r2 + 343) / 7203
def rawMinus4 (s : ℝ) : ℝ := rawMinus4_0 s + rawMinus4_1 s * exp1 s + rawMinus4_2 s * exp2 s

def rawC_0 (s : ℝ) : ℝ :=
  -2 * (52 * s ^ 2 + 64 * r2 * s ^ 2 - 350 * s + 308 * r2 * s - 49 + 98 * r2) / 343
def rawC_1 (s : ℝ) : ℝ :=
  2 * (-652 * s ^ 2 + 464 * r2 * s ^ 2 - 1106 * s + 644 * r2 * s - 49 + 98 * r2) / 343
def rawC (s : ℝ) : ℝ := rawC_0 s + rawC_1 s * exp1 s

lemma codeQ_eq_r2 : codeQ = (2 * r2 - 1) / 7 := by
  unfold codeQ r2
  set d := Real.sqrt 2
  have hd : d ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : 1 + 2 * d ≠ 0 := by positivity
  field_simp [hne]
  ring_nf
  rw [hd]
  ring

lemma codeQ_relation : (1 - codeQ) * (Real.sqrt 2 / 2) = 2 * codeQ := by
  rw [codeQ_eq_r2]
  unfold r2
  have hd : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp
  ring_nf
  rw [hd]
  ring

end
end Sphere.Work.M546.Reused
