import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Factorial.Basic

/-! Sections 11.2, 11.5, 11.6. All input decimals are rational.
Only the rational inequalities are computed here. Bounds by alternating
series and their application to the energy estimates are proved in the paper. -/
namespace ScalarChecks
def atanSum (a : ℚ) : Nat → ℚ
  | 0 => 1/a
  | n+1 => atanSum a n + (-1:ℚ)^(n+1) / (((2*n+3:Nat):ℚ) * a^(2*n+3))

def cosineSum (x : ℚ) : Nat → ℚ
  | 0 => 1
  | n+1 => cosineSum x n + (-x*x)^(n+1) / ((2*n+2).factorial : ℚ)

def lo := 16*atanSum 5 13 - 4*atanSum 239 4
def hi := 16*atanSum 5 14 - 4*atanSum 239 3

theorem piBounds :
    3 < lo ∧ lo < hi ∧ hi < 3217/1024 ∧
    (157079632679489661923:ℚ)/10^20 - 1/10^19 < lo/2 ∧
    hi/2 < (157079632679489661923:ℚ)/10^20 + 1/10^19 := by decide +kernel

theorem angleBounds :
    53/100 < cosineSum (1036/1024) 7 ∧ 379/1000 < cosineSum (1208/1024) 7 ∧
    cosineSum (2078/1000) 6 < -485/1000 ∧
    (79/100:ℚ)^18 / (Nat.factorial 18:ℚ) < 3/10^18 := by decide +kernel

theorem powerUpper :
    (7071/10000:ℚ)^2 < 1/2 ∧ 1/2 < (7072/10000:ℚ)^2 ∧
    (718/1000:ℚ)*(17072/10000) < 1282/1000 ∧
    (8:ℚ)+4/2^64+8*(718/1282)^64*((17072/10000)^64+(2929/10000)^64)
       < 846/100 := by decide +kernel

theorem powerLower :
    846/100 < ((1379/1000:ℚ)*3/4)^64 ∧ 846/100 < (1326/1282:ℚ)^64 ∧
    846/100 < (1+46/1326:ℚ)^64 := by decide +kernel

theorem cubeWeights :
    13/60 < (9761/10000:ℚ)^63 ∧ 10/60 < (9720/10000:ℚ)^63 ∧
    5/120 < (9509/10000:ℚ)^63 ∧ 1/60 < (9371/10000:ℚ)^63 ∧
    858/100 < (100000/96645:ℚ)^63 := by decide +kernel

end ScalarChecks
#print axioms ScalarChecks.piBounds
#print axioms ScalarChecks.angleBounds
#print axioms ScalarChecks.powerUpper
#print axioms ScalarChecks.powerLower
#print axioms ScalarChecks.cubeWeights
