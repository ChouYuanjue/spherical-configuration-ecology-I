import SphereWork.M546.Height
import SphereWork.M546.Expr

namespace Sphere.Work.M546

open Sphere.Tasks Sphere.Work.M546.Reused
noncomputable section

def qE : Expr := 1/(1+2*Expr.root 2)
def cE : Expr := Expr.root 2/2

lemma eval_qE (m s : ℝ) : Expr.eval qE m s = codeQ := by
  simp [qE,codeQ,Expr.eval]

lemma eval_cE (m s : ℝ) : Expr.eval cE m s = c45 := by
  simp [cE,c45,Expr.eval]

def heightE (m s : Expr) : Expr :=
  let D := 2*m + m^2/(1-m)
  let H := fun c => 4*(-m - c*D+s*m^2*(1+c)^2) *
    Expr.exp (s*(-m+c*(1-m)-qE))
  (8*m+16*s*m^2)*Expr.exp (s*(2*m-1-qE)) + H cE + H (-cE)

lemma eval_heightE (a b : Expr) (m s : ℝ) :
    Expr.eval (heightE a b) m s = heightBulk (Expr.eval a m s) (Expr.eval b m s) := by
  simp [heightE,heightBulk,Expr.eval,eval_qE,eval_cE]

def r2E : Expr := Expr.root 2
def exp1E : Expr := Expr.exp (-4*qE*Expr.s)
def exp2E : Expr := Expr.exp ((qE-1)*Expr.s)

def rawU_0E : Expr :=
  (1056 * r2E * Expr.s ^ 3 + 1544 * Expr.s ^ 3 - 32424 * Expr.s ^ 2 - 22176 * r2E * Expr.s ^ 2 + 148862 * Expr.s + 115248 * r2E * Expr.s - 181447 - 117306 * r2E) / 230496

def rawU_1E : Expr :=
  -(-29192 * Expr.s ^ 3 + 20640 * r2E * Expr.s ^ 3 - 238056 * Expr.s ^ 2 + 168000 * r2E * Expr.s ^ 2 - 357406 * Expr.s + 263424 * r2E * Expr.s - 203399 - 73402 * r2E) / 230496

def rawU_2E : Expr :=
  -8 * (-904 * Expr.s ^ 3 + 576 * r2E * Expr.s ^ 3 - 3696 * r2E * Expr.s ^ 2 + 4200 * Expr.s ^ 2 - 6174 * Expr.s + 2744 * r2E * Expr.s - 686 * r2E + 343) / 7203

def rawP4_0E : Expr :=
  (1056 * r2E * Expr.s ^ 3 + 1544 * Expr.s ^ 3 - 15120 * r2E * Expr.s ^ 2 - 19488 * Expr.s ^ 2 + 32928 * r2E * Expr.s + 74774 * Expr.s - 30870 * r2E - 37387) / 28812

def rawP4_1E : Expr :=
  -(-29192 * Expr.s ^ 3 + 20640 * r2E * Expr.s ^ 3 - 187488 * Expr.s ^ 2 + 132720 * r2E * Expr.s ^ 2 - 250390 * Expr.s + 164640 * r2E * Expr.s - 59339 + 13034 * r2E) / 28812

def rawP4_2E : Expr :=
  -16 * (-904 * Expr.s ^ 3 + 576 * r2E * Expr.s ^ 3 - 3696 * r2E * Expr.s ^ 2 + 4200 * Expr.s ^ 2 - 6174 * Expr.s + 2744 * r2E * Expr.s - 686 * r2E + 343) / 7203

def rawD_0E : Expr :=
  -8 * (-18 * Expr.s + 8 * r2E * Expr.s - 7 + 14 * r2E) / 49

def rawD_1E : Expr :=
  -8 * (-18 * Expr.s + 8 * r2E * Expr.s - 14 * r2E + 7) / 49

def rawC_0E : Expr :=
  -2 * (52 * Expr.s ^ 2 + 64 * r2E * Expr.s ^ 2 - 350 * Expr.s + 308 * r2E * Expr.s - 49 + 98 * r2E) / 343

def rawC_1E : Expr :=
  2 * (-652 * Expr.s ^ 2 + 464 * r2E * Expr.s ^ 2 - 1106 * Expr.s + 644 * r2E * Expr.s - 49 + 98 * r2E) / 343

def rawUE : Expr := rawU_0E + rawU_1E*exp1E + rawU_2E*exp2E
def rawP4E : Expr := rawP4_0E + rawP4_1E*exp1E + rawP4_2E*exp2E
def rawDE : Expr := rawD_0E + rawD_1E*exp1E
def rawCE : Expr := rawC_0E + rawC_1E*exp1E
def rE : Expr := rawP4E-2*rawUE-rawCE^2/(4*rawDE)
def facE : Expr := Expr.exp (Expr.s*qE)
def pureAE : Expr := facE*(2*rawUE+rE)/16
def pureBE : Expr := facE*(12*rawUE-2*rE)/16

lemma eval_U (m s : ℝ) : Expr.eval rawUE m s = rawU s := by
  simp [rawUE,rawU_0E,rawU_1E,rawU_2E,rawU,rawU_0,rawU_1,rawU_2,r2E,r2,
    exp1E,exp2E,exp1,exp2,eval_qE,Expr.eval]

lemma eval_P (m s : ℝ) : Expr.eval rawP4E m s = rawP4 s := by
  simp [rawP4E,rawP4_0E,rawP4_1E,rawP4_2E,rawP4,rawP4_0,rawP4_1,rawP4_2,r2E,r2,
    exp1E,exp2E,exp1,exp2,eval_qE,Expr.eval]

lemma eval_D (m s : ℝ) : Expr.eval rawDE m s = rawD s := by
  simp [rawDE,rawD_0E,rawD_1E,rawD,rawD_0,rawD_1,r2E,r2,
    exp1E,exp1,eval_qE,Expr.eval]

lemma eval_C (m s : ℝ) : Expr.eval rawCE m s = rawC s := by
  simp [rawCE,rawC_0E,rawC_1E,rawC,rawC_0,rawC_1,r2E,r2,
    exp1E,exp1,eval_qE,Expr.eval]

lemma eval_pureA (m s : ℝ) : Expr.eval pureAE m s = pureA s := by
  simp [pureAE,pureA,rE,rQuartic,facE,factor,eval_U,eval_P,eval_D,eval_C,eval_qE,Expr.eval]

lemma eval_pureB (m s : ℝ) : Expr.eval pureBE m s = pureB s := by
  simp [pureBE,pureB,rE,rQuartic,facE,factor,eval_U,eval_P,eval_D,eval_C,eval_qE,Expr.eval]

end
end Sphere.Work.M546
