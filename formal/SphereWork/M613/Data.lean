import SphereWork.M613.Basis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

noncomputable section
namespace Sphere.Proofs.M613Work
open scoped BigOperators

/-- A coefficient pair representing a+b√5.  The real coefficients include
the two free response parameters, so the arithmetic proof is symbolic. -/
structure Surd where
  a : ℝ
  b : ℝ

namespace Surd

def scalar (a : ℝ) : Surd := ⟨a,0⟩
def add (x y : Surd) : Surd := ⟨x.a+y.a,x.b+y.b⟩
def neg (x : Surd) : Surd := ⟨-x.a,-x.b⟩
def mul (x y : Surd) : Surd :=
  ⟨x.a*y.a+5*x.b*y.b,x.a*y.b+x.b*y.a⟩

instance : Add Surd := ⟨add⟩
instance : Neg Surd := ⟨neg⟩
instance : Mul Surd := ⟨mul⟩

def inversed (x : Surd) : Surd :=
  ⟨x.a/(x.a^2-5*x.b^2), -x.b/(x.a^2-5*x.b^2)⟩

@[simp] theorem add_a (x y : Surd) : (x+y).a = x.a+y.a := rfl
@[simp] theorem add_b (x y : Surd) : (x+y).b = x.b+y.b := rfl
@[simp] theorem neg_a (x : Surd) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : Surd) : (-x).b = -x.b := rfl
@[simp] theorem mul_a (x y : Surd) : (x*y).a = x.a*y.a+5*x.b*y.b := rfl
@[simp] theorem mul_b (x y : Surd) : (x*y).b = x.a*y.b+x.b*y.a := rfl

def real (x : Surd) : ℝ := x.a+x.b*root5

@[simp] theorem real_scalar (a : ℝ) : (scalar a).real = a := by simp [scalar,real]
@[simp] theorem real_add (x y : Surd) : (x+y).real = x.real+y.real := by
  change (add x y).real = _
  simp [add,real]
  ring
@[simp] theorem real_neg (x : Surd) : (-x).real = -x.real := by
  change (neg x).real = _
  simp [neg,real]
  ring
@[simp] theorem real_mul (x y : Surd) : (x*y).real = x.real*y.real := by
  change (mul x y).real = _
  simp [mul,real]
  linear_combination -(x.b*y.b)*root5_sq

theorem real_inverse (x : Surd) (h : x.a^2-5*x.b^2 ≠ 0) :
    x.inversed.real = 1/x.real := by
  have hi : x.real*(x.a-x.b*root5) = x.a^2-5*x.b^2 := by
    unfold real
    linear_combination -(x.b^2)*root5_sq
  have hx : x.real ≠ 0 := by
    intro e
    rw [e,zero_mul] at hi
    exact h hi.symm
  change x.a/(x.a^2-5*x.b^2) + (-x.b/(x.a^2-5*x.b^2))*root5 = 1/x.real
  calc
    _ = (x.a-x.b*root5)/(x.a^2-5*x.b^2) := by ring
    _ = _ := (div_eq_div_iff h hx).2 (by simpa [mul_comm] using hi)

end Surd

abbrev QVec := Surd × Surd × Surd

def qv (a b c : Surd) : QVec := (a,b,c)
def qscale (a : Surd) (x : QVec) : QVec := (a*x.1,a*x.2.1,a*x.2.2)
def qadd (x y : QVec) : QVec := (x.1+y.1,x.2.1+y.2.1,x.2.2+y.2.2)
def qreal (x : QVec) : ℝ × ℝ × ℝ := (x.1.real,x.2.1.real,x.2.2.real)
def qs := Surd.scalar
def qC : Fin 5 → Surd := ![qs 1,⟨-1/4,1/4⟩,⟨-1/4,-1/4⟩,⟨-1/4,-1/4⟩,⟨-1/4,1/4⟩]
def qSin : Fin 5 → Surd := ![qs 0,qs 1,⟨-1/2,1/2⟩,⟨1/2,-1/2⟩,qs (-1)]
def qS2 : Surd := ⟨5/8,1/8⟩

def qdot (x y : QVec) : Surd :=
  x.1*y.1+qS2*x.2.1*y.2.1+x.2.2*y.2.2

@[simp] theorem qS2_real : qS2.real = (5+root5)/8 := by
  unfold qS2 Surd.real
  ring

theorem qdot_sound (x y : QVec) : (qdot x y).real = weightedDot (qreal x) (qreal y) := by
  simp only [qdot,qreal,weightedDot,Surd.real_add,Surd.real_mul,qS2_real]

def qb (i : Fin 7) : QVec :=
  if i = 0 then qv (qs 0) (qs 0) (qs 1)
  else if i = 1 then qv (qs 0) (qs 0) (qs (-1))
  else
    let j : Fin 5 := ⟨(i.val-2)%5, by omega⟩
    qv (qC j) (qSin j) (qs 0)

def qh (i : Fin 7) : QVec :=
  if i.val < 2 then qv (qs 0) (qs 0) (qs 0)
  else qv (qs 0) (qs 0) (qC ⟨(2*(i.val-2))%5,by omega⟩)

def qk (p A : ℝ) (i : Fin 7) : QVec :=
  if i.val < 2 then qv (qs A) (qs 0) (qs 0)
  else
    let j : Fin 5 := ⟨(i.val-2)%5,by omega⟩
    qv (qs (-p)*qS2*(qSin j*qSin j)) (qs p*qC j*qSin j) (qs 0)

/-- Five terms of a coordinate chart, obtained by multiplying by its
local stereographic denominator. -/
def qchart (p A : ℝ) (i : Fin 7) (n : ℕ) : QVec :=
  let b := qb i
  let h := qh i
  let k := qk p A i
  let l := qdot h h
  let m := qdot k k
  match n with
  | 0 => b
  | 1 => qscale (qs 2) h
  | 2 => qadd (qscale (qs 2) k) (qscale (qs (-2)*l) b)
  | 3 => qscale (qs (-2)*l) h
  | 4 => qadd (qscale (qs (-2)*l) k) (qscale (qs 2*l*l + qs (-2)*m) b)
  | _ => qv (qs 0) (qs 0) (qs 0)

def qedge (p A : ℝ) (i j : Fin 7) (n : ℕ) : Surd :=
  let f := qchart p A i
  let g := qchart p A j
  match n with
  | 0 => qdot (f 0) (g 0)
  | 1 => qdot (f 0) (g 1) + qdot (f 1) (g 0)
  | 2 => qdot (f 0) (g 2) + qdot (f 1) (g 1) + qdot (f 2) (g 0)
  | 3 => qdot (f 0) (g 3) + qdot (f 1) (g 2) + qdot (f 2) (g 1) + qdot (f 3) (g 0)
  | 4 => qdot (f 0) (g 4) + qdot (f 1) (g 3) + qdot (f 2) (g 2) + qdot (f 3) (g 1) + qdot (f 4) (g 0)
  | _ => qs 0

def qden0 (i j : Fin 7) : Surd := qs 1 + -qdot (qb i) (qb j)

def qresolvent (p A : ℝ) (i j : Fin 7) (n : ℕ) : Surd :=
  let b := (qden0 i j).inversed
  let t := qedge p A i j
  let v1 := b*(t 1*b)
  let v2 := b*(t 1*v1+t 2*b)
  let v3 := b*(t 1*v2+t 2*v1+t 3*b)
  let v4 := b*(t 1*v3+t 2*v2+t 3*v1+t 4*b)
  match n with
  | 0 => b
  | 1 => v1
  | 2 => v2
  | 3 => v3
  | 4 => v4
  | _ => qs 0

def qEnergyA (p A : ℝ) (n : ℕ) : ℝ :=
  ∑ i : Fin 7, ∑ j : Fin 7, if i < j then (qresolvent p A i j n).a else 0
def qEnergyB (p A : ℝ) (n : ℕ) : ℝ :=
  ∑ i : Fin 7, ∑ j : Fin 7, if i < j then (qresolvent p A i j n).b else 0

def quarticEnergy (p A : ℝ) : ℝ := 190+100*p+50*A+40*p^2-20*p*A+22*A^2

end Sphere.Proofs.M613Work
