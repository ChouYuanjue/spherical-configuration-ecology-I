import SphereWork.M540.IntervalJets
import SphereWork.M540.Energy

namespace Sphere.Work.M540

open Sphere.Work.M540.Reused
open IJet

/-- A straight-line real expression in the curve parameter v and the fixed exponent s. -/
inductive X where
  | v | s
  | lit (n : ℕ)
  | plus (x y : X)
  | times (x y : X)
  | neg (x : X)
  | reci (x : X)
  | root (x : X)
  | exp (x : X)

namespace X

noncomputable def eval : X → ℝ → ℝ → ℝ
  | .v, u, _ => u
  | .s, _, w => w
  | .lit n, _, _ => n
  | .plus x y, u, w => eval x u w + eval y u w
  | .times x y, u, w => eval x u w * eval y u w
  | .neg x, u, w => -eval x u w
  | .reci x, u, w => (eval x u w)⁻¹
  | .root x, u, w => Real.sqrt (eval x u w)
  | .exp x, u, w => Real.exp (eval x u w)

def box : X → IV → IJet
  | .v, _ => IJet.varBox
  | .s, S => IJet.con S
  | .lit n, _ => IJet.con (ivRat n 1)
  | .plus x y, S => IJet.plus (box x S) (box y S)
  | .times x y, S => IJet.times (box x S) (box y S)
  | .neg x, S => IJet.minus (box x S)
  | .reci x, S => IJet.reciprocal (box x S)
  | .root x, S => IJet.radical (box x S)
  | .exp x, S => IJet.exp (box x S)

def valid : X → IV → Bool
  | .v, _ | .s, _ | .lit _, _ => true
  | .plus x y, S | .times x y, S => valid x S && valid y S
  | .neg x, S => valid x S
  | .reci x, S => valid x S && decide (IJet.positive (box x S).c0)
  | .root x, S => valid x S &&
      decide (IJet.positive (box x S).c0 ∧ IJet.positive (rootDen (box x S)))
  | .exp x, S => valid x S && decide (-32*S_val ≤ (box x S).c0.1 ∧ (box x S).c0.2 ≤ 32*S_val)

lemma sound (x : X) {S : IV} {w : ℝ} (hw : InIV S w) (hh : valid x S = true) :
    ∃ J : Jet (fun u => eval x u w), Bounds (box x S) J := by
  induction x with
  | v => exact ⟨Jet.var, ⟨zero_mem,inIV_one,zero_mem,zero_mem,zero_mem⟩⟩
  | s => exact ⟨Jet.const w, ⟨hw,zero_mem,zero_mem,zero_mem,zero_mem⟩⟩
  | lit n =>
    have hn : InIV (ivRat n 1) (n : ℝ) := by
      simpa using (inIV_ivRat (p:=(n:ℤ)) (q:=1) (by decide))
    exact ⟨Jet.const n, ⟨hn,zero_mem,zero_mem,zero_mem,zero_mem⟩⟩
  | plus x y ix iy =>
    simp only [valid,Bool.and_eq_true] at hh
    obtain ⟨J,hJ⟩ := ix hh.1
    obtain ⟨K,hK⟩ := iy hh.2
    exact ⟨J.add K,plus_sound hJ hK⟩
  | times x y ix iy =>
    simp only [valid,Bool.and_eq_true] at hh
    obtain ⟨J,hJ⟩ := ix hh.1
    obtain ⟨K,hK⟩ := iy hh.2
    exact ⟨J.mul K,times_sound hJ hK⟩
  | neg x ix =>
    obtain ⟨J,hJ⟩ := ix hh
    exact ⟨J.neg,minus_sound hJ⟩
  | reci x ix =>
    simp only [valid,Bool.and_eq_true] at hh
    obtain ⟨J,hJ⟩ := ix hh.1
    exact ⟨_,reciprocal_sound hJ (of_decide_eq_true hh.2)⟩
  | root x ix =>
    simp only [valid,Bool.and_eq_true] at hh
    obtain ⟨J,hJ⟩ := ix hh.1
    have h := of_decide_eq_true hh.2
    exact ⟨_,radical_sound hJ h.1 h.2⟩
  | exp x ix =>
    simp only [valid,Bool.and_eq_true] at hh
    obtain ⟨J,hJ⟩ := ix hh.1
    exact ⟨J.exp,exp_sound hJ (of_decide_eq_true hh.2)⟩

instance (n : ℕ) : OfNat X n := ⟨.lit n⟩
instance : Add X := ⟨.plus⟩
instance : Mul X := ⟨.times⟩
instance : Neg X := ⟨.neg⟩
instance : Sub X := ⟨fun x y => .plus x (.neg y)⟩
instance : Div X := ⟨fun x y => .times x (.reci y)⟩

@[simp] lemma eval_nat (n : ℕ) (u w : ℝ) : eval (OfNat.ofNat n) u w = n := rfl
@[simp] lemma eval_plus (x y : X) (u w : ℝ) : eval (x+y) u w = eval x u w+eval y u w := rfl
@[simp] lemma eval_mul (x y : X) (u w : ℝ) : eval (x*y) u w = eval x u w*eval y u w := rfl
@[simp] lemma eval_neg (x : X) (u w : ℝ) : eval (-x) u w = -eval x u w := rfl
@[simp] lemma eval_sub (x y : X) (u w : ℝ) : eval (x-y) u w = eval x u w-eval y u w :=
  (sub_eq_add_neg _ _).symm
@[simp] lemma eval_div (x y : X) (u w : ℝ) : eval (x/y) u w = eval x u w/eval y u w :=
  (div_eq_mul_inv _ _).symm

end X
end Sphere.Work.M540
