import SphereTasks.Part5
import SphereWork.M536.Jet2

namespace Sphere.Work.M536

noncomputable section

open scoped RealInnerProductSpace BigOperators
open Sphere Sphere.Tasks Filter

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

private lemma inner_xyz (x1 y1 z1 x2 y2 z2 : ℝ) :
    ⟪xyz x1 y1 z1, xyz x2 y2 z2⟫ = x1 * x2 + y1 * y2 + z1 * z2 := by
  simp only [xyz, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  change x2 * x1 + y2 * y1 + z2 * z1 = x1 * x2 + y1 * y2 + z1 * z2
  ring

private lemma sum_pairs_8 (f : Fin 8 → Fin 8 → ℝ) :
    (∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j => i < j), f i j) =
      f 0 1 + f 0 2 + f 0 3 + f 0 4 + f 0 5 + f 0 6 + f 0 7 +
      f 1 2 + f 1 3 + f 1 4 + f 1 5 + f 1 6 + f 1 7 +
      f 2 3 + f 2 4 + f 2 5 + f 2 6 + f 2 7 +
      f 3 4 + f 3 5 + f 3 6 + f 3 7 +
      f 4 5 + f 4 6 + f 4 7 +
      f 5 6 + f 5 7 + f 6 7 := by
  simp only [Fin.sum_univ_eight, Finset.sum_filter, Fin.lt_def, Fin.isValue,
    Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 8).val = 3 from rfl, show (4 : Fin 8).val = 4 from rfl,
    show (5 : Fin 8).val = 5 from rfl, show (6 : Fin 8).val = 6 from rfl,
    show (7 : Fin 8).val = 7 from rfl]
  norm_num; ring

private lemma polar_congr {z1 z2 a1 a2 : ℝ} (hz : z1 = z2) (ha : a1 = a2) :
    polar z1 a1 = polar z2 a2 := by rw [hz, ha]

private lemma vec8_eval (a0 a1 a2 a3 a4 a5 a6 a7 : E) :
    ![a0, a1, a2, a3, a4, a5, a6, a7] 0 = a0 ∧
    ![a0, a1, a2, a3, a4, a5, a6, a7] 1 = a1 ∧
    ![a0, a1, a2, a3, a4, a5, a6, a7] 2 = a2 ∧
    ![a0, a1, a2, a3, a4, a5, a6, a7] 3 = a3 ∧
    ![a0, a1, a2, a3, a4, a5, a6, a7] 4 = a4 ∧
    ![a0, a1, a2, a3, a4, a5, a6, a7] 5 = a5 ∧
    ![a0, a1, a2, a3, a4, a5, a6, a7] 6 = a6 ∧
    ![a0, a1, a2, a3, a4, a5, a6, a7] 7 = a7 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma codeQ_pos : 0 < codeQ := by
  unfold codeQ; positivity

lemma codeQ_lt_one : codeQ < 1 := by
  unfold codeQ
  have h1 : (1 : ℝ) < 1 + 2 * √2 := by
    have : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  exact div_lt_one (by positivity) |>.mpr h1

lemma codeQ_eq_d2 : codeQ = (-1 / 7 : ℝ) + (2 / 7 : ℝ) * Real.sqrt 2 := by
  unfold codeQ
  set d2 := Real.sqrt 2
  have hd2 : d2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : 1 + 2 * d2 ≠ 0 := by positivity
  field_simp [hne]
  ring_nf; rw [hd2]; ring

lemma one_sub_codeQ_pos : 0 < 1 - codeQ := sub_pos.mpr codeQ_lt_one

private lemma cos_pi_4 : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
private lemma sin_pi_4 : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
private lemma cos_3pi_4 : Real.cos (3 * Real.pi / 4) = -Real.sqrt 2 / 2 := by
  rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]; ring
private lemma sin_3pi_4 : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
  rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]
private lemma cos_5pi_4 : Real.cos (5 * Real.pi / 4) = -Real.sqrt 2 / 2 := by
  rw [show 5 * Real.pi / 4 = Real.pi + Real.pi / 4 by ring, Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_four]; ring
private lemma sin_5pi_4 : Real.sin (5 * Real.pi / 4) = -Real.sqrt 2 / 2 := by
  rw [show 5 * Real.pi / 4 = Real.pi + Real.pi / 4 by ring, Real.sin_add, Real.cos_pi, Real.sin_pi, Real.sin_pi_div_four]; ring
private lemma cos_7pi_4 : Real.cos (7 * Real.pi / 4) = Real.sqrt 2 / 2 := by
  rw [show 7 * Real.pi / 4 = 2 * Real.pi - Real.pi / 4 by ring, Real.cos_two_pi_sub, Real.cos_pi_div_four]
private lemma sin_7pi_4 : Real.sin (7 * Real.pi / 4) = -Real.sqrt 2 / 2 := by
  rw [show 7 * Real.pi / 4 = 2 * Real.pi - Real.pi / 4 by ring, Real.sin_two_pi_sub, Real.sin_pi_div_four]; ring

structure PtJet2 (f : ℝ → E) where
  jx : Jet2 (fun x => f x 0)
  jy : Jet2 (fun x => f x 1)
  jz : Jet2 (fun x => f x 2)

def dotJet2 {f g : ℝ → E} (P : PtJet2 f) (Q : PtJet2 g) : Jet2 (fun x => ⟪f x, g x⟫) :=
  Jet2.congr (fun x => by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
    ring) (((P.jx.mul Q.jx).add (P.jy.mul Q.jy)).add (P.jz.mul Q.jz))

def polarExpPt (z0 : ℝ) (w θ : ℝ) (x : ℝ) : E := polar (z0 * Real.exp (w * x)) θ

lemma one_sub_sq_pos_sq : 0 < ((Jet2.const 1).sub ((Jet2.expLin (Real.sqrt codeQ) 1).mul (Jet2.expLin (Real.sqrt codeQ) 1))).c0 := by
  dsimp only [Jet2.sub, Jet2.mul, Jet2.const, Jet2.expLin]
  rw [Real.mul_self_sqrt codeQ_pos.le]
  exact sub_pos.mpr codeQ_lt_one

def polarExpPtJet (w θ : ℝ) : PtJet2 (polarExpPt (Real.sqrt codeQ) w θ) :=
  let jz := Jet2.expLin (Real.sqrt codeQ) w
  let jom := ((Jet2.const 1).sub (jz.mul jz)).congr (fun x => by simp only [_root_.sq])
  have hpos : 0 < jom.c0 := by
    dsimp only [jom, Jet2.congr, jz, Jet2.sub, Jet2.mul, Jet2.const, Jet2.expLin]
    rw [Real.mul_self_sqrt codeQ_pos.le]
    exact sub_pos.mpr codeQ_lt_one
  let js := jom.sqrt hpos
  ⟨Jet2.congr (fun _ => rfl) (js.mul (Jet2.const (Real.cos θ))),
   Jet2.congr (fun _ => rfl) (js.mul (Jet2.const (Real.sin θ))),
   Jet2.congr (fun _ => rfl) jz⟩


def polarRotPt (z θ w x : ℝ) : E := polar z (θ + w * x)

def polarRotPtJet (z θ w : ℝ) : PtJet2 (polarRotPt z θ w) :=
  let r := Real.sqrt (1 - z ^ 2)
  ⟨Jet2.congr (fun _ => rfl) ((Jet2.cosLin θ w).smul r),
   Jet2.congr (fun _ => rfl) ((Jet2.sinLin θ w).smul r),
   Jet2.congr (fun _ => rfl) (Jet2.const z)⟩

lemma sqrt_one_sub_neg_sq : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := by
  rw [neg_sq, Real.sq_sqrt codeQ_pos.le]

lemma sqrt_one_sub_sq : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := by
  rw [Real.sq_sqrt codeQ_pos.le]

def hPt0 (x : ℝ) : E := polarExpPt (Real.sqrt codeQ) 1 0 x
def hJet0 : PtJet2 hPt0 := polarExpPtJet 1 0
def hPt1 (x : ℝ) : E := polarRotPt (-Real.sqrt codeQ) (Real.pi / 4) 0 x
def hJet1 : PtJet2 hPt1 := polarRotPtJet (-Real.sqrt codeQ) (Real.pi / 4) 0
def hPt2 (x : ℝ) : E := polarExpPt (Real.sqrt codeQ) (-1) (Real.pi / 2) x
def hJet2 : PtJet2 hPt2 := polarExpPtJet (-1) (Real.pi / 2)
def hPt3 (x : ℝ) : E := polarRotPt (-Real.sqrt codeQ) (3 * Real.pi / 4) 0 x
def hJet3 : PtJet2 hPt3 := polarRotPtJet (-Real.sqrt codeQ) (3 * Real.pi / 4) 0
def hPt4 (x : ℝ) : E := polarExpPt (Real.sqrt codeQ) 1 Real.pi x
def hJet4 : PtJet2 hPt4 := polarExpPtJet 1 Real.pi
def hPt5 (x : ℝ) : E := polarRotPt (-Real.sqrt codeQ) (5 * Real.pi / 4) 0 x
def hJet5 : PtJet2 hPt5 := polarRotPtJet (-Real.sqrt codeQ) (5 * Real.pi / 4) 0
def hPt6 (x : ℝ) : E := polarExpPt (Real.sqrt codeQ) (-1) (3 * Real.pi / 2) x
def hJet6 : PtJet2 hPt6 := polarExpPtJet (-1) (3 * Real.pi / 2)
def hPt7 (x : ℝ) : E := polarRotPt (-Real.sqrt codeQ) (7 * Real.pi / 4) 0 x
def hJet7 : PtJet2 hPt7 := polarRotPtJet (-Real.sqrt codeQ) (7 * Real.pi / 4) 0
def gPt0 (x : ℝ) : E := polarRotPt (Real.sqrt codeQ) 0 0 x
def gJet0 : PtJet2 gPt0 := polarRotPtJet (Real.sqrt codeQ) 0 0
def gPt1 (x : ℝ) : E := polarRotPt (-Real.sqrt codeQ) (Real.pi / 4) 1 x
def gJet1 : PtJet2 gPt1 := polarRotPtJet (-Real.sqrt codeQ) (Real.pi / 4) 1
def gPt2 (x : ℝ) : E := polarRotPt (Real.sqrt codeQ) (Real.pi / 2) 0 x
def gJet2 : PtJet2 gPt2 := polarRotPtJet (Real.sqrt codeQ) (Real.pi / 2) 0
def gPt3 (x : ℝ) : E := polarRotPt (-Real.sqrt codeQ) (3 * Real.pi / 4) 1 x
def gJet3 : PtJet2 gPt3 := polarRotPtJet (-Real.sqrt codeQ) (3 * Real.pi / 4) 1
def gPt4 (x : ℝ) : E := polarRotPt (Real.sqrt codeQ) Real.pi 0 x
def gJet4 : PtJet2 gPt4 := polarRotPtJet (Real.sqrt codeQ) Real.pi 0
def gPt5 (x : ℝ) : E := polarRotPt (-Real.sqrt codeQ) (5 * Real.pi / 4) 1 x
def gJet5 : PtJet2 gPt5 := polarRotPtJet (-Real.sqrt codeQ) (5 * Real.pi / 4) 1
def gPt6 (x : ℝ) : E := polarRotPt (Real.sqrt codeQ) (3 * Real.pi / 2) 0 x
def gJet6 : PtJet2 gPt6 := polarRotPtJet (Real.sqrt codeQ) (3 * Real.pi / 2) 0
def gPt7 (x : ℝ) : E := polarRotPt (-Real.sqrt codeQ) (7 * Real.pi / 4) 1 x
def gJet7 : PtJet2 gPt7 := polarRotPtJet (-Real.sqrt codeQ) (7 * Real.pi / 4) 1

lemma inHalf_h_pts (x : ℝ) :
    inHalf codeQ x 0 0 0 = hPt0 x ∧ inHalf codeQ x 0 0 1 = hPt1 x ∧
    inHalf codeQ x 0 0 2 = hPt2 x ∧ inHalf codeQ x 0 0 3 = hPt3 x ∧
    inHalf codeQ x 0 0 4 = hPt4 x ∧ inHalf codeQ x 0 0 5 = hPt5 x ∧
    inHalf codeQ x 0 0 6 = hPt6 x ∧ inHalf codeQ x 0 0 7 = hPt7 x := by
  unfold inHalf hPt0 hPt1 hPt2 hPt3 hPt4 hPt5 hPt6 hPt7 polarExpPt polarRotPt
  have h8 := vec8_eval
    (polar (√codeQ * Real.exp x) 0)
    (polar (-(√codeQ * Real.exp 0)) (Real.pi / 4 + 0))
    (polar (√codeQ * Real.exp (-x)) (Real.pi / 2))
    (polar (-(√codeQ * Real.exp (-0))) (Real.pi / 4 + 0 + Real.pi / 2))
    (polar (√codeQ * Real.exp x) Real.pi)
    (polar (-(√codeQ * Real.exp 0)) (Real.pi / 4 + 0 + Real.pi))
    (polar (√codeQ * Real.exp (-x)) (3 * Real.pi / 2))
    (polar (-(√codeQ * Real.exp (-0))) (Real.pi / 4 + 0 + 3 * Real.pi / 2))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h8.1]; apply polar_congr <;> ring
  · rw [h8.2.1]; apply polar_congr <;> [simp; ring]
  · rw [h8.2.2.1]; apply polar_congr <;> ring
  · rw [h8.2.2.2.1]; apply polar_congr <;> [simp; ring]
  · rw [h8.2.2.2.2.1]; apply polar_congr <;> ring
  · rw [h8.2.2.2.2.2.1]; apply polar_congr <;> [simp; ring]
  · rw [h8.2.2.2.2.2.2.1]; apply polar_congr <;> ring
  · rw [h8.2.2.2.2.2.2.2]; apply polar_congr <;> [simp; ring]

lemma inHalf_g_pts (x : ℝ) :
    inHalf codeQ 0 0 x 0 = gPt0 x ∧ inHalf codeQ 0 0 x 1 = gPt1 x ∧
    inHalf codeQ 0 0 x 2 = gPt2 x ∧ inHalf codeQ 0 0 x 3 = gPt3 x ∧
    inHalf codeQ 0 0 x 4 = gPt4 x ∧ inHalf codeQ 0 0 x 5 = gPt5 x ∧
    inHalf codeQ 0 0 x 6 = gPt6 x ∧ inHalf codeQ 0 0 x 7 = gPt7 x := by
  unfold inHalf gPt0 gPt1 gPt2 gPt3 gPt4 gPt5 gPt6 gPt7 polarRotPt
  have h8 := vec8_eval
    (polar (√codeQ * Real.exp 0) 0)
    (polar (-(√codeQ * Real.exp 0)) (Real.pi / 4 + x))
    (polar (√codeQ * Real.exp (-0)) (Real.pi / 2))
    (polar (-(√codeQ * Real.exp (-0))) (Real.pi / 4 + x + Real.pi / 2))
    (polar (√codeQ * Real.exp 0) Real.pi)
    (polar (-(√codeQ * Real.exp 0)) (Real.pi / 4 + x + Real.pi))
    (polar (√codeQ * Real.exp (-0)) (3 * Real.pi / 2))
    (polar (-(√codeQ * Real.exp (-0))) (Real.pi / 4 + x + 3 * Real.pi / 2))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h8.1]; apply polar_congr <;> [simp; ring]
  · rw [h8.2.1]; apply polar_congr <;> [simp; ring]
  · rw [h8.2.2.1]; apply polar_congr <;> [simp; ring]
  · rw [h8.2.2.2.1]; apply polar_congr <;> [simp; ring]
  · rw [h8.2.2.2.2.1]; apply polar_congr <;> [simp; ring]
  · rw [h8.2.2.2.2.2.1]; apply polar_congr <;> [simp; ring]
  · rw [h8.2.2.2.2.2.2.1]; apply polar_congr <;> [simp; ring]
  · rw [h8.2.2.2.2.2.2.2]; apply polar_congr <;> [simp; ring]


def g0_0 : ℝ := (-1 / 7 : ℝ) + (2 / 7 : ℝ) * Real.sqrt 2
def g0_1 : ℝ := (-9 / 7 : ℝ) + (4 / 7 : ℝ) * Real.sqrt 2
def g0_2 : ℝ := (3 / 7 : ℝ) + (-6 / 7 : ℝ) * Real.sqrt 2


lemma polarExp_comps (w θ : ℝ) :
    let q_rt := Real.sqrt codeQ
    let sr := Real.sqrt (1 - codeQ)
    let J := polarExpPtJet w θ
    J.jx.c0 = sr * Real.cos θ ∧
    J.jx.c1 = (-w * codeQ / sr) * Real.cos θ ∧
    J.jx.c2 = (-w ^ 2 * codeQ * (2 - codeQ) / ((1 - codeQ) * sr)) * Real.cos θ ∧
    J.jy.c0 = sr * Real.sin θ ∧
    J.jy.c1 = (-w * codeQ / sr) * Real.sin θ ∧
    J.jy.c2 = (-w ^ 2 * codeQ * (2 - codeQ) / ((1 - codeQ) * sr)) * Real.sin θ ∧
    J.jz.c0 = q_rt ∧
    J.jz.c1 = q_rt * w ∧
    J.jz.c2 = q_rt * w ^ 2 := by
  set q_rt := Real.sqrt codeQ
  set sr := Real.sqrt (1 - codeQ)
  have hsq2 : q_rt ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq4 : q_rt ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : sr ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr_ne : sr ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'
  have hval : 1 - q_rt * q_rt = 1 - codeQ := by
    rw [Real.mul_self_sqrt codeQ_pos.le]
  have hsq1 : Real.sqrt (1 - q_rt * q_rt) = sr := by
    rw [hval]
  dsimp only [polarExpPtJet, Jet2.congr, Jet2.sqrt, Jet2.sub, Jet2.mul, Jet2.const, Jet2.expLin]
  rw [hsq1, hval]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · ring
  · field_simp [hsr_ne]; simp only [show Real.sqrt codeQ = q_rt from rfl]; ring_nf; simp only [hsq2, hsq4]; ring
  · field_simp [hsr_ne, h1mq_ne]; simp only [show Real.sqrt codeQ = q_rt from rfl]; ring_nf; simp only [hsq2, hsq4]; ring
  · ring
  · field_simp [hsr_ne]; simp only [show Real.sqrt codeQ = q_rt from rfl]; ring_nf; simp only [hsq2, hsq4]; ring
  · field_simp [hsr_ne, h1mq_ne]; simp only [show Real.sqrt codeQ = q_rt from rfl]; ring_nf; simp only [hsq2, hsq4]; ring


private lemma cos_3pi_2 : Real.cos (3 * Real.pi / 2) = 0 := by
  rw [show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two]; ring
private lemma sin_3pi_2 : Real.sin (3 * Real.pi / 2) = -1 := by
  rw [show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, Real.sin_add, Real.cos_pi, Real.sin_pi, Real.sin_pi_div_two]; ring


lemma hPair_0_1_eq (s : ℝ) :
    let J := dotJet2 hJet0 hJet1
    J.c0 = g0_0 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((11 / 196 : ℝ) + (3 / 98 : ℝ) * Real.sqrt 2) * s + ((-11 / 56 : ℝ) + (-3 / 28 : ℝ) * Real.sqrt 2) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'
  have hi := polarExp_comps (1) (0); dsimp only at hi
  dsimp only [dotJet2, hJet0, hJet1, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_0]
  rw [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2]
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma hPair_0_2_eq (s : ℝ) :
    let J := dotJet2 hJet0 hJet2
    J.c0 = g0_0 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = (0) * s + (0) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'
  have hi := polarExp_comps (1) (0); dsimp only at hi
  have hj := polarExp_comps (-1) (Real.pi / 2); dsimp only at hj
  dsimp only [dotJet2, hJet0, hJet2, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_0]
  rw [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2]
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma hPair_0_3_eq (s : ℝ) :
    let J := dotJet2 hJet0 hJet3
    J.c0 = g0_2 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((43 / 196 : ℝ) + (-15 / 98 : ℝ) * Real.sqrt 2) * s + ((19 / 56 : ℝ) + (-5 / 28 : ℝ) * Real.sqrt 2) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'
  have hi := polarExp_comps (1) (0); dsimp only at hi
  dsimp only [dotJet2, hJet0, hJet3, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_2]
  rw [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2]
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma hPair_0_4_eq (s : ℝ) :
    let J := dotJet2 hJet0 hJet4
    J.c0 = g0_1 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((72 / 49 : ℝ) + (-32 / 49 : ℝ) * Real.sqrt 2) * s + ((-4 / 7 : ℝ) + (8 / 7 : ℝ) * Real.sqrt 2) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'
  have hi := polarExp_comps (1) (0); dsimp only at hi
  have hj := polarExp_comps (1) (Real.pi); dsimp only at hj
  dsimp only [dotJet2, hJet0, hJet4, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_1]
  rw [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2]
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma hPair_0_5_eq (s : ℝ) :
    let J := dotJet2 hJet0 hJet5
    J.c0 = g0_2 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((43 / 196 : ℝ) + (-15 / 98 : ℝ) * Real.sqrt 2) * s + ((19 / 56 : ℝ) + (-5 / 28 : ℝ) * Real.sqrt 2) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'
  have hi := polarExp_comps (1) (0); dsimp only at hi
  dsimp only [dotJet2, hJet0, hJet5, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_2]
  rw [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2]
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma hPair_0_6_eq (s : ℝ) :
    let J := dotJet2 hJet0 hJet6
    J.c0 = g0_0 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = (0) * s + (0) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'
  have hi := polarExp_comps (1) (0); dsimp only at hi
  have hj := polarExp_comps (-1) (3 * Real.pi / 2); dsimp only at hj
  dsimp only [dotJet2, hJet0, hJet6, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_0]
  rw [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2]
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma hPair_0_7_eq (s : ℝ) :
    let J := dotJet2 hJet0 hJet7
    J.c0 = g0_0 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((11 / 196 : ℝ) + (3 / 98 : ℝ) * Real.sqrt 2) * s + ((-11 / 56 : ℝ) + (-3 / 28 : ℝ) * Real.sqrt 2) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'
  have hi := polarExp_comps (1) (0); dsimp only at hi
  dsimp only [dotJet2, hJet0, hJet7, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_0]
  rw [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2]
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma hPair_1_2_eq (s : ℝ) :
    let J := dotJet2 hJet1 hJet2
    J.c0 = g0_0 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((11 / 196 : ℝ) + (3 / 98 : ℝ) * Real.sqrt 2) * s + ((-11 / 56 : ℝ) + (-3 / 28 : ℝ) * Real.sqrt 2) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'
  have hj := polarExp_comps (-1) (Real.pi / 2); dsimp only at hj
  dsimp only [dotJet2, hJet1, hJet2, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_0]
  rw [hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2]
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma hPair_1_3_eq (s : ℝ) :
    let J := dotJet2 hJet1 hJet3
    J.c0 = g0_0 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = (0) * s + (0) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'

  dsimp only [dotJet2, hJet1, hJet3, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_0]
  
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma hPair_1_4_eq (s : ℝ) :
    let J := dotJet2 hJet1 hJet4
    J.c0 = g0_2 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((43 / 196 : ℝ) + (-15 / 98 : ℝ) * Real.sqrt 2) * s + ((19 / 56 : ℝ) + (-5 / 28 : ℝ) * Real.sqrt 2) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'
  have hj := polarExp_comps (1) (Real.pi); dsimp only at hj
  dsimp only [dotJet2, hJet1, hJet4, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_2]
  rw [hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2]
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma hPair_1_5_eq (s : ℝ) :
    let J := dotJet2 hJet1 hJet5
    J.c0 = g0_1 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = (0) * s + (0) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'

  dsimp only [dotJet2, hJet1, hJet5, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_1]
  
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma hPair_1_6_eq (s : ℝ) :
    let J := dotJet2 hJet1 hJet6
    J.c0 = g0_2 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((43 / 196 : ℝ) + (-15 / 98 : ℝ) * Real.sqrt 2) * s + ((19 / 56 : ℝ) + (-5 / 28 : ℝ) * Real.sqrt 2) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'
  have hj := polarExp_comps (-1) (3 * Real.pi / 2); dsimp only at hj
  dsimp only [dotJet2, hJet1, hJet6, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_2]
  rw [hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2]
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma hPair_1_7_eq (s : ℝ) :
    let J := dotJet2 hJet1 hJet7
    J.c0 = g0_0 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = (0) * s + (0) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'

  dsimp only [dotJet2, hJet1, hJet7, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_0]
  
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma hPair_2_3_eq (s : ℝ) :
    let J := dotJet2 hJet2 hJet3
    J.c0 = g0_0 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((11 / 196 : ℝ) + (3 / 98 : ℝ) * Real.sqrt 2) * s + ((-11 / 56 : ℝ) + (-3 / 28 : ℝ) * Real.sqrt 2) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'
  have hi := polarExp_comps (-1) (Real.pi / 2); dsimp only at hi
  dsimp only [dotJet2, hJet2, hJet3, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_0]
  rw [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2]
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma hPair_2_4_eq (s : ℝ) :
    let J := dotJet2 hJet2 hJet4
    J.c0 = g0_0 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = (0) * s + (0) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'
  have hi := polarExp_comps (-1) (Real.pi / 2); dsimp only at hi
  have hj := polarExp_comps (1) (Real.pi); dsimp only at hj
  dsimp only [dotJet2, hJet2, hJet4, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_0]
  rw [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2]
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma hPair_2_5_eq (s : ℝ) :
    let J := dotJet2 hJet2 hJet5
    J.c0 = g0_2 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((43 / 196 : ℝ) + (-15 / 98 : ℝ) * Real.sqrt 2) * s + ((19 / 56 : ℝ) + (-5 / 28 : ℝ) * Real.sqrt 2) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'
  have hi := polarExp_comps (-1) (Real.pi / 2); dsimp only at hi
  dsimp only [dotJet2, hJet2, hJet5, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_2]
  rw [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2]
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma hPair_2_6_eq (s : ℝ) :
    let J := dotJet2 hJet2 hJet6
    J.c0 = g0_1 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((72 / 49 : ℝ) + (-32 / 49 : ℝ) * Real.sqrt 2) * s + ((-4 / 7 : ℝ) + (8 / 7 : ℝ) * Real.sqrt 2) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'
  have hi := polarExp_comps (-1) (Real.pi / 2); dsimp only at hi
  have hj := polarExp_comps (-1) (3 * Real.pi / 2); dsimp only at hj
  dsimp only [dotJet2, hJet2, hJet6, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_1]
  rw [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2]
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma hPair_2_7_eq (s : ℝ) :
    let J := dotJet2 hJet2 hJet7
    J.c0 = g0_2 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((43 / 196 : ℝ) + (-15 / 98 : ℝ) * Real.sqrt 2) * s + ((19 / 56 : ℝ) + (-5 / 28 : ℝ) * Real.sqrt 2) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'
  have hi := polarExp_comps (-1) (Real.pi / 2); dsimp only at hi
  dsimp only [dotJet2, hJet2, hJet7, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_2]
  rw [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2]
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma hPair_3_4_eq (s : ℝ) :
    let J := dotJet2 hJet3 hJet4
    J.c0 = g0_0 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((11 / 196 : ℝ) + (3 / 98 : ℝ) * Real.sqrt 2) * s + ((-11 / 56 : ℝ) + (-3 / 28 : ℝ) * Real.sqrt 2) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'
  have hj := polarExp_comps (1) (Real.pi); dsimp only at hj
  dsimp only [dotJet2, hJet3, hJet4, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_0]
  rw [hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2]
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma hPair_3_5_eq (s : ℝ) :
    let J := dotJet2 hJet3 hJet5
    J.c0 = g0_0 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = (0) * s + (0) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'

  dsimp only [dotJet2, hJet3, hJet5, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_0]
  
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma hPair_3_6_eq (s : ℝ) :
    let J := dotJet2 hJet3 hJet6
    J.c0 = g0_2 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((43 / 196 : ℝ) + (-15 / 98 : ℝ) * Real.sqrt 2) * s + ((19 / 56 : ℝ) + (-5 / 28 : ℝ) * Real.sqrt 2) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'
  have hj := polarExp_comps (-1) (3 * Real.pi / 2); dsimp only at hj
  dsimp only [dotJet2, hJet3, hJet6, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_2]
  rw [hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2]
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma hPair_3_7_eq (s : ℝ) :
    let J := dotJet2 hJet3 hJet7
    J.c0 = g0_1 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = (0) * s + (0) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'

  dsimp only [dotJet2, hJet3, hJet7, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_1]
  
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma hPair_4_5_eq (s : ℝ) :
    let J := dotJet2 hJet4 hJet5
    J.c0 = g0_0 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((11 / 196 : ℝ) + (3 / 98 : ℝ) * Real.sqrt 2) * s + ((-11 / 56 : ℝ) + (-3 / 28 : ℝ) * Real.sqrt 2) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'
  have hi := polarExp_comps (1) (Real.pi); dsimp only at hi
  dsimp only [dotJet2, hJet4, hJet5, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_0]
  rw [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2]
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma hPair_4_6_eq (s : ℝ) :
    let J := dotJet2 hJet4 hJet6
    J.c0 = g0_0 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = (0) * s + (0) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'
  have hi := polarExp_comps (1) (Real.pi); dsimp only at hi
  have hj := polarExp_comps (-1) (3 * Real.pi / 2); dsimp only at hj
  dsimp only [dotJet2, hJet4, hJet6, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_0]
  rw [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2]
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma hPair_4_7_eq (s : ℝ) :
    let J := dotJet2 hJet4 hJet7
    J.c0 = g0_2 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((43 / 196 : ℝ) + (-15 / 98 : ℝ) * Real.sqrt 2) * s + ((19 / 56 : ℝ) + (-5 / 28 : ℝ) * Real.sqrt 2) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'
  have hi := polarExp_comps (1) (Real.pi); dsimp only at hi
  dsimp only [dotJet2, hJet4, hJet7, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_2]
  rw [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2]
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma hPair_5_6_eq (s : ℝ) :
    let J := dotJet2 hJet5 hJet6
    J.c0 = g0_0 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((11 / 196 : ℝ) + (3 / 98 : ℝ) * Real.sqrt 2) * s + ((-11 / 56 : ℝ) + (-3 / 28 : ℝ) * Real.sqrt 2) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'
  have hj := polarExp_comps (-1) (3 * Real.pi / 2); dsimp only at hj
  dsimp only [dotJet2, hJet5, hJet6, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_0]
  rw [hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2]
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma hPair_5_7_eq (s : ℝ) :
    let J := dotJet2 hJet5 hJet7
    J.c0 = g0_0 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = (0) * s + (0) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'

  dsimp only [dotJet2, hJet5, hJet7, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_0]
  
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma hPair_6_7_eq (s : ℝ) :
    let J := dotJet2 hJet6 hJet7
    J.c0 = g0_0 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((11 / 196 : ℝ) + (3 / 98 : ℝ) * Real.sqrt 2) * s + ((-11 / 56 : ℝ) + (-3 / 28 : ℝ) * Real.sqrt 2) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'
  have hi := polarExp_comps (-1) (3 * Real.pi / 2); dsimp only at hi
  dsimp only [dotJet2, hJet6, hJet7, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_0]
  rw [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2]
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma gPair_0_1_eq (s : ℝ) :
    let J := dotJet2 gJet0 gJet1
    J.c0 = g0_0 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((18 / 49 : ℝ) + (-8 / 49 : ℝ) * Real.sqrt 2) * s + ((1 / 7 : ℝ) + (-2 / 7 : ℝ) * Real.sqrt 2) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'

  dsimp only [dotJet2, gJet0, gJet1, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_0]
  
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma gPair_0_2_eq (s : ℝ) :
    let J := dotJet2 gJet0 gJet2
    J.c0 = g0_0 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = (0) * s + (0) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'

  dsimp only [dotJet2, gJet0, gJet2, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_0]
  
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma gPair_0_3_eq (s : ℝ) :
    let J := dotJet2 gJet0 gJet3
    J.c0 = g0_2 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((18 / 49 : ℝ) + (-8 / 49 : ℝ) * Real.sqrt 2) * s + ((-1 / 7 : ℝ) + (2 / 7 : ℝ) * Real.sqrt 2) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'

  dsimp only [dotJet2, gJet0, gJet3, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_2]
  
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma gPair_0_4_eq (s : ℝ) :
    let J := dotJet2 gJet0 gJet4
    J.c0 = g0_1 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = (0) * s + (0) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'

  dsimp only [dotJet2, gJet0, gJet4, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_1]
  
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma gPair_0_5_eq (s : ℝ) :
    let J := dotJet2 gJet0 gJet5
    J.c0 = g0_2 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((18 / 49 : ℝ) + (-8 / 49 : ℝ) * Real.sqrt 2) * s + ((-1 / 7 : ℝ) + (2 / 7 : ℝ) * Real.sqrt 2) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'

  dsimp only [dotJet2, gJet0, gJet5, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_2]
  
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma gPair_0_6_eq (s : ℝ) :
    let J := dotJet2 gJet0 gJet6
    J.c0 = g0_0 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = (0) * s + (0) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'

  dsimp only [dotJet2, gJet0, gJet6, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_0]
  
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma gPair_0_7_eq (s : ℝ) :
    let J := dotJet2 gJet0 gJet7
    J.c0 = g0_0 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((18 / 49 : ℝ) + (-8 / 49 : ℝ) * Real.sqrt 2) * s + ((1 / 7 : ℝ) + (-2 / 7 : ℝ) * Real.sqrt 2) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'

  dsimp only [dotJet2, gJet0, gJet7, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_0]
  
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma gPair_1_2_eq (s : ℝ) :
    let J := dotJet2 gJet1 gJet2
    J.c0 = g0_0 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((18 / 49 : ℝ) + (-8 / 49 : ℝ) * Real.sqrt 2) * s + ((1 / 7 : ℝ) + (-2 / 7 : ℝ) * Real.sqrt 2) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'

  dsimp only [dotJet2, gJet1, gJet2, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_0]
  
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma gPair_1_3_eq (s : ℝ) :
    let J := dotJet2 gJet1 gJet3
    J.c0 = g0_0 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = (0) * s + (0) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'

  dsimp only [dotJet2, gJet1, gJet3, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_0]
  
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma gPair_1_4_eq (s : ℝ) :
    let J := dotJet2 gJet1 gJet4
    J.c0 = g0_2 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((18 / 49 : ℝ) + (-8 / 49 : ℝ) * Real.sqrt 2) * s + ((-1 / 7 : ℝ) + (2 / 7 : ℝ) * Real.sqrt 2) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'

  dsimp only [dotJet2, gJet1, gJet4, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_2]
  
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma gPair_1_5_eq (s : ℝ) :
    let J := dotJet2 gJet1 gJet5
    J.c0 = g0_1 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = (0) * s + (0) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'

  dsimp only [dotJet2, gJet1, gJet5, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_1]
  
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma gPair_1_6_eq (s : ℝ) :
    let J := dotJet2 gJet1 gJet6
    J.c0 = g0_2 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((18 / 49 : ℝ) + (-8 / 49 : ℝ) * Real.sqrt 2) * s + ((-1 / 7 : ℝ) + (2 / 7 : ℝ) * Real.sqrt 2) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'

  dsimp only [dotJet2, gJet1, gJet6, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_2]
  
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma gPair_1_7_eq (s : ℝ) :
    let J := dotJet2 gJet1 gJet7
    J.c0 = g0_0 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = (0) * s + (0) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'

  dsimp only [dotJet2, gJet1, gJet7, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_0]
  
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma gPair_2_3_eq (s : ℝ) :
    let J := dotJet2 gJet2 gJet3
    J.c0 = g0_0 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((18 / 49 : ℝ) + (-8 / 49 : ℝ) * Real.sqrt 2) * s + ((1 / 7 : ℝ) + (-2 / 7 : ℝ) * Real.sqrt 2) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'

  dsimp only [dotJet2, gJet2, gJet3, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_0]
  
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma gPair_2_4_eq (s : ℝ) :
    let J := dotJet2 gJet2 gJet4
    J.c0 = g0_0 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = (0) * s + (0) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'

  dsimp only [dotJet2, gJet2, gJet4, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_0]
  
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma gPair_2_5_eq (s : ℝ) :
    let J := dotJet2 gJet2 gJet5
    J.c0 = g0_2 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((18 / 49 : ℝ) + (-8 / 49 : ℝ) * Real.sqrt 2) * s + ((-1 / 7 : ℝ) + (2 / 7 : ℝ) * Real.sqrt 2) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'

  dsimp only [dotJet2, gJet2, gJet5, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_2]
  
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma gPair_2_6_eq (s : ℝ) :
    let J := dotJet2 gJet2 gJet6
    J.c0 = g0_1 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = (0) * s + (0) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'

  dsimp only [dotJet2, gJet2, gJet6, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_1]
  
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma gPair_2_7_eq (s : ℝ) :
    let J := dotJet2 gJet2 gJet7
    J.c0 = g0_2 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((18 / 49 : ℝ) + (-8 / 49 : ℝ) * Real.sqrt 2) * s + ((-1 / 7 : ℝ) + (2 / 7 : ℝ) * Real.sqrt 2) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'

  dsimp only [dotJet2, gJet2, gJet7, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_2]
  
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma gPair_3_4_eq (s : ℝ) :
    let J := dotJet2 gJet3 gJet4
    J.c0 = g0_0 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((18 / 49 : ℝ) + (-8 / 49 : ℝ) * Real.sqrt 2) * s + ((1 / 7 : ℝ) + (-2 / 7 : ℝ) * Real.sqrt 2) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'

  dsimp only [dotJet2, gJet3, gJet4, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_0]
  
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma gPair_3_5_eq (s : ℝ) :
    let J := dotJet2 gJet3 gJet5
    J.c0 = g0_0 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = (0) * s + (0) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'

  dsimp only [dotJet2, gJet3, gJet5, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_0]
  
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma gPair_3_6_eq (s : ℝ) :
    let J := dotJet2 gJet3 gJet6
    J.c0 = g0_2 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((18 / 49 : ℝ) + (-8 / 49 : ℝ) * Real.sqrt 2) * s + ((-1 / 7 : ℝ) + (2 / 7 : ℝ) * Real.sqrt 2) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'

  dsimp only [dotJet2, gJet3, gJet6, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_2]
  
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma gPair_3_7_eq (s : ℝ) :
    let J := dotJet2 gJet3 gJet7
    J.c0 = g0_1 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = (0) * s + (0) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'

  dsimp only [dotJet2, gJet3, gJet7, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_1]
  
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma gPair_4_5_eq (s : ℝ) :
    let J := dotJet2 gJet4 gJet5
    J.c0 = g0_0 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((18 / 49 : ℝ) + (-8 / 49 : ℝ) * Real.sqrt 2) * s + ((1 / 7 : ℝ) + (-2 / 7 : ℝ) * Real.sqrt 2) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'

  dsimp only [dotJet2, gJet4, gJet5, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_0]
  
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma gPair_4_6_eq (s : ℝ) :
    let J := dotJet2 gJet4 gJet6
    J.c0 = g0_0 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = (0) * s + (0) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'

  dsimp only [dotJet2, gJet4, gJet6, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_0]
  
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma gPair_4_7_eq (s : ℝ) :
    let J := dotJet2 gJet4 gJet7
    J.c0 = g0_2 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((18 / 49 : ℝ) + (-8 / 49 : ℝ) * Real.sqrt 2) * s + ((-1 / 7 : ℝ) + (2 / 7 : ℝ) * Real.sqrt 2) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'

  dsimp only [dotJet2, gJet4, gJet7, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_2]
  
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma gPair_5_6_eq (s : ℝ) :
    let J := dotJet2 gJet5 gJet6
    J.c0 = g0_0 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((18 / 49 : ℝ) + (-8 / 49 : ℝ) * Real.sqrt 2) * s + ((1 / 7 : ℝ) + (-2 / 7 : ℝ) * Real.sqrt 2) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'

  dsimp only [dotJet2, gJet5, gJet6, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_0]
  
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma gPair_5_7_eq (s : ℝ) :
    let J := dotJet2 gJet5 gJet7
    J.c0 = g0_0 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = (0) * s + (0) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'

  dsimp only [dotJet2, gJet5, gJet7, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_0]
  
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


lemma gPair_6_7_eq (s : ℝ) :
    let J := dotJet2 gJet6 gJet7
    J.c0 = g0_0 ∧
    (J.c2 + s * J.c1 ^ 2) / 2 = ((18 / 49 : ℝ) + (-8 / 49 : ℝ) * Real.sqrt 2) * s + ((1 / 7 : ℝ) + (-2 / 7 : ℝ) * Real.sqrt 2) := by
  have hd2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hd2]
  have hd2_4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hd2_5 : (Real.sqrt 2) ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, hd2_4]
  have hd2_6 : (Real.sqrt 2) ^ 6 = 8 := by rw [pow_succ, hd2_5]; nlinarith only [hd2]
  have hsq2 : (Real.sqrt codeQ) ^ 2 = codeQ := Real.sq_sqrt codeQ_pos.le
  have hsq3 : (Real.sqrt codeQ) ^ 3 = codeQ * Real.sqrt codeQ := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt codeQ) ^ 4 = codeQ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
  have hsr2 : (Real.sqrt (1 - codeQ)) ^ 2 = 1 - codeQ := Real.sq_sqrt one_sub_codeQ_pos.le
  have hsr3 : (Real.sqrt (1 - codeQ)) ^ 3 = (1 - codeQ) * Real.sqrt (1 - codeQ) := by rw [pow_succ, hsr2]
  have hsr4 : (Real.sqrt (1 - codeQ)) ^ 4 = (1 - codeQ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsr2]
  have hsr_neg : Real.sqrt (1 - (-Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_neg_sq
  have hsr_pos' : Real.sqrt (1 - (Real.sqrt codeQ) ^ 2) = Real.sqrt (1 - codeQ) := sqrt_one_sub_sq
  have hsr_ne : Real.sqrt (1 - codeQ) ≠ 0 := (Real.sqrt_pos.mpr one_sub_codeQ_pos).ne'
  have h1mq_ne : 1 - codeQ ≠ 0 := one_sub_codeQ_pos.ne'

  dsimp only [dotJet2, gJet6, gJet7, polarRotPtJet, Jet2.congr, Jet2.add, Jet2.mul, Jet2.smul, Jet2.const, Jet2.cosLin, Jet2.sinLin, g0_0]
  
  simp only [hsr_neg, hsr_pos', Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, cos_3pi_2, sin_3pi_2, cos_pi_4, sin_pi_4, cos_3pi_4, sin_3pi_4, cos_5pi_4, sin_5pi_4, cos_7pi_4, sin_7pi_4]
  constructor <;> (
    field_simp [hsr_ne, h1mq_ne]
    ring_nf
    try simp only [hsq2, hsq3, hsq4, hsr2, hsr3, hsr4]
    try ring_nf
    try simp only [codeQ_eq_d2]
    try ring_nf
    try simp only [hd2, hd2_3, hd2_4, hd2_5, hd2_6]
    try ring)


private lemma softExp_c2_div (s : ℝ) (hs : s ≠ 0) {g : ℝ → ℝ} (J : Jet2 g) :
    (Jet2.softExpComp s hs J).c2 / 2 = ((J.c2 + s * J.c1 ^ 2) / 2) * Real.exp (s * J.c0) := by
  dsimp only [Jet2.softExpComp]; ring

def eightAlphaFormula (s : ℝ) : ℝ :=
  let d2 := Real.sqrt 2
  (((20 / 7 : ℝ) + (16 / 7 : ℝ) * d2) * s + ((-10 : ℝ) + (-8 : ℝ) * d2)) * Real.exp (g0_0 * s) +
  (((-32 / 7 : ℝ) + (64 / 7 : ℝ) * d2) * s + (16 : ℝ)) * Real.exp (g0_1 * s) +
  (((-44 / 7 : ℝ) + (32 / 7 : ℝ) * d2) * s + ((-6 : ℝ) + (8 : ℝ) * d2)) * Real.exp (g0_2 * s)

def eightSigmaFormula (s : ℝ) : ℝ :=
  let d2 := Real.sqrt 2
  ((16 : ℝ) * s + ((-32 : ℝ) + (-8 : ℝ) * d2)) * Real.exp (g0_0 * s) +
  (((192 : ℝ) + (-128 : ℝ) * d2) * s + ((-160 : ℝ) + (128 : ℝ) * d2)) * Real.exp (g0_1 * s) +
  (((144 : ℝ) + (-96 : ℝ) * d2) * s + ((192 : ℝ) + (-120 : ℝ) * d2)) * Real.exp (g0_2 * s)

lemma eightAlpha_eq (s : ℝ) (hs : s ≠ 0) :
    eightAlpha s = eightAlphaFormula s := by
  let J : Jet2 (fun x => Energy (dot (softExp s)) (inHalf codeQ x 0 0)) :=
    Jet2.congr (fun x => by
      have hp := inHalf_h_pts x
      unfold Energy dot softExp
      try simp only [id_eq, Pi.zero_apply]
      rw [sum_pairs_8, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2]) (((((((((((((((((((((((((((((Jet2.softExpComp s hs (dotJet2 hJet0 hJet1)).add (Jet2.softExpComp s hs (dotJet2 hJet0 hJet2))).add (Jet2.softExpComp s hs (dotJet2 hJet0 hJet3))).add (Jet2.softExpComp s hs (dotJet2 hJet0 hJet4))).add (Jet2.softExpComp s hs (dotJet2 hJet0 hJet5))).add (Jet2.softExpComp s hs (dotJet2 hJet0 hJet6))).add (Jet2.softExpComp s hs (dotJet2 hJet0 hJet7))).add (Jet2.softExpComp s hs (dotJet2 hJet1 hJet2))).add (Jet2.softExpComp s hs (dotJet2 hJet1 hJet3))).add (Jet2.softExpComp s hs (dotJet2 hJet1 hJet4))).add (Jet2.softExpComp s hs (dotJet2 hJet1 hJet5))).add (Jet2.softExpComp s hs (dotJet2 hJet1 hJet6))).add (Jet2.softExpComp s hs (dotJet2 hJet1 hJet7))).add (Jet2.softExpComp s hs (dotJet2 hJet2 hJet3))).add (Jet2.softExpComp s hs (dotJet2 hJet2 hJet4))).add (Jet2.softExpComp s hs (dotJet2 hJet2 hJet5))).add (Jet2.softExpComp s hs (dotJet2 hJet2 hJet6))).add (Jet2.softExpComp s hs (dotJet2 hJet2 hJet7))).add (Jet2.softExpComp s hs (dotJet2 hJet3 hJet4))).add (Jet2.softExpComp s hs (dotJet2 hJet3 hJet5))).add (Jet2.softExpComp s hs (dotJet2 hJet3 hJet6))).add (Jet2.softExpComp s hs (dotJet2 hJet3 hJet7))).add (Jet2.softExpComp s hs (dotJet2 hJet4 hJet5))).add (Jet2.softExpComp s hs (dotJet2 hJet4 hJet6))).add (Jet2.softExpComp s hs (dotJet2 hJet4 hJet7))).add (Jet2.softExpComp s hs (dotJet2 hJet5 hJet6))).add (Jet2.softExpComp s hs (dotJet2 hJet5 hJet7))).add (Jet2.softExpComp s hs (dotJet2 hJet6 hJet7))))
  have h2 := J.eq_iteratedDeriv_two
  unfold eightAlpha heightCoef cfLine
  have h2' : iteratedDeriv 2 (fun x => Energy (dot (softExp s)) (inHalf codeQ (id x) ((0 : ℝ → ℝ) x) ((0 : ℝ → ℝ) x))) 0 = J.c2 := by
    simpa [id_eq, Pi.zero_apply] using h2
  rw [h2']
  norm_num [Nat.factorial]
  have hp_0_1 := hPair_0_1_eq s
  have hp_0_2 := hPair_0_2_eq s
  have hp_0_3 := hPair_0_3_eq s
  have hp_0_4 := hPair_0_4_eq s
  have hp_0_5 := hPair_0_5_eq s
  have hp_0_6 := hPair_0_6_eq s
  have hp_0_7 := hPair_0_7_eq s
  have hp_1_2 := hPair_1_2_eq s
  have hp_1_3 := hPair_1_3_eq s
  have hp_1_4 := hPair_1_4_eq s
  have hp_1_5 := hPair_1_5_eq s
  have hp_1_6 := hPair_1_6_eq s
  have hp_1_7 := hPair_1_7_eq s
  have hp_2_3 := hPair_2_3_eq s
  have hp_2_4 := hPair_2_4_eq s
  have hp_2_5 := hPair_2_5_eq s
  have hp_2_6 := hPair_2_6_eq s
  have hp_2_7 := hPair_2_7_eq s
  have hp_3_4 := hPair_3_4_eq s
  have hp_3_5 := hPair_3_5_eq s
  have hp_3_6 := hPair_3_6_eq s
  have hp_3_7 := hPair_3_7_eq s
  have hp_4_5 := hPair_4_5_eq s
  have hp_4_6 := hPair_4_6_eq s
  have hp_4_7 := hPair_4_7_eq s
  have hp_5_6 := hPair_5_6_eq s
  have hp_5_7 := hPair_5_7_eq s
  have hp_6_7 := hPair_6_7_eq s
  dsimp only [J, Jet2.congr, Jet2.add]
  simp only [add_div, softExp_c2_div, hp_0_1.1, hp_0_1.2, hp_0_2.1, hp_0_2.2, hp_0_3.1, hp_0_3.2, hp_0_4.1, hp_0_4.2, hp_0_5.1, hp_0_5.2, hp_0_6.1, hp_0_6.2, hp_0_7.1, hp_0_7.2, hp_1_2.1, hp_1_2.2, hp_1_3.1, hp_1_3.2, hp_1_4.1, hp_1_4.2, hp_1_5.1, hp_1_5.2, hp_1_6.1, hp_1_6.2, hp_1_7.1, hp_1_7.2, hp_2_3.1, hp_2_3.2, hp_2_4.1, hp_2_4.2, hp_2_5.1, hp_2_5.2, hp_2_6.1, hp_2_6.2, hp_2_7.1, hp_2_7.2, hp_3_4.1, hp_3_4.2, hp_3_5.1, hp_3_5.2, hp_3_6.1, hp_3_6.2, hp_3_7.1, hp_3_7.2, hp_4_5.1, hp_4_5.2, hp_4_6.1, hp_4_6.2, hp_4_7.1, hp_4_7.2, hp_5_6.1, hp_5_6.2, hp_5_7.1, hp_5_7.2, hp_6_7.1, hp_6_7.2]
  simp only [mul_comm s g0_0, mul_comm s g0_1, mul_comm s g0_2]
  set d2 := Real.sqrt 2
  have hd2 : d2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h_inv_q : codeQ⁻¹ = 1 + 2 * d2 := by
    apply inv_eq_of_mul_eq_one_right
    rw [codeQ_eq_d2, show Real.sqrt 2 = d2 from rfl]
    ring_nf
    simp only [hd2]
    ring
  rw [div_eq_mul_inv, h_inv_q]
  unfold eightAlphaFormula
  dsimp only
  simp only [show Real.sqrt 2 = d2 from rfl]
  ring_nf
  simp only [hd2]
  ring

lemma eightSigma_eq (s : ℝ) (hs : s ≠ 0) :
    eightSigma s = eightSigmaFormula s := by
  let Jg : Jet2 (fun x => Energy (dot (softExp s)) (inHalf codeQ 0 0 x)) :=
    Jet2.congr (fun x => by
      have hp := inHalf_g_pts x
      unfold Energy dot softExp
      try simp only [id_eq, Pi.zero_apply]
      rw [sum_pairs_8, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2]) (((((((((((((((((((((((((((((Jet2.softExpComp s hs (dotJet2 gJet0 gJet1)).add (Jet2.softExpComp s hs (dotJet2 gJet0 gJet2))).add (Jet2.softExpComp s hs (dotJet2 gJet0 gJet3))).add (Jet2.softExpComp s hs (dotJet2 gJet0 gJet4))).add (Jet2.softExpComp s hs (dotJet2 gJet0 gJet5))).add (Jet2.softExpComp s hs (dotJet2 gJet0 gJet6))).add (Jet2.softExpComp s hs (dotJet2 gJet0 gJet7))).add (Jet2.softExpComp s hs (dotJet2 gJet1 gJet2))).add (Jet2.softExpComp s hs (dotJet2 gJet1 gJet3))).add (Jet2.softExpComp s hs (dotJet2 gJet1 gJet4))).add (Jet2.softExpComp s hs (dotJet2 gJet1 gJet5))).add (Jet2.softExpComp s hs (dotJet2 gJet1 gJet6))).add (Jet2.softExpComp s hs (dotJet2 gJet1 gJet7))).add (Jet2.softExpComp s hs (dotJet2 gJet2 gJet3))).add (Jet2.softExpComp s hs (dotJet2 gJet2 gJet4))).add (Jet2.softExpComp s hs (dotJet2 gJet2 gJet5))).add (Jet2.softExpComp s hs (dotJet2 gJet2 gJet6))).add (Jet2.softExpComp s hs (dotJet2 gJet2 gJet7))).add (Jet2.softExpComp s hs (dotJet2 gJet3 gJet4))).add (Jet2.softExpComp s hs (dotJet2 gJet3 gJet5))).add (Jet2.softExpComp s hs (dotJet2 gJet3 gJet6))).add (Jet2.softExpComp s hs (dotJet2 gJet3 gJet7))).add (Jet2.softExpComp s hs (dotJet2 gJet4 gJet5))).add (Jet2.softExpComp s hs (dotJet2 gJet4 gJet6))).add (Jet2.softExpComp s hs (dotJet2 gJet4 gJet7))).add (Jet2.softExpComp s hs (dotJet2 gJet5 gJet6))).add (Jet2.softExpComp s hs (dotJet2 gJet5 gJet7))).add (Jet2.softExpComp s hs (dotJet2 gJet6 gJet7))))
  have hg2 := Jg.eq_iteratedDeriv_two
  have hal := eightAlpha_eq s hs
  have hgamma : eightGamma s =
      let d2 := Real.sqrt 2
      ((((288 / 49 : ℝ) + (-128 / 49 : ℝ) * d2) * s + ((16 / 7 : ℝ) + (-32 / 7 : ℝ) * d2)) * Real.exp (g0_0 * s) +
       (((288 / 49 : ℝ) + (-128 / 49 : ℝ) * d2) * s + ((-16 / 7 : ℝ) + (32 / 7 : ℝ) * d2)) * Real.exp (g0_2 * s)) := by
    unfold eightGamma cfLine
    have hg2' : iteratedDeriv 2 (fun x => Energy (dot (softExp s)) (inHalf codeQ ((0 : ℝ → ℝ) x) ((0 : ℝ → ℝ) x) (id x))) 0 = Jg.c2 := by
      simpa [id_eq, Pi.zero_apply] using hg2
    rw [hg2']
    norm_num [Nat.factorial]
    have hp_0_1 := gPair_0_1_eq s
    have hp_0_2 := gPair_0_2_eq s
    have hp_0_3 := gPair_0_3_eq s
    have hp_0_4 := gPair_0_4_eq s
    have hp_0_5 := gPair_0_5_eq s
    have hp_0_6 := gPair_0_6_eq s
    have hp_0_7 := gPair_0_7_eq s
    have hp_1_2 := gPair_1_2_eq s
    have hp_1_3 := gPair_1_3_eq s
    have hp_1_4 := gPair_1_4_eq s
    have hp_1_5 := gPair_1_5_eq s
    have hp_1_6 := gPair_1_6_eq s
    have hp_1_7 := gPair_1_7_eq s
    have hp_2_3 := gPair_2_3_eq s
    have hp_2_4 := gPair_2_4_eq s
    have hp_2_5 := gPair_2_5_eq s
    have hp_2_6 := gPair_2_6_eq s
    have hp_2_7 := gPair_2_7_eq s
    have hp_3_4 := gPair_3_4_eq s
    have hp_3_5 := gPair_3_5_eq s
    have hp_3_6 := gPair_3_6_eq s
    have hp_3_7 := gPair_3_7_eq s
    have hp_4_5 := gPair_4_5_eq s
    have hp_4_6 := gPair_4_6_eq s
    have hp_4_7 := gPair_4_7_eq s
    have hp_5_6 := gPair_5_6_eq s
    have hp_5_7 := gPair_5_7_eq s
    have hp_6_7 := gPair_6_7_eq s
    dsimp only [Jg, Jet2.congr, Jet2.add]
    simp only [add_div, softExp_c2_div, hp_0_1.1, hp_0_1.2, hp_0_2.1, hp_0_2.2, hp_0_3.1, hp_0_3.2, hp_0_4.1, hp_0_4.2, hp_0_5.1, hp_0_5.2, hp_0_6.1, hp_0_6.2, hp_0_7.1, hp_0_7.2, hp_1_2.1, hp_1_2.2, hp_1_3.1, hp_1_3.2, hp_1_4.1, hp_1_4.2, hp_1_5.1, hp_1_5.2, hp_1_6.1, hp_1_6.2, hp_1_7.1, hp_1_7.2, hp_2_3.1, hp_2_3.2, hp_2_4.1, hp_2_4.2, hp_2_5.1, hp_2_5.2, hp_2_6.1, hp_2_6.2, hp_2_7.1, hp_2_7.2, hp_3_4.1, hp_3_4.2, hp_3_5.1, hp_3_5.2, hp_3_6.1, hp_3_6.2, hp_3_7.1, hp_3_7.2, hp_4_5.1, hp_4_5.2, hp_4_6.1, hp_4_6.2, hp_4_7.1, hp_4_7.2, hp_5_6.1, hp_5_6.2, hp_5_7.1, hp_5_7.2, hp_6_7.1, hp_6_7.2]
    simp only [mul_comm s g0_0, mul_comm s g0_1, mul_comm s g0_2]
    set d2 := Real.sqrt 2
    ring
  unfold eightSigma
  rw [hal, hgamma]
  set d2 := Real.sqrt 2
  have hd2 : d2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd2_3 : d2 ^ 3 = 2 * d2 := by rw [pow_succ, hd2]
  have hd2_4 : d2 ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hd2]; norm_num
  have hfac1 : (codeQ * eightK ^ 2)⁻¹ = 8 * d2 - 10 := by
    apply inv_eq_of_mul_eq_one_right
    unfold eightK; rw [codeQ_eq_d2, show Real.sqrt 2 = d2 from rfl]
    have hd2_ne : d2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hd2_ne]
    ring_nf
    simp only [hd2, hd2_3, hd2_4]
    ring
  have hfac2 : ((1 - codeQ) ^ 2)⁻¹ = (9 + 4 * d2) / 8 := by
    apply inv_eq_of_mul_eq_one_right
    rw [codeQ_eq_d2, show Real.sqrt 2 = d2 from rfl]
    ring_nf
    simp only [hd2, hd2_3, hd2_4]
    ring
  rw [div_eq_mul_inv (eightAlphaFormula s), div_eq_mul_inv (2 * _), hfac1, hfac2]
  unfold eightAlphaFormula eightSigmaFormula
  dsimp only
  simp only [show Real.sqrt 2 = d2 from rfl]
  ring_nf
  simp only [hd2, hd2_3]
  ring

def e_1 : ℝ := g0_0 - g0_1
def e_2 : ℝ := g0_0 - g0_2

def AlphaNorm (s : ℝ) : ℝ :=
  let d2 := Real.sqrt 2
  (((20 / 7 : ℝ) + (16 / 7 : ℝ) * d2) * s + ((-10 : ℝ) + (-8 : ℝ) * d2)) +
  (((-32 / 7 : ℝ) + (64 / 7 : ℝ) * d2) * s + (16 : ℝ)) * Real.exp (-(e_1 * s)) +
  (((-44 / 7 : ℝ) + (32 / 7 : ℝ) * d2) * s + ((-6 : ℝ) + (8 : ℝ) * d2)) * Real.exp (-(e_2 * s))

def AlphaNormDeriv (s : ℝ) : ℝ :=
  let d2 := Real.sqrt 2
  ((20 / 7 : ℝ) + (16 / 7 : ℝ) * d2) +
  ((( -32 / 7 : ℝ) + (64 / 7 : ℝ) * d2) - e_1 * (((-32 / 7 : ℝ) + (64 / 7 : ℝ) * d2) * s + (16 : ℝ))) * Real.exp (-(e_1 * s)) +
  ((( -44 / 7 : ℝ) + (32 / 7 : ℝ) * d2) - e_2 * (((-44 / 7 : ℝ) + (32 / 7 : ℝ) * d2) * s + ((-6 : ℝ) + (8 : ℝ) * d2))) * Real.exp (-(e_2 * s))

def SigmaNorm (s : ℝ) : ℝ :=
  let d2 := Real.sqrt 2
  ((16 : ℝ) * s + ((-32 : ℝ) + (-8 : ℝ) * d2)) +
  (((192 : ℝ) + (-128 : ℝ) * d2) * s + ((-160 : ℝ) + (128 : ℝ) * d2)) * Real.exp (-(e_1 * s)) +
  (((144 : ℝ) + (-96 : ℝ) * d2) * s + ((192 : ℝ) + (-120 : ℝ) * d2)) * Real.exp (-(e_2 * s))

def SigmaNormDeriv (s : ℝ) : ℝ :=
  let d2 := Real.sqrt 2
  (16 : ℝ) +
  (((192 : ℝ) + (-128 : ℝ) * d2) - e_1 * (((192 : ℝ) + (-128 : ℝ) * d2) * s + ((-160 : ℝ) + (128 : ℝ) * d2))) * Real.exp (-(e_1 * s)) +
  (((144 : ℝ) + (-96 : ℝ) * d2) - e_2 * (((144 : ℝ) + (-96 : ℝ) * d2) * s + ((192 : ℝ) + (-120 : ℝ) * d2))) * Real.exp (-(e_2 * s))

lemma eightAlphaFormula_eq_mul_AlphaNorm (s : ℝ) :
    eightAlphaFormula s = Real.exp (g0_0 * s) * AlphaNorm s := by
  unfold eightAlphaFormula AlphaNorm e_1 e_2
  have h1 : Real.exp (g0_1 * s) = Real.exp (g0_0 * s) * Real.exp (-((g0_0 - g0_1) * s)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (g0_2 * s) = Real.exp (g0_0 * s) * Real.exp (-((g0_0 - g0_2) * s)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1, h2]; ring

lemma eightSigmaFormula_eq_mul_SigmaNorm (s : ℝ) :
    eightSigmaFormula s = Real.exp (g0_0 * s) * SigmaNorm s := by
  unfold eightSigmaFormula SigmaNorm e_1 e_2
  have h1 : Real.exp (g0_1 * s) = Real.exp (g0_0 * s) * Real.exp (-((g0_0 - g0_1) * s)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (g0_2 * s) = Real.exp (g0_0 * s) * Real.exp (-((g0_0 - g0_2) * s)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1, h2]; ring

lemma hasDerivAt_AlphaNorm (s : ℝ) : HasDerivAt AlphaNorm (AlphaNormDeriv s) s := by
  have hd1 : HasDerivAt (fun t => Real.exp (-(e_1 * t))) ((-e_1) * Real.exp (-(e_1 * s))) s := by
    simpa [mul_comm, neg_mul] using ((hasDerivAt_id s).const_mul (-e_1)).exp
  have hd2 : HasDerivAt (fun t => Real.exp (-(e_2 * t))) ((-e_2) * Real.exp (-(e_2 * s))) s := by
    simpa [mul_comm, neg_mul] using ((hasDerivAt_id s).const_mul (-e_2)).exp
  set d2 := Real.sqrt 2
  have hl0 := ((hasDerivAt_id s).const_mul ((20 / 7 : ℝ) + (16 / 7 : ℝ) * d2)).add_const ((-10 : ℝ) + (-8 : ℝ) * d2)
  have hl1 := ((hasDerivAt_id s).const_mul ((-32 / 7 : ℝ) + (64 / 7 : ℝ) * d2)).add_const (16 : ℝ)
  have hl2 := ((hasDerivAt_id s).const_mul ((-44 / 7 : ℝ) + (32 / 7 : ℝ) * d2)).add_const ((-6 : ℝ) + (8 : ℝ) * d2)
  have hall := ((hl0.fun_add (hl1.fun_mul hd1)).fun_add (hl2.fun_mul hd2))
  refine hall.congr_deriv ?_
  unfold AlphaNormDeriv
  simp only [id_eq]
  dsimp only [d2]
  ring

lemma hasDerivAt_SigmaNorm (s : ℝ) : HasDerivAt SigmaNorm (SigmaNormDeriv s) s := by
  have hd1 : HasDerivAt (fun t => Real.exp (-(e_1 * t))) ((-e_1) * Real.exp (-(e_1 * s))) s := by
    simpa [mul_comm, neg_mul] using ((hasDerivAt_id s).const_mul (-e_1)).exp
  have hd2 : HasDerivAt (fun t => Real.exp (-(e_2 * t))) ((-e_2) * Real.exp (-(e_2 * s))) s := by
    simpa [mul_comm, neg_mul] using ((hasDerivAt_id s).const_mul (-e_2)).exp
  set d2 := Real.sqrt 2
  have hl0 := ((hasDerivAt_id s).const_mul (16 : ℝ)).add_const ((-32 : ℝ) + (-8 : ℝ) * d2)
  have hl1 := ((hasDerivAt_id s).const_mul ((192 : ℝ) + (-128 : ℝ) * d2)).add_const ((-160 : ℝ) + (128 : ℝ) * d2)
  have hl2 := ((hasDerivAt_id s).const_mul ((144 : ℝ) + (-96 : ℝ) * d2)).add_const ((192 : ℝ) + (-120 : ℝ) * d2)
  have hall := ((hl0.fun_add (hl1.fun_mul hd1)).fun_add (hl2.fun_mul hd2))
  refine hall.congr_deriv ?_
  unfold SigmaNormDeriv
  simp only [id_eq]
  dsimp only [d2]
  ring

lemma alphaNorm_tail_pos {s : ℝ} (hs : 8 ≤ s) : 0 < AlphaNorm s := by
  set d2 := Real.sqrt 2
  have hd2_lo : (141421 / 100000 : ℝ) < d2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 141421 / 100000)]
    apply Real.sqrt_lt_sqrt (by norm_num); norm_num
  have hd2_hi : d2 < (141422 / 100000 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 141422 / 100000)]
    apply Real.sqrt_lt_sqrt (by norm_num); norm_num
  unfold AlphaNorm
  dsimp only
  have h0 : 0 < ((20 / 7 : ℝ) + (16 / 7 : ℝ) * d2) * s + ((-10 : ℝ) + (-8 : ℝ) * d2) := by nlinarith only [hd2_lo, hd2_hi, hs]
  have h1 : 0 < ((-32 / 7 : ℝ) + (64 / 7 : ℝ) * d2) * s + (16 : ℝ) := by nlinarith only [hd2_lo, hd2_hi, hs]
  have h2 : 0 < ((-44 / 7 : ℝ) + (32 / 7 : ℝ) * d2) * s + ((-6 : ℝ) + (8 : ℝ) * d2) := by nlinarith only [hd2_lo, hd2_hi, hs]
  have he1 := Real.exp_pos (-(e_1 * s))
  have he2 := Real.exp_pos (-(e_2 * s))
  nlinarith only [h0, h1, h2, he1, he2]

lemma sigmaNorm_tail_pos {s : ℝ} (hs : 8 ≤ s) : 0 < SigmaNorm s := by
  set d2 := Real.sqrt 2
  have hd2_lo : (141421 / 100000 : ℝ) < d2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 141421 / 100000)]
    apply Real.sqrt_lt_sqrt (by norm_num); norm_num
  have hd2_hi : d2 < (141422 / 100000 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 141422 / 100000)]
    apply Real.sqrt_lt_sqrt (by norm_num); norm_num
  unfold SigmaNorm
  dsimp only
  have h0 : 0 < (16 : ℝ) * s + ((-32 : ℝ) + (-8 : ℝ) * d2) := by nlinarith only [hd2_lo, hd2_hi, hs]
  have h1 : 0 < ((192 : ℝ) + (-128 : ℝ) * d2) * s + ((-160 : ℝ) + (128 : ℝ) * d2) := by nlinarith only [hd2_lo, hd2_hi, hs]
  have h2 : 0 < ((144 : ℝ) + (-96 : ℝ) * d2) * s + ((192 : ℝ) + (-120 : ℝ) * d2) := by nlinarith only [hd2_lo, hd2_hi, hs]
  have he1 := Real.exp_pos (-(e_1 * s))
  have he2 := Real.exp_pos (-(e_2 * s))
  nlinarith only [h0, h1, h2, he1, he2]

end
end Sphere.Work.M536
