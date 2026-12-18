import SphereWork.M818.M1Geometry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Sphere Sphere.Tasks
open Sphere.Proofs.M818M2

namespace Sphere.Proofs.M818M1

lemma sq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

lemma rr_cube : rr ^ 3 = rr / 2 := by
  rw [show rr ^ 3 = rr ^ 2 * rr by ring, rr_sq]; ring

lemma rr_four : rr ^ 4 = 1 / 4 := by
  rw [show rr ^ 4 = (rr ^ 2) ^ 2 by ring, rr_sq]; norm_num

lemma rr_five : rr ^ 5 = rr / 4 := by
  rw [show rr ^ 5 = rr ^ 4 * rr by ring, rr_four]; ring

lemma rr_six : rr ^ 6 = 1 / 8 := by
  rw [show rr ^ 6 = (rr ^ 2) ^ 3 by ring, rr_sq]; norm_num

lemma rr_seven : rr ^ 7 = rr / 8 := by
  rw [show rr ^ 7 = rr ^ 6 * rr by ring, rr_six]; ring

lemma rr_eight : rr ^ 8 = 1 / 16 := by
  rw [show rr ^ 8 = (rr ^ 2) ^ 4 by ring, rr_sq]; norm_num

def t1 (q : ℝ) : ℝ := q
def t2 (q : ℝ) : ℝ := 2 * q - 1
def t3 (q : ℝ) : ℝ := -q + rr * (1 - q)
def t4 (q : ℝ) : ℝ := -q - rr * (1 - q)

def tval (q : ℝ) (l : Fin 5) : ℝ := ![t1 q, t2 q, t3 q, t4 q, 1] l

def cls (i j : Fin 8) : Fin 5 :=
  match (j.val + 8 - i.val) % 8 with
  | 0 => 4
  | 2 | 6 => 0
  | 4 => 1
  | 1 | 7 => 2
  | 3 | 5 => 3
  | _ => 4

lemma inner_Xc_cls (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (i j : Fin 8) :
    ⟪Xc q i, Xc q j⟫ = tval q (cls i j) := by
  fin_cases i <;> fin_cases j <;>
    (rw [inner_Xc_formula q hq0 hq1]
     simp [cls, tval, t1, t2, t3, t4, cc, ss, eta, rr])
  all_goals
    try ring_nf
    try rw [rr_sq]
    try rw [sq2_sq]
    try ring


def Qlin (q : ℝ) (G H : Fin 5 → ℝ) (u w : Fin 8 → ℝ) : ℝ :=
  (1 / 2) * ∑ i : Fin 8, ∑ j : Fin 8,
    if i = j then 0 else
    (H (cls i j) * (edgeD (Xc q) (Vvel q u w) i j) ^ 2 +
     G (cls i j) * (2 * ⟪Vvel q u w i, Vvel q u w j⟫ -
       tval q (cls i j) * (‖Vvel q u w i‖ ^ 2 + ‖Vvel q u w j‖ ^ 2)))

def bL (q : ℝ) (G : Fin 5 → ℝ) : ℝ :=
  G 0 + G 1 - (1 + rr) * G 2 - (1 - rr) * G 3

def bX (q : ℝ) (G H : Fin 5 → ℝ) : ℝ :=
  -2 * G 0 + 3 * G 2 + 3 * G 3 +
    (1 - q) * (2 * H 0 + (1 - rr) * H 2 + (1 + rr) * H 3)

def bYq (q : ℝ) (G H : Fin 5 → ℝ) : ℝ :=
  -2 * q * G 0 + (3 * q + 4 * rr * q - 4 * rr) * G 2 +
    (3 * q - 4 * rr * q + 4 * rr) * G 3 +
    q * (1 - q) * (2 * H 0 + (5 + 7 * rr) * H 2 + (5 - 7 * rr) * H 3)

def bY (q : ℝ) (G H : Fin 5 → ℝ) : ℝ :=
  -2 * G 0 + (3 + 4 * rr - 4 * rr / q) * G 2 +
    (3 - 4 * rr + 4 * rr / q) * G 3 +
    (1 - q) * (2 * H 0 + (5 + 7 * rr) * H 2 + (5 - 7 * rr) * H 3)

lemma bYq_eq (q : ℝ) (hq : q ≠ 0) (G H : Fin 5 → ℝ) :
    bYq q G H = q * bY q G H := by
  unfold bYq bY
  field_simp
  try ring

def bZ (q : ℝ) (G H : Fin 5 → ℝ) : ℝ :=
  -2 * G 0 - G 2 - G 3 +
    (1 - q) * (2 * H 0 - (1 + rr) * H 2 - (1 - rr) * H 3)

def bX3 (q : ℝ) (G H : Fin 5 → ℝ) : ℝ :=
  -2 * G 0 + G 2 + G 3 +
    (1 - q) * (2 * H 0 + (1 + rr) * H 2 + (1 - rr) * H 3)

def P1 (q : ℝ) (G H : Fin 5 → ℝ) : ℝ :=
  4 * bX q G H + 8 * (1 - q) * bL q G

def Q1 (q : ℝ) (G H : Fin 5 → ℝ) : ℝ :=
  -4 * Real.sqrt q * bZ q G H

def R1 (q : ℝ) (G H : Fin 5 → ℝ) : ℝ :=
  4 * bYq q G H

def P3 (q : ℝ) (G H : Fin 5 → ℝ) : ℝ :=
  4 * bX3 q G H + 8 * (1 - q) * bL q G

def Q3 (q : ℝ) (G H : Fin 5 → ℝ) : ℝ :=
  4 * Real.sqrt q * bX3 q G H

def R3 (q : ℝ) (G H : Fin 5 → ℝ) : ℝ :=
  4 * q * bX3 q G H

theorem Qlin_blocks (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hqpos : 0 < q)
    (G H : Fin 5 → ℝ) (a1 b1 c1 d1 a3 b3 c3 d3 : ℝ) :
    Qlin q G H
      (fun j => a1 * cc j + b1 * ss j + a3 * cc3 j + b3 * ss3 j)
      (fun j => c1 * cc j + d1 * ss j + c3 * cc3 j + d3 * ss3 j) =
    P1 q G H * (a1 ^ 2 + b1 ^ 2) + R1 q G H * (c1 ^ 2 + d1 ^ 2) +
      2 * Q1 q G H * (b1 * c1 - a1 * d1) +
    P3 q G H * (a3 ^ 2 + b3 ^ 2) + R3 q G H * (c3 ^ 2 + d3 ^ 2) +
      2 * Q3 q G H * (b3 * c3 - a3 * d3) := by
  have hq0' : 0 ≤ q := hqpos.le
  have hR : Real.sqrt (1 - q) ^ 2 = 1 - q := Real.sq_sqrt (by linarith)
  have hq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0
  unfold Qlin P1 Q1 R1 P3 Q3 R3 bX bYq bZ bX3 bL
  simp only [edgeD_Vvel q hq0 hq1, inner_Vvel_Vvel q hq0 hq1, norm_Vvel_sq q hq0 hq1]
  simp only [Fin.sum_univ_eight]
  simp [cls, tval, t1, t2, t3, t4, cc, ss, cc3, ss3, eta]
  all_goals
    try ring_nf
    try rw [hR]
    try rw [hq]
    try ring_nf
    try rw [hR]
    try rw [hq]
  set s : ℝ := Real.sqrt q with hs
  have hs2 : s ^ 2 = q := by rw [hs]; exact Real.sq_sqrt hq0
  rw [← hs2]
  ring_nf
  simp only [rr_eight, rr_seven, rr_six, rr_five, rr_four, rr_cube, rr_sq]
  ring_nf

end Sphere.Proofs.M818M1

