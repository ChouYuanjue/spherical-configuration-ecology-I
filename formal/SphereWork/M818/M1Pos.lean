import SphereWork.M818.M1Series
import SphereWork.M818.M2Pos
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Sphere Sphere.Tasks
open Sphere.Proofs.M818M2

namespace Sphere.Proofs.M818M1
open Sphere.Proofs.M818M2Pos
open Sphere.Proofs.M818M2Cert

lemma md_eq_Delta (q : ℝ) : md q = Delta q := by
  unfold md Delta r rr
  ring

lemma mX_eq_1 (q : ℝ) (hD : Delta q ≠ 0) :
    mX 1 q = NX1 q / (Delta q) ^ 1 := by
  have hmd : md q = Delta q := md_eq_Delta q
  have hDmd : md q ≠ 0 := by rwa [hmd]
  simp only [mX, NX1]
  norm_num
  rw [← hmd]
  unfold msc scn
  field_simp [hDmd]
  unfold md r rr
  ring_nf
  try simp [sq2_sq]

lemma mY_eq_1 (q : ℝ) (hq : q ≠ 0) (hD : Delta q ≠ 0) :
    mY 1 q = NY1 q / (q * (Delta q) ^ 1) := by
  have hmd : md q = Delta q := md_eq_Delta q
  have hDmd : md q ≠ 0 := by rwa [hmd]
  have hqΔ : q * md q ≠ 0 := mul_ne_zero hq hDmd
  simp only [mY, NY1]
  norm_num
  rw [← hmd]
  unfold msc scn
  field_simp [hq, hqΔ]
  unfold md r rr
  ring_nf
  try simp [sq2_sq]

lemma mZ_eq_1 (q : ℝ) (hD : Delta q ≠ 0) :
    mZ 1 q = NZ1 q / (Delta q) ^ 1 := by
  have hmd : md q = Delta q := md_eq_Delta q
  have hDmd : md q ≠ 0 := by rwa [hmd]
  simp only [mZ, NZ1]
  norm_num
  rw [← hmd]
  unfold msb sbn msc scn
  field_simp [hDmd]
  unfold md r rr
  ring_nf
  try simp [sq2_sq]

lemma det_eq_1 (q : ℝ) (hq : q ≠ 0) (hD : Delta q ≠ 0) :
    mX 1 q * mY 1 q - (mZ 1 q) ^ 2 =
      (NX1 q * NY1 q - q * (NZ1 q) ^ 2) / (q * (Delta q) ^ (2 * 1)) := by
  rw [mX_eq_1 q hD, mY_eq_1 q hq hD, mZ_eq_1 q hD]
  have hDpow : (Delta q) ^ 1 ≠ 0 := pow_ne_zero _ hD
  have hqpow : q * (Delta q) ^ (2 * 1) ≠ 0 := by
    apply mul_ne_zero hq
    exact pow_ne_zero _ hD
  field_simp [hq, hD, hDpow, hqpow]
  ring

lemma mX_eq_2 (q : ℝ) (hD : Delta q ≠ 0) :
    mX 2 q = NX2 q / (Delta q) ^ 2 := by
  have hmd : md q = Delta q := md_eq_Delta q
  have hDmd : md q ≠ 0 := by rwa [hmd]
  simp only [mX, NX2]
  norm_num
  rw [← hmd]
  unfold msc scn
  field_simp [hDmd]
  unfold md r rr
  ring_nf
  try simp [sq2_sq]

lemma mY_eq_2 (q : ℝ) (hq : q ≠ 0) (hD : Delta q ≠ 0) :
    mY 2 q = NY2 q / (q * (Delta q) ^ 2) := by
  have hmd : md q = Delta q := md_eq_Delta q
  have hDmd : md q ≠ 0 := by rwa [hmd]
  have hqΔ : q * md q ≠ 0 := mul_ne_zero hq hDmd
  simp only [mY, NY2]
  norm_num
  rw [← hmd]
  unfold msc scn
  field_simp [hq, hqΔ]
  unfold md r rr
  ring_nf
  try simp [sq2_sq]

lemma mZ_eq_2 (q : ℝ) (hD : Delta q ≠ 0) :
    mZ 2 q = NZ2 q / (Delta q) ^ 2 := by
  have hmd : md q = Delta q := md_eq_Delta q
  have hDmd : md q ≠ 0 := by rwa [hmd]
  simp only [mZ, NZ2]
  norm_num
  rw [← hmd]
  unfold msb sbn msc scn
  field_simp [hDmd]
  unfold md r rr
  ring_nf
  try simp [sq2_sq]

lemma det_eq_2 (q : ℝ) (hq : q ≠ 0) (hD : Delta q ≠ 0) :
    mX 2 q * mY 2 q - (mZ 2 q) ^ 2 =
      (NX2 q * NY2 q - q * (NZ2 q) ^ 2) / (q * (Delta q) ^ (2 * 2)) := by
  rw [mX_eq_2 q hD, mY_eq_2 q hq hD, mZ_eq_2 q hD]
  have hDpow : (Delta q) ^ 2 ≠ 0 := pow_ne_zero _ hD
  have hqpow : q * (Delta q) ^ (2 * 2) ≠ 0 := by
    apply mul_ne_zero hq
    exact pow_ne_zero _ hD
  field_simp [hq, hD, hDpow, hqpow]
  ring

lemma mX_eq_3 (q : ℝ) (hD : Delta q ≠ 0) :
    mX 3 q = NX3 q / (Delta q) ^ 3 := by
  have hmd : md q = Delta q := md_eq_Delta q
  have hDmd : md q ≠ 0 := by rwa [hmd]
  simp only [mX, NX3]
  norm_num
  rw [← hmd]
  unfold msc scn
  field_simp [hDmd]
  unfold md r rr
  ring_nf
  try simp [sq2_sq]

lemma mY_eq_3 (q : ℝ) (hq : q ≠ 0) (hD : Delta q ≠ 0) :
    mY 3 q = NY3 q / (q * (Delta q) ^ 3) := by
  have hmd : md q = Delta q := md_eq_Delta q
  have hDmd : md q ≠ 0 := by rwa [hmd]
  have hqΔ : q * md q ≠ 0 := mul_ne_zero hq hDmd
  simp only [mY, NY3]
  norm_num
  rw [← hmd]
  unfold msc scn
  field_simp [hq, hqΔ]
  unfold md r rr
  ring_nf
  try simp [sq2_sq]

lemma mZ_eq_3 (q : ℝ) (hD : Delta q ≠ 0) :
    mZ 3 q = NZ3 q / (Delta q) ^ 3 := by
  have hmd : md q = Delta q := md_eq_Delta q
  have hDmd : md q ≠ 0 := by rwa [hmd]
  simp only [mZ, NZ3]
  norm_num
  rw [← hmd]
  unfold msb sbn msc scn
  field_simp [hDmd]
  unfold md r rr
  ring_nf
  try simp [sq2_sq]

lemma det_eq_3 (q : ℝ) (hq : q ≠ 0) (hD : Delta q ≠ 0) :
    mX 3 q * mY 3 q - (mZ 3 q) ^ 2 =
      (NX3 q * NY3 q - q * (NZ3 q) ^ 2) / (q * (Delta q) ^ (2 * 3)) := by
  rw [mX_eq_3 q hD, mY_eq_3 q hq hD, mZ_eq_3 q hD]
  have hDpow : (Delta q) ^ 3 ≠ 0 := pow_ne_zero _ hD
  have hqpow : q * (Delta q) ^ (2 * 3) ≠ 0 := by
    apply mul_ne_zero hq
    exact pow_ne_zero _ hD
  field_simp [hq, hD, hDpow, hqpow]
  ring

lemma mX_eq_4 (q : ℝ) (hD : Delta q ≠ 0) :
    mX 4 q = NX4 q / (Delta q) ^ 4 := by
  have hmd : md q = Delta q := md_eq_Delta q
  have hDmd : md q ≠ 0 := by rwa [hmd]
  simp only [mX, NX4]
  norm_num
  rw [← hmd]
  unfold msc scn
  field_simp [hDmd]
  unfold md r rr
  ring_nf
  try simp [sq2_sq]

lemma mY_eq_4 (q : ℝ) (hq : q ≠ 0) (hD : Delta q ≠ 0) :
    mY 4 q = NY4 q / (q * (Delta q) ^ 4) := by
  have hmd : md q = Delta q := md_eq_Delta q
  have hDmd : md q ≠ 0 := by rwa [hmd]
  have hqΔ : q * md q ≠ 0 := mul_ne_zero hq hDmd
  simp only [mY, NY4]
  norm_num
  rw [← hmd]
  unfold msc scn
  field_simp [hq, hqΔ]
  unfold md r rr
  ring_nf
  try simp [sq2_sq]

lemma mZ_eq_4 (q : ℝ) (hD : Delta q ≠ 0) :
    mZ 4 q = NZ4 q / (Delta q) ^ 4 := by
  have hmd : md q = Delta q := md_eq_Delta q
  have hDmd : md q ≠ 0 := by rwa [hmd]
  simp only [mZ, NZ4]
  norm_num
  rw [← hmd]
  unfold msb sbn msc scn
  field_simp [hDmd]
  unfold md r rr
  ring_nf
  try simp [sq2_sq]

lemma det_eq_4 (q : ℝ) (hq : q ≠ 0) (hD : Delta q ≠ 0) :
    mX 4 q * mY 4 q - (mZ 4 q) ^ 2 =
      (NX4 q * NY4 q - q * (NZ4 q) ^ 2) / (q * (Delta q) ^ (2 * 4)) := by
  rw [mX_eq_4 q hD, mY_eq_4 q hq hD, mZ_eq_4 q hD]
  have hDpow : (Delta q) ^ 4 ≠ 0 := pow_ne_zero _ hD
  have hqpow : q * (Delta q) ^ (2 * 4) ≠ 0 := by
    apply mul_ne_zero hq
    exact pow_ne_zero _ hD
  field_simp [hq, hD, hDpow, hqpow]
  ring

lemma mX_eq_5 (q : ℝ) (hD : Delta q ≠ 0) :
    mX 5 q = NX5 q / (Delta q) ^ 5 := by
  have hmd : md q = Delta q := md_eq_Delta q
  have hDmd : md q ≠ 0 := by rwa [hmd]
  simp only [mX, NX5]
  norm_num
  rw [← hmd]
  unfold msc scn
  field_simp [hDmd]
  unfold md r rr
  ring_nf
  try simp [sq2_sq]

lemma mY_eq_5 (q : ℝ) (hq : q ≠ 0) (hD : Delta q ≠ 0) :
    mY 5 q = NY5 q / (q * (Delta q) ^ 5) := by
  have hmd : md q = Delta q := md_eq_Delta q
  have hDmd : md q ≠ 0 := by rwa [hmd]
  have hqΔ : q * md q ≠ 0 := mul_ne_zero hq hDmd
  simp only [mY, NY5]
  norm_num
  rw [← hmd]
  unfold msc scn
  field_simp [hq, hqΔ]
  unfold md r rr
  ring_nf
  try simp [sq2_sq]

lemma mZ_eq_5 (q : ℝ) (hD : Delta q ≠ 0) :
    mZ 5 q = NZ5 q / (Delta q) ^ 5 := by
  have hmd : md q = Delta q := md_eq_Delta q
  have hDmd : md q ≠ 0 := by rwa [hmd]
  simp only [mZ, NZ5]
  norm_num
  rw [← hmd]
  unfold msb sbn msc scn
  field_simp [hDmd]
  unfold md r rr
  ring_nf
  try simp [sq2_sq]

lemma det_eq_5 (q : ℝ) (hq : q ≠ 0) (hD : Delta q ≠ 0) :
    mX 5 q * mY 5 q - (mZ 5 q) ^ 2 =
      (NX5 q * NY5 q - q * (NZ5 q) ^ 2) / (q * (Delta q) ^ (2 * 5)) := by
  rw [mX_eq_5 q hD, mY_eq_5 q hq hD, mZ_eq_5 q hD]
  have hDpow : (Delta q) ^ 5 ≠ 0 := pow_ne_zero _ hD
  have hqpow : q * (Delta q) ^ (2 * 5) ≠ 0 := by
    apply mul_ne_zero hq
    exact pow_ne_zero _ hD
  field_simp [hq, hD, hDpow, hqpow]
  ring

lemma mX_eq_6 (q : ℝ) (hD : Delta q ≠ 0) :
    mX 6 q = NX6 q / (Delta q) ^ 6 := by
  have hmd : md q = Delta q := md_eq_Delta q
  have hDmd : md q ≠ 0 := by rwa [hmd]
  simp only [mX, NX6]
  norm_num
  rw [← hmd]
  unfold msc scn
  field_simp [hDmd]
  unfold md r rr
  ring_nf
  try simp [sq2_sq]

lemma mY_eq_6 (q : ℝ) (hq : q ≠ 0) (hD : Delta q ≠ 0) :
    mY 6 q = NY6 q / (q * (Delta q) ^ 6) := by
  have hmd : md q = Delta q := md_eq_Delta q
  have hDmd : md q ≠ 0 := by rwa [hmd]
  have hqΔ : q * md q ≠ 0 := mul_ne_zero hq hDmd
  simp only [mY, NY6]
  norm_num
  rw [← hmd]
  unfold msc scn
  field_simp [hq, hqΔ]
  unfold md r rr
  ring_nf
  try simp [sq2_sq]

lemma mZ_eq_6 (q : ℝ) (hD : Delta q ≠ 0) :
    mZ 6 q = NZ6 q / (Delta q) ^ 6 := by
  have hmd : md q = Delta q := md_eq_Delta q
  have hDmd : md q ≠ 0 := by rwa [hmd]
  simp only [mZ, NZ6]
  norm_num
  rw [← hmd]
  unfold msb sbn msc scn
  field_simp [hDmd]
  unfold md r rr
  ring_nf
  try simp [sq2_sq]

lemma det_eq_6 (q : ℝ) (hq : q ≠ 0) (hD : Delta q ≠ 0) :
    mX 6 q * mY 6 q - (mZ 6 q) ^ 2 =
      (NX6 q * NY6 q - q * (NZ6 q) ^ 2) / (q * (Delta q) ^ (2 * 6)) := by
  rw [mX_eq_6 q hD, mY_eq_6 q hq hD, mZ_eq_6 q hD]
  have hDpow : (Delta q) ^ 6 ≠ 0 := pow_ne_zero _ hD
  have hqpow : q * (Delta q) ^ (2 * 6) ≠ 0 := by
    apply mul_ne_zero hq
    exact pow_ne_zero _ hD
  field_simp [hq, hD, hDpow, hqpow]
  ring

lemma mX_eq_7 (q : ℝ) (hD : Delta q ≠ 0) :
    mX 7 q = NX7 q / (Delta q) ^ 7 := by
  have hmd : md q = Delta q := md_eq_Delta q
  have hDmd : md q ≠ 0 := by rwa [hmd]
  simp only [mX, NX7]
  norm_num
  rw [← hmd]
  unfold msc scn
  field_simp [hDmd]
  unfold md r rr
  ring_nf
  try simp [sq2_sq]

lemma mY_eq_7 (q : ℝ) (hq : q ≠ 0) (hD : Delta q ≠ 0) :
    mY 7 q = NY7 q / (q * (Delta q) ^ 7) := by
  have hmd : md q = Delta q := md_eq_Delta q
  have hDmd : md q ≠ 0 := by rwa [hmd]
  have hqΔ : q * md q ≠ 0 := mul_ne_zero hq hDmd
  simp only [mY, NY7]
  norm_num
  rw [← hmd]
  unfold msc scn
  field_simp [hq, hqΔ]
  unfold md r rr
  ring_nf
  try simp [sq2_sq]

lemma mZ_eq_7 (q : ℝ) (hD : Delta q ≠ 0) :
    mZ 7 q = NZ7 q / (Delta q) ^ 7 := by
  have hmd : md q = Delta q := md_eq_Delta q
  have hDmd : md q ≠ 0 := by rwa [hmd]
  simp only [mZ, NZ7]
  norm_num
  rw [← hmd]
  unfold msb sbn msc scn
  field_simp [hDmd]
  unfold md r rr
  ring_nf
  try simp [sq2_sq]

lemma det_eq_7 (q : ℝ) (hq : q ≠ 0) (hD : Delta q ≠ 0) :
    mX 7 q * mY 7 q - (mZ 7 q) ^ 2 =
      (NX7 q * NY7 q - q * (NZ7 q) ^ 2) / (q * (Delta q) ^ (2 * 7)) := by
  rw [mX_eq_7 q hD, mY_eq_7 q hq hD, mZ_eq_7 q hD]
  have hDpow : (Delta q) ^ 7 ≠ 0 := pow_ne_zero _ hD
  have hqpow : q * (Delta q) ^ (2 * 7) ≠ 0 := by
    apply mul_ne_zero hq
    exact pow_ne_zero _ hD
  field_simp [hq, hD, hDpow, hqpow]
  ring

lemma mX_eq_8 (q : ℝ) (hD : Delta q ≠ 0) :
    mX 8 q = NX8 q / (Delta q) ^ 8 := by
  have hmd : md q = Delta q := md_eq_Delta q
  have hDmd : md q ≠ 0 := by rwa [hmd]
  simp only [mX, NX8]
  norm_num
  rw [← hmd]
  unfold msc scn
  field_simp [hDmd]
  unfold md r rr
  ring_nf
  try simp [sq2_sq]

lemma mY_eq_8 (q : ℝ) (hq : q ≠ 0) (hD : Delta q ≠ 0) :
    mY 8 q = NY8 q / (q * (Delta q) ^ 8) := by
  have hmd : md q = Delta q := md_eq_Delta q
  have hDmd : md q ≠ 0 := by rwa [hmd]
  have hqΔ : q * md q ≠ 0 := mul_ne_zero hq hDmd
  simp only [mY, NY8]
  norm_num
  rw [← hmd]
  unfold msc scn
  field_simp [hq, hqΔ]
  unfold md r rr
  ring_nf
  try simp [sq2_sq]

lemma mZ_eq_8 (q : ℝ) (hD : Delta q ≠ 0) :
    mZ 8 q = NZ8 q / (Delta q) ^ 8 := by
  have hmd : md q = Delta q := md_eq_Delta q
  have hDmd : md q ≠ 0 := by rwa [hmd]
  simp only [mZ, NZ8]
  norm_num
  rw [← hmd]
  unfold msb sbn msc scn
  field_simp [hDmd]
  unfold md r rr
  ring_nf
  try simp [sq2_sq]

lemma det_eq_8 (q : ℝ) (hq : q ≠ 0) (hD : Delta q ≠ 0) :
    mX 8 q * mY 8 q - (mZ 8 q) ^ 2 =
      (NX8 q * NY8 q - q * (NZ8 q) ^ 2) / (q * (Delta q) ^ (2 * 8)) := by
  rw [mX_eq_8 q hD, mY_eq_8 q hq hD, mZ_eq_8 q hD]
  have hDpow : (Delta q) ^ 8 ≠ 0 := pow_ne_zero _ hD
  have hqpow : q * (Delta q) ^ (2 * 8) ≠ 0 := by
    apply mul_ne_zero hq
    exact pow_ne_zero _ hD
  field_simp [hq, hD, hDpow, hqpow]
  ring

lemma mX_eq_9 (q : ℝ) (hD : Delta q ≠ 0) :
    mX 9 q = NX9 q / (Delta q) ^ 9 := by
  have hmd : md q = Delta q := md_eq_Delta q
  have hDmd : md q ≠ 0 := by rwa [hmd]
  simp only [mX, NX9]
  norm_num
  rw [← hmd]
  unfold msc scn
  field_simp [hDmd]
  unfold md r rr
  ring_nf
  try simp [sq2_sq]

lemma mY_eq_9 (q : ℝ) (hq : q ≠ 0) (hD : Delta q ≠ 0) :
    mY 9 q = NY9 q / (q * (Delta q) ^ 9) := by
  have hmd : md q = Delta q := md_eq_Delta q
  have hDmd : md q ≠ 0 := by rwa [hmd]
  have hqΔ : q * md q ≠ 0 := mul_ne_zero hq hDmd
  simp only [mY, NY9]
  norm_num
  rw [← hmd]
  unfold msc scn
  field_simp [hq, hqΔ]
  unfold md r rr
  ring_nf
  try simp [sq2_sq]

lemma mZ_eq_9 (q : ℝ) (hD : Delta q ≠ 0) :
    mZ 9 q = NZ9 q / (Delta q) ^ 9 := by
  have hmd : md q = Delta q := md_eq_Delta q
  have hDmd : md q ≠ 0 := by rwa [hmd]
  simp only [mZ, NZ9]
  norm_num
  rw [← hmd]
  unfold msb sbn msc scn
  field_simp [hDmd]
  unfold md r rr
  ring_nf
  try simp [sq2_sq]

lemma det_eq_9 (q : ℝ) (hq : q ≠ 0) (hD : Delta q ≠ 0) :
    mX 9 q * mY 9 q - (mZ 9 q) ^ 2 =
      (NX9 q * NY9 q - q * (NZ9 q) ^ 2) / (q * (Delta q) ^ (2 * 9)) := by
  rw [mX_eq_9 q hD, mY_eq_9 q hq hD, mZ_eq_9 q hD]
  have hDpow : (Delta q) ^ 9 ≠ 0 := pow_ne_zero _ hD
  have hqpow : q * (Delta q) ^ (2 * 9) ≠ 0 := by
    apply mul_ne_zero hq
    exact pow_ne_zero _ hD
  field_simp [hq, hD, hDpow, hqpow]
  ring

lemma mX_pos_small (q : ℝ) (hq : q ∈ Set.Ioo ((13 : ℝ) / 50) (1 / 3))
    (n : ℕ) (hn1 : 1 ≤ n) (hn9 : n ≤ 9) : 0 < mX n q := by
  have hqIcc : q ∈ Set.Icc ((13 : ℝ) / 50) (1 / 3) :=
    ⟨le_of_lt hq.1, le_of_lt hq.2⟩
  have hqpos : 0 < q := by linarith [hq.1]
  have hDpos : 0 < Delta q := Delta_pos hqpos (by linarith [hq.2])
  have hD : Delta q ≠ 0 := hDpos.ne'
  interval_cases n
  · rw [mX_eq_1 q hD]; exact div_pos (NX1_pos q hqIcc) (by positivity)
  · rw [mX_eq_2 q hD]; exact div_pos (NX2_pos q hqIcc) (by positivity)
  · rw [mX_eq_3 q hD]; exact div_pos (NX3_pos q hqIcc) (by positivity)
  · rw [mX_eq_4 q hD]; exact div_pos (NX4_pos q hqIcc) (by positivity)
  · rw [mX_eq_5 q hD]; exact div_pos (NX5_pos q hqIcc) (by positivity)
  · rw [mX_eq_6 q hD]; exact div_pos (NX6_pos q hqIcc) (by positivity)
  · rw [mX_eq_7 q hD]; exact div_pos (NX7_pos q hqIcc) (by positivity)
  · rw [mX_eq_8 q hD]; exact div_pos (NX8_pos q hqIcc) (by positivity)
  · rw [mX_eq_9 q hD]; exact div_pos (NX9_pos q hqIcc) (by positivity)

lemma det_pos_small (q : ℝ) (hq : q ∈ Set.Ioo ((13 : ℝ) / 50) (1 / 3))
    (n : ℕ) (hn1 : 1 ≤ n) (hn9 : n ≤ 9) :
    0 < mX n q * mY n q - (mZ n q) ^ 2 := by
  have hqpos : 0 < q := by linarith [hq.1]
  have hDpos : 0 < Delta q := Delta_pos hqpos (by linarith [hq.2])
  have hD : Delta q ≠ 0 := hDpos.ne'
  have hqne : q ≠ 0 := hqpos.ne'
  interval_cases n
  · rw [det_eq_1 q hqne hD]
    exact div_pos (ND1_pos q hq) (by positivity)
  · rw [det_eq_2 q hqne hD]
    exact div_pos (ND2_pos q hq) (by positivity)
  · rw [det_eq_3 q hqne hD]
    exact div_pos (ND3_pos q hq) (by positivity)
  · rw [det_eq_4 q hqne hD]
    exact div_pos (ND4_pos q hq) (by positivity)
  · rw [det_eq_5 q hqne hD]
    exact div_pos (ND5_pos q hq) (by positivity)
  · rw [det_eq_6 q hqne hD]
    exact div_pos (ND6_pos q hq) (by positivity)
  · rw [det_eq_7 q hqne hD]
    exact div_pos (ND7_pos q hq) (by positivity)
  · rw [det_eq_8 q hqne hD]
    exact div_pos (ND8_pos q hq) (by positivity)
  · rw [det_eq_9 q hqne hD]
    exact div_pos (ND9_pos q hq) (by positivity)

lemma mX_det_large (q : ℝ) (hq13 : (13 : ℝ) / 50 ≤ q) (hsq : sqMin < q)
    (hqle : q ≤ 1 / 3) (n : ℕ) (hn : 10 ≤ n) :
    0 < mX n q ∧ 0 < mX n q * mY n q - (mZ n q) ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h := tail_block_pos q (m + 2) hq13 hsq hqle (by omega)
  simpa [mX, mY, mZ, md, msb, msc] using h

lemma md_le_six_fifths (q : ℝ) (hq13 : (13 : ℝ) / 50 ≤ q) (hqle : q ≤ 1 / 3) :
    md q ≤ 6 / 5 := by
  unfold md
  have hrr := rr_le_71_100
  have hcoef : 0 ≤ 2 - rr := by linarith
  have hmul : q * (2 - rr) ≤ (1 / 3) * (2 - rr) :=
    mul_le_mul_of_nonneg_right hqle hcoef
  nlinarith [hmul, hrr]

lemma mX3_pos (q : ℝ) (hq13 : (13 : ℝ) / 50 ≤ q) (hsq : sqMin < q)
    (hqle : q ≤ 1 / 3) (n : ℕ) (hn : 1 ≤ n) : 0 < mX3 n q := by
  have hqpos : 0 < q := by linarith [sqMin_gt_13_50, hsq]
  have hmdpos : 0 < md q := md_pos hqpos (by linarith)
  have hR : (2 : ℝ) / 3 ≤ 1 - q := by linarith
  rw [show n = (n - 1) + 1 by omega]
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
        simp only [mX3]
        apply div_pos
        · nlinarith
        · exact hmdpos
    | succ m =>
        -- n = m + 2
        simp only [mX3]
        norm_num
        have hΔle := md_le_six_fifths q hq13 hqle
        have hnR : (2 : ℝ) ≤ (m : ℝ) + 2 := by
          have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          linarith
        have ha_ge : (5 : ℝ) / 3 ≤ ((m : ℝ) + 2) / md q := by
          rw [le_div_iff₀ hmdpos]
          nlinarith
        have hRa : (10 : ℝ) / 9 ≤ (1 - q) * (((m : ℝ) + 2) / md q) := by
          have := mul_le_mul hR ha_ge (by norm_num) (by linarith)
          nlinarith [this]
        have hmsc_nn : 0 ≤ msc q := by
          unfold msc
          apply div_nonneg
          · nlinarith [rr_pos, hR]
          · exact hmdpos.le
        have hpow_nn : 0 ≤ (msc q) ^ (m + 2) := pow_nonneg hmsc_nn _
        have hpow2_nn : 0 ≤ (msc q) ^ (m + 1) := pow_nonneg hmsc_nn _
        have hRnn : 0 ≤ 1 - q := by linarith
        have hrr_nn : 0 ≤ rr := le_of_lt rr_pos
        have hprod_nn : 0 ≤ (1 - q) * (1 + rr) *
            (((m : ℝ) + 2) / md q * (msc q) ^ (m + 1)) := by
          have ha_nn : 0 ≤ ((m : ℝ) + 2) / md q := by
            exact div_nonneg (by positivity) hmdpos.le
          exact mul_nonneg (mul_nonneg (by linarith) (by linarith [rr_pos]))
            (mul_nonneg ha_nn (pow_nonneg hmsc_nn _))
        nlinarith [hpow_nn, hprod_nn, hRa]

end Sphere.Proofs.M818M1
