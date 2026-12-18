-- Adapted from formal/SphereWork/M547/EvalRawC.lean at 51f875e1d5f9121d7e5706634e5beea0a985829f.
-- ChouYuanjue, repository CC BY-NC 4.0. Moved to the independent M546 namespace.
import SphereWork.M546.RawFormulasC

namespace Sphere.Work.M546.Reused
noncomputable section
open Sphere Sphere.Tasks

set_option maxHeartbeats 50000000
lemma eval_height_c4 (s : ℝ) (hs : s ≠ 0) : (curveEnergyJet s 1 0 0 0).c4 = 24 * rawU s := by
  simp only [rawU, rawU_0, rawU_1, rawU_2, exp1, exp2, r2]
  simp only [curveEnergyJet, curveFun, Jet4.smul, Jet4.add, Jet4.sub, Jet4.neg, Jet4.mul,
    Jet4.const, Jet4.expJet, Jet4.sqrtJet, Jet4.cosQuadJet, Jet4.sinQuadJet,
    scaledAtomJet, jetLin, Jet4.congr, Jet4.idJet]
  set sq : ℝ := Real.sqrt codeQ
  set sr : ℝ := Real.sqrt (1 - codeQ)
  have hsq : sq * sq = codeQ := by dsimp only [sq]; exact Real.mul_self_sqrt codeQ_pos_C.le
  have h1q : sr * sr = 1 - codeQ := by dsimp only [sr]; exact Real.mul_self_sqrt one_sub_codeQ_pos_C.le
  simp only [Real.exp_zero, mul_zero, mul_one, one_mul, zero_mul, zero_add, add_zero,
    sub_zero, zero_sub, sub_self, neg_zero, neg_mul, mul_neg, neg_neg, Real.cos_zero, Real.sin_zero,
    Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Real.sqrt_one, pow_two, one_pow, (show (0:ℝ)^2 = 0 by norm_num), (show (0:ℝ)^3 = 0 by norm_num),
    (show (0:ℝ)^4 = 0 by norm_num), zero_div, div_zero, (show (-1 : ℝ) ^ 3 = -1 by norm_num),
    (show (-1 : ℝ) ^ 4 = 1 by norm_num), hsq, h1q,
    Real.sq_sqrt codeQ_pos_C.le, Real.sq_sqrt one_sub_codeQ_pos_C.le,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring_nf
  simp only [pow_two, hsq, h1q, Real.sq_sqrt codeQ_pos_C.le, Real.sq_sqrt one_sub_codeQ_pos_C.le,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring_nf
  simp only [pow_two, hsq, h1q]
  have h1qne : (1 - codeQ) ≠ 0 := one_sub_codeQ_pos_C.ne'
  have hpoly2 : (8 - 16 * codeQ + 8 * codeQ ^ 2 : ℝ) ≠ 0 := by
    have h : 8 - 16 * codeQ + 8 * codeQ ^ 2 = 8 * (1 - codeQ) ^ 2 := by ring
    rw [h]; positivity
  have hpoly3 : (1 - 2 * codeQ + codeQ ^ 2 : ℝ) ≠ 0 := by
    have h : 1 - 2 * codeQ + codeQ ^ 2 = (1 - codeQ) ^ 2 := by ring
    rw [h]; positivity
  field_simp [hs, h1qne, hpoly2, hpoly3]
  ring_nf
  have sr2 : sr ^ 2 = 1 - codeQ := by rw [pow_two, h1q]
  have sr4 : sr ^ 4 = (1 - codeQ) ^ 2 := by
    calc sr ^ 4 = (sr ^ 2) ^ 2 := by ring
      _ = (1 - codeQ) ^ 2 := by rw [sr2]
  have sr6 : sr ^ 6 = (1 - codeQ) ^ 3 := by
    calc sr ^ 6 = (sr ^ 2) ^ 3 := by ring
      _ = (1 - codeQ) ^ 3 := by rw [sr2]
  have sr8 : sr ^ 8 = (1 - codeQ) ^ 4 := by
    calc sr ^ 8 = (sr ^ 2) ^ 4 := by ring
      _ = (1 - codeQ) ^ 4 := by rw [sr2]
  try simp only [sr2, sr4, sr6, sr8]
  have hqeq : codeQ = (2 * Real.sqrt 2 - 1) / 7 := by simpa [r2] using codeQ_eq_r2
  rw [hqeq]
  ring_nf
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hr3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 3 = (Real.sqrt 2) ^ 2 * Real.sqrt 2 := by ring
      _ = 2 * Real.sqrt 2 := by rw [hr2]
  have hr4 : Real.sqrt 2 ^ 4 = 4 := by
    calc Real.sqrt 2 ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 := by ring
      _ = 4 := by rw [hr2]; norm_num
  have hr5 : Real.sqrt 2 ^ 5 = 4 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 5 = Real.sqrt 2 ^ 4 * Real.sqrt 2 := by ring
      _ = 4 * Real.sqrt 2 := by rw [hr4]
  have hr6 : Real.sqrt 2 ^ 6 = 8 := by
    calc Real.sqrt 2 ^ 6 = ((Real.sqrt 2) ^ 2) ^ 3 := by ring
      _ = 8 := by rw [hr2]; norm_num
  have hr7 : Real.sqrt 2 ^ 7 = 8 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 7 = Real.sqrt 2 ^ 6 * Real.sqrt 2 := by ring
      _ = 8 * Real.sqrt 2 := by rw [hr6]
  have hr8 : Real.sqrt 2 ^ 8 = 16 := by
    calc Real.sqrt 2 ^ 8 = ((Real.sqrt 2) ^ 2) ^ 4 := by ring
      _ = 16 := by rw [hr2]; norm_num
  have hr9 : Real.sqrt 2 ^ 9 = 16 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 9 = Real.sqrt 2 ^ 8 * Real.sqrt 2 := by ring
      _ = 16 * Real.sqrt 2 := by rw [hr8]
  have hr10 : Real.sqrt 2 ^ 10 = 32 := by
    calc Real.sqrt 2 ^ 10 = ((Real.sqrt 2) ^ 2) ^ 5 := by ring
      _ = 32 := by rw [hr2]; norm_num
  have hr11 : Real.sqrt 2 ^ 11 = 32 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 11 = Real.sqrt 2 ^ 10 * Real.sqrt 2 := by ring
      _ = 32 * Real.sqrt 2 := by rw [hr10]
  have hr12 : Real.sqrt 2 ^ 12 = 64 := by
    calc Real.sqrt 2 ^ 12 = ((Real.sqrt 2) ^ 2) ^ 6 := by ring
      _ = 64 := by rw [hr2]; norm_num
  have hr13 : Real.sqrt 2 ^ 13 = 64 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 13 = Real.sqrt 2 ^ 12 * Real.sqrt 2 := by ring
      _ = 64 * Real.sqrt 2 := by rw [hr12]
  simp only [pow_two, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11, hr12, hr13, Real.exp_zero, mul_one]
  ring_nf
  try simp only [Real.exp_zero, mul_one]
  ring_nf
lemma eval_height_c2 (s : ℝ) (hs : s ≠ 0) : (curveEnergyJet s 1 0 0 0).c2 = 2 * rawH2 s := by
  simp only [rawH2, rawH2_0, rawH2_1, rawH2_2, exp1, exp2, r2]
  simp only [curveEnergyJet, curveFun, Jet4.smul, Jet4.add, Jet4.sub, Jet4.neg, Jet4.mul,
    Jet4.const, Jet4.expJet, Jet4.sqrtJet, Jet4.cosQuadJet, Jet4.sinQuadJet,
    scaledAtomJet, jetLin, Jet4.congr, Jet4.idJet]
  set sq : ℝ := Real.sqrt codeQ
  set sr : ℝ := Real.sqrt (1 - codeQ)
  have hsq : sq * sq = codeQ := by dsimp only [sq]; exact Real.mul_self_sqrt codeQ_pos_C.le
  have h1q : sr * sr = 1 - codeQ := by dsimp only [sr]; exact Real.mul_self_sqrt one_sub_codeQ_pos_C.le
  simp only [Real.exp_zero, mul_zero, mul_one, one_mul, zero_mul, zero_add, add_zero,
    sub_zero, zero_sub, sub_self, neg_zero, neg_mul, mul_neg, neg_neg, Real.cos_zero, Real.sin_zero,
    Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Real.sqrt_one, pow_two, one_pow, (show (0:ℝ)^2 = 0 by norm_num), (show (0:ℝ)^3 = 0 by norm_num),
    (show (0:ℝ)^4 = 0 by norm_num), zero_div, div_zero, (show (-1 : ℝ) ^ 3 = -1 by norm_num),
    (show (-1 : ℝ) ^ 4 = 1 by norm_num), hsq, h1q,
    Real.sq_sqrt codeQ_pos_C.le, Real.sq_sqrt one_sub_codeQ_pos_C.le,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring_nf
  simp only [pow_two, hsq, h1q, Real.sq_sqrt codeQ_pos_C.le, Real.sq_sqrt one_sub_codeQ_pos_C.le,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring_nf
  simp only [pow_two, hsq, h1q]
  have h1qne : (1 - codeQ) ≠ 0 := one_sub_codeQ_pos_C.ne'
  have hpoly2 : (8 - 16 * codeQ + 8 * codeQ ^ 2 : ℝ) ≠ 0 := by
    have h : 8 - 16 * codeQ + 8 * codeQ ^ 2 = 8 * (1 - codeQ) ^ 2 := by ring
    rw [h]; positivity
  have hpoly3 : (1 - 2 * codeQ + codeQ ^ 2 : ℝ) ≠ 0 := by
    have h : 1 - 2 * codeQ + codeQ ^ 2 = (1 - codeQ) ^ 2 := by ring
    rw [h]; positivity
  field_simp [hs, h1qne, hpoly2, hpoly3]
  ring_nf
  have sr2 : sr ^ 2 = 1 - codeQ := by rw [pow_two, h1q]
  have sr4 : sr ^ 4 = (1 - codeQ) ^ 2 := by
    calc sr ^ 4 = (sr ^ 2) ^ 2 := by ring
      _ = (1 - codeQ) ^ 2 := by rw [sr2]
  have sr6 : sr ^ 6 = (1 - codeQ) ^ 3 := by
    calc sr ^ 6 = (sr ^ 2) ^ 3 := by ring
      _ = (1 - codeQ) ^ 3 := by rw [sr2]
  have sr8 : sr ^ 8 = (1 - codeQ) ^ 4 := by
    calc sr ^ 8 = (sr ^ 2) ^ 4 := by ring
      _ = (1 - codeQ) ^ 4 := by rw [sr2]
  try simp only [sr2, sr4, sr6, sr8]
  have hqeq : codeQ = (2 * Real.sqrt 2 - 1) / 7 := by simpa [r2] using codeQ_eq_r2
  rw [hqeq]
  ring_nf
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hr3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 3 = (Real.sqrt 2) ^ 2 * Real.sqrt 2 := by ring
      _ = 2 * Real.sqrt 2 := by rw [hr2]
  have hr4 : Real.sqrt 2 ^ 4 = 4 := by
    calc Real.sqrt 2 ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 := by ring
      _ = 4 := by rw [hr2]; norm_num
  have hr5 : Real.sqrt 2 ^ 5 = 4 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 5 = Real.sqrt 2 ^ 4 * Real.sqrt 2 := by ring
      _ = 4 * Real.sqrt 2 := by rw [hr4]
  have hr6 : Real.sqrt 2 ^ 6 = 8 := by
    calc Real.sqrt 2 ^ 6 = ((Real.sqrt 2) ^ 2) ^ 3 := by ring
      _ = 8 := by rw [hr2]; norm_num
  have hr7 : Real.sqrt 2 ^ 7 = 8 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 7 = Real.sqrt 2 ^ 6 * Real.sqrt 2 := by ring
      _ = 8 * Real.sqrt 2 := by rw [hr6]
  have hr8 : Real.sqrt 2 ^ 8 = 16 := by
    calc Real.sqrt 2 ^ 8 = ((Real.sqrt 2) ^ 2) ^ 4 := by ring
      _ = 16 := by rw [hr2]; norm_num
  have hr9 : Real.sqrt 2 ^ 9 = 16 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 9 = Real.sqrt 2 ^ 8 * Real.sqrt 2 := by ring
      _ = 16 * Real.sqrt 2 := by rw [hr8]
  have hr10 : Real.sqrt 2 ^ 10 = 32 := by
    calc Real.sqrt 2 ^ 10 = ((Real.sqrt 2) ^ 2) ^ 5 := by ring
      _ = 32 := by rw [hr2]; norm_num
  have hr11 : Real.sqrt 2 ^ 11 = 32 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 11 = Real.sqrt 2 ^ 10 * Real.sqrt 2 := by ring
      _ = 32 * Real.sqrt 2 := by rw [hr10]
  have hr12 : Real.sqrt 2 ^ 12 = 64 := by
    calc Real.sqrt 2 ^ 12 = ((Real.sqrt 2) ^ 2) ^ 6 := by ring
      _ = 64 := by rw [hr2]; norm_num
  have hr13 : Real.sqrt 2 ^ 13 = 64 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 13 = Real.sqrt 2 ^ 12 * Real.sqrt 2 := by ring
      _ = 64 * Real.sqrt 2 := by rw [hr12]
  simp only [pow_two, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11, hr12, hr13, Real.exp_zero, mul_one]
  ring_nf
  try simp only [Real.exp_zero, mul_one]
  ring_nf
lemma eval_p4_c4 (s : ℝ) (hs : s ≠ 0) : (curveEnergyJet s 1 1 0 0).c4 = 24 * rawP4 s := by
  simp only [rawP4, rawP4_0, rawP4_1, rawP4_2, exp1, exp2, r2]
  simp only [curveEnergyJet, curveFun, Jet4.smul, Jet4.add, Jet4.sub, Jet4.neg, Jet4.mul,
    Jet4.const, Jet4.expJet, Jet4.sqrtJet, Jet4.cosQuadJet, Jet4.sinQuadJet,
    scaledAtomJet, jetLin, Jet4.congr, Jet4.idJet]
  set sq : ℝ := Real.sqrt codeQ
  set sr : ℝ := Real.sqrt (1 - codeQ)
  have hsq : sq * sq = codeQ := by dsimp only [sq]; exact Real.mul_self_sqrt codeQ_pos_C.le
  have h1q : sr * sr = 1 - codeQ := by dsimp only [sr]; exact Real.mul_self_sqrt one_sub_codeQ_pos_C.le
  simp only [Real.exp_zero, mul_zero, mul_one, one_mul, zero_mul, zero_add, add_zero,
    sub_zero, zero_sub, sub_self, neg_zero, neg_mul, mul_neg, neg_neg, Real.cos_zero, Real.sin_zero,
    Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Real.sqrt_one, pow_two, one_pow, (show (0:ℝ)^2 = 0 by norm_num), (show (0:ℝ)^3 = 0 by norm_num),
    (show (0:ℝ)^4 = 0 by norm_num), zero_div, div_zero, (show (-1 : ℝ) ^ 3 = -1 by norm_num),
    (show (-1 : ℝ) ^ 4 = 1 by norm_num), hsq, h1q,
    Real.sq_sqrt codeQ_pos_C.le, Real.sq_sqrt one_sub_codeQ_pos_C.le,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring_nf
  simp only [pow_two, hsq, h1q, Real.sq_sqrt codeQ_pos_C.le, Real.sq_sqrt one_sub_codeQ_pos_C.le,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring_nf
  simp only [pow_two, hsq, h1q]
  have h1qne : (1 - codeQ) ≠ 0 := one_sub_codeQ_pos_C.ne'
  have hpoly2 : (8 - 16 * codeQ + 8 * codeQ ^ 2 : ℝ) ≠ 0 := by
    have h : 8 - 16 * codeQ + 8 * codeQ ^ 2 = 8 * (1 - codeQ) ^ 2 := by ring
    rw [h]; positivity
  have hpoly3 : (1 - 2 * codeQ + codeQ ^ 2 : ℝ) ≠ 0 := by
    have h : 1 - 2 * codeQ + codeQ ^ 2 = (1 - codeQ) ^ 2 := by ring
    rw [h]; positivity
  field_simp [hs, h1qne, hpoly2, hpoly3]
  ring_nf
  have sr2 : sr ^ 2 = 1 - codeQ := by rw [pow_two, h1q]
  have sr4 : sr ^ 4 = (1 - codeQ) ^ 2 := by
    calc sr ^ 4 = (sr ^ 2) ^ 2 := by ring
      _ = (1 - codeQ) ^ 2 := by rw [sr2]
  have sr6 : sr ^ 6 = (1 - codeQ) ^ 3 := by
    calc sr ^ 6 = (sr ^ 2) ^ 3 := by ring
      _ = (1 - codeQ) ^ 3 := by rw [sr2]
  have sr8 : sr ^ 8 = (1 - codeQ) ^ 4 := by
    calc sr ^ 8 = (sr ^ 2) ^ 4 := by ring
      _ = (1 - codeQ) ^ 4 := by rw [sr2]
  try simp only [sr2, sr4, sr6, sr8]
  have hqeq : codeQ = (2 * Real.sqrt 2 - 1) / 7 := by simpa [r2] using codeQ_eq_r2
  rw [hqeq]
  ring_nf
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hr3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 3 = (Real.sqrt 2) ^ 2 * Real.sqrt 2 := by ring
      _ = 2 * Real.sqrt 2 := by rw [hr2]
  have hr4 : Real.sqrt 2 ^ 4 = 4 := by
    calc Real.sqrt 2 ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 := by ring
      _ = 4 := by rw [hr2]; norm_num
  have hr5 : Real.sqrt 2 ^ 5 = 4 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 5 = Real.sqrt 2 ^ 4 * Real.sqrt 2 := by ring
      _ = 4 * Real.sqrt 2 := by rw [hr4]
  have hr6 : Real.sqrt 2 ^ 6 = 8 := by
    calc Real.sqrt 2 ^ 6 = ((Real.sqrt 2) ^ 2) ^ 3 := by ring
      _ = 8 := by rw [hr2]; norm_num
  have hr7 : Real.sqrt 2 ^ 7 = 8 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 7 = Real.sqrt 2 ^ 6 * Real.sqrt 2 := by ring
      _ = 8 * Real.sqrt 2 := by rw [hr6]
  have hr8 : Real.sqrt 2 ^ 8 = 16 := by
    calc Real.sqrt 2 ^ 8 = ((Real.sqrt 2) ^ 2) ^ 4 := by ring
      _ = 16 := by rw [hr2]; norm_num
  have hr9 : Real.sqrt 2 ^ 9 = 16 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 9 = Real.sqrt 2 ^ 8 * Real.sqrt 2 := by ring
      _ = 16 * Real.sqrt 2 := by rw [hr8]
  have hr10 : Real.sqrt 2 ^ 10 = 32 := by
    calc Real.sqrt 2 ^ 10 = ((Real.sqrt 2) ^ 2) ^ 5 := by ring
      _ = 32 := by rw [hr2]; norm_num
  have hr11 : Real.sqrt 2 ^ 11 = 32 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 11 = Real.sqrt 2 ^ 10 * Real.sqrt 2 := by ring
      _ = 32 * Real.sqrt 2 := by rw [hr10]
  have hr12 : Real.sqrt 2 ^ 12 = 64 := by
    calc Real.sqrt 2 ^ 12 = ((Real.sqrt 2) ^ 2) ^ 6 := by ring
      _ = 64 := by rw [hr2]; norm_num
  have hr13 : Real.sqrt 2 ^ 13 = 64 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 13 = Real.sqrt 2 ^ 12 * Real.sqrt 2 := by ring
      _ = 64 * Real.sqrt 2 := by rw [hr12]
  simp only [pow_two, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11, hr12, hr13, Real.exp_zero, mul_one]
  ring_nf
  try simp only [Real.exp_zero, mul_one]
  ring_nf
lemma eval_d2_c2 (s : ℝ) (hs : s ≠ 0) : (curveEnergyJet s 0 0 1 0).c2 = 2 * rawD s := by
  simp only [rawD, rawD_0, rawD_1, exp1, exp2, r2]
  simp only [curveEnergyJet, curveFun, Jet4.smul, Jet4.add, Jet4.sub, Jet4.neg, Jet4.mul,
    Jet4.const, Jet4.expJet, Jet4.sqrtJet, Jet4.cosQuadJet, Jet4.sinQuadJet,
    scaledAtomJet, jetLin, Jet4.congr, Jet4.idJet]
  set sq : ℝ := Real.sqrt codeQ
  set sr : ℝ := Real.sqrt (1 - codeQ)
  have hsq : sq * sq = codeQ := by dsimp only [sq]; exact Real.mul_self_sqrt codeQ_pos_C.le
  have h1q : sr * sr = 1 - codeQ := by dsimp only [sr]; exact Real.mul_self_sqrt one_sub_codeQ_pos_C.le
  simp only [Real.exp_zero, mul_zero, mul_one, one_mul, zero_mul, zero_add, add_zero,
    sub_zero, zero_sub, sub_self, neg_zero, neg_mul, mul_neg, neg_neg, Real.cos_zero, Real.sin_zero,
    Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Real.sqrt_one, pow_two, one_pow, (show (0:ℝ)^2 = 0 by norm_num), (show (0:ℝ)^3 = 0 by norm_num),
    (show (0:ℝ)^4 = 0 by norm_num), zero_div, div_zero, (show (-1 : ℝ) ^ 3 = -1 by norm_num),
    (show (-1 : ℝ) ^ 4 = 1 by norm_num), hsq, h1q,
    Real.sq_sqrt codeQ_pos_C.le, Real.sq_sqrt one_sub_codeQ_pos_C.le,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring_nf
  simp only [pow_two, hsq, h1q, Real.sq_sqrt codeQ_pos_C.le, Real.sq_sqrt one_sub_codeQ_pos_C.le,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring_nf
  simp only [pow_two, hsq, h1q]
  have h1qne : (1 - codeQ) ≠ 0 := one_sub_codeQ_pos_C.ne'
  have hpoly2 : (8 - 16 * codeQ + 8 * codeQ ^ 2 : ℝ) ≠ 0 := by
    have h : 8 - 16 * codeQ + 8 * codeQ ^ 2 = 8 * (1 - codeQ) ^ 2 := by ring
    rw [h]; positivity
  have hpoly3 : (1 - 2 * codeQ + codeQ ^ 2 : ℝ) ≠ 0 := by
    have h : 1 - 2 * codeQ + codeQ ^ 2 = (1 - codeQ) ^ 2 := by ring
    rw [h]; positivity
  field_simp [hs, h1qne, hpoly2, hpoly3]
  ring_nf
  have sr2 : sr ^ 2 = 1 - codeQ := by rw [pow_two, h1q]
  have sr4 : sr ^ 4 = (1 - codeQ) ^ 2 := by
    calc sr ^ 4 = (sr ^ 2) ^ 2 := by ring
      _ = (1 - codeQ) ^ 2 := by rw [sr2]
  have sr6 : sr ^ 6 = (1 - codeQ) ^ 3 := by
    calc sr ^ 6 = (sr ^ 2) ^ 3 := by ring
      _ = (1 - codeQ) ^ 3 := by rw [sr2]
  have sr8 : sr ^ 8 = (1 - codeQ) ^ 4 := by
    calc sr ^ 8 = (sr ^ 2) ^ 4 := by ring
      _ = (1 - codeQ) ^ 4 := by rw [sr2]
  try simp only [sr2, sr4, sr6, sr8]
  have hqeq : codeQ = (2 * Real.sqrt 2 - 1) / 7 := by simpa [r2] using codeQ_eq_r2
  rw [hqeq]
  ring_nf
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hr3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 3 = (Real.sqrt 2) ^ 2 * Real.sqrt 2 := by ring
      _ = 2 * Real.sqrt 2 := by rw [hr2]
  have hr4 : Real.sqrt 2 ^ 4 = 4 := by
    calc Real.sqrt 2 ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 := by ring
      _ = 4 := by rw [hr2]; norm_num
  have hr5 : Real.sqrt 2 ^ 5 = 4 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 5 = Real.sqrt 2 ^ 4 * Real.sqrt 2 := by ring
      _ = 4 * Real.sqrt 2 := by rw [hr4]
  have hr6 : Real.sqrt 2 ^ 6 = 8 := by
    calc Real.sqrt 2 ^ 6 = ((Real.sqrt 2) ^ 2) ^ 3 := by ring
      _ = 8 := by rw [hr2]; norm_num
  have hr7 : Real.sqrt 2 ^ 7 = 8 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 7 = Real.sqrt 2 ^ 6 * Real.sqrt 2 := by ring
      _ = 8 * Real.sqrt 2 := by rw [hr6]
  have hr8 : Real.sqrt 2 ^ 8 = 16 := by
    calc Real.sqrt 2 ^ 8 = ((Real.sqrt 2) ^ 2) ^ 4 := by ring
      _ = 16 := by rw [hr2]; norm_num
  have hr9 : Real.sqrt 2 ^ 9 = 16 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 9 = Real.sqrt 2 ^ 8 * Real.sqrt 2 := by ring
      _ = 16 * Real.sqrt 2 := by rw [hr8]
  have hr10 : Real.sqrt 2 ^ 10 = 32 := by
    calc Real.sqrt 2 ^ 10 = ((Real.sqrt 2) ^ 2) ^ 5 := by ring
      _ = 32 := by rw [hr2]; norm_num
  have hr11 : Real.sqrt 2 ^ 11 = 32 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 11 = Real.sqrt 2 ^ 10 * Real.sqrt 2 := by ring
      _ = 32 * Real.sqrt 2 := by rw [hr10]
  have hr12 : Real.sqrt 2 ^ 12 = 64 := by
    calc Real.sqrt 2 ^ 12 = ((Real.sqrt 2) ^ 2) ^ 6 := by ring
      _ = 64 := by rw [hr2]; norm_num
  have hr13 : Real.sqrt 2 ^ 13 = 64 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 13 = Real.sqrt 2 ^ 12 * Real.sqrt 2 := by ring
      _ = 64 * Real.sqrt 2 := by rw [hr12]
  simp only [pow_two, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11, hr12, hr13, Real.exp_zero, mul_one]
  ring_nf
  try simp only [Real.exp_zero, mul_one]
  ring_nf
lemma eval_plus4_c4 (s : ℝ) (hs : s ≠ 0) : (curveEnergyJet s 1 1 0 1).c4 = 24 * rawPlus4 s := by
  simp only [rawPlus4, rawPlus4_0, rawPlus4_1, rawPlus4_2, exp1, exp2, r2]
  simp only [curveEnergyJet, curveFun, Jet4.smul, Jet4.add, Jet4.sub, Jet4.neg, Jet4.mul,
    Jet4.const, Jet4.expJet, Jet4.sqrtJet, Jet4.cosQuadJet, Jet4.sinQuadJet,
    scaledAtomJet, jetLin, Jet4.congr, Jet4.idJet]
  set sq : ℝ := Real.sqrt codeQ
  set sr : ℝ := Real.sqrt (1 - codeQ)
  have hsq : sq * sq = codeQ := by dsimp only [sq]; exact Real.mul_self_sqrt codeQ_pos_C.le
  have h1q : sr * sr = 1 - codeQ := by dsimp only [sr]; exact Real.mul_self_sqrt one_sub_codeQ_pos_C.le
  simp only [Real.exp_zero, mul_zero, mul_one, one_mul, zero_mul, zero_add, add_zero,
    sub_zero, zero_sub, sub_self, neg_zero, neg_mul, mul_neg, neg_neg, Real.cos_zero, Real.sin_zero,
    Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Real.sqrt_one, pow_two, one_pow, (show (0:ℝ)^2 = 0 by norm_num), (show (0:ℝ)^3 = 0 by norm_num),
    (show (0:ℝ)^4 = 0 by norm_num), zero_div, div_zero, (show (-1 : ℝ) ^ 3 = -1 by norm_num),
    (show (-1 : ℝ) ^ 4 = 1 by norm_num), hsq, h1q,
    Real.sq_sqrt codeQ_pos_C.le, Real.sq_sqrt one_sub_codeQ_pos_C.le,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring_nf
  simp only [pow_two, hsq, h1q, Real.sq_sqrt codeQ_pos_C.le, Real.sq_sqrt one_sub_codeQ_pos_C.le,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring_nf
  simp only [pow_two, hsq, h1q]
  have h1qne : (1 - codeQ) ≠ 0 := one_sub_codeQ_pos_C.ne'
  have hpoly2 : (8 - 16 * codeQ + 8 * codeQ ^ 2 : ℝ) ≠ 0 := by
    have h : 8 - 16 * codeQ + 8 * codeQ ^ 2 = 8 * (1 - codeQ) ^ 2 := by ring
    rw [h]; positivity
  have hpoly3 : (1 - 2 * codeQ + codeQ ^ 2 : ℝ) ≠ 0 := by
    have h : 1 - 2 * codeQ + codeQ ^ 2 = (1 - codeQ) ^ 2 := by ring
    rw [h]; positivity
  field_simp [hs, h1qne, hpoly2, hpoly3]
  ring_nf
  have sr2 : sr ^ 2 = 1 - codeQ := by rw [pow_two, h1q]
  have sr4 : sr ^ 4 = (1 - codeQ) ^ 2 := by
    calc sr ^ 4 = (sr ^ 2) ^ 2 := by ring
      _ = (1 - codeQ) ^ 2 := by rw [sr2]
  have sr6 : sr ^ 6 = (1 - codeQ) ^ 3 := by
    calc sr ^ 6 = (sr ^ 2) ^ 3 := by ring
      _ = (1 - codeQ) ^ 3 := by rw [sr2]
  have sr8 : sr ^ 8 = (1 - codeQ) ^ 4 := by
    calc sr ^ 8 = (sr ^ 2) ^ 4 := by ring
      _ = (1 - codeQ) ^ 4 := by rw [sr2]
  try simp only [sr2, sr4, sr6, sr8]
  have hqeq : codeQ = (2 * Real.sqrt 2 - 1) / 7 := by simpa [r2] using codeQ_eq_r2
  rw [hqeq]
  ring_nf
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hr3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 3 = (Real.sqrt 2) ^ 2 * Real.sqrt 2 := by ring
      _ = 2 * Real.sqrt 2 := by rw [hr2]
  have hr4 : Real.sqrt 2 ^ 4 = 4 := by
    calc Real.sqrt 2 ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 := by ring
      _ = 4 := by rw [hr2]; norm_num
  have hr5 : Real.sqrt 2 ^ 5 = 4 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 5 = Real.sqrt 2 ^ 4 * Real.sqrt 2 := by ring
      _ = 4 * Real.sqrt 2 := by rw [hr4]
  have hr6 : Real.sqrt 2 ^ 6 = 8 := by
    calc Real.sqrt 2 ^ 6 = ((Real.sqrt 2) ^ 2) ^ 3 := by ring
      _ = 8 := by rw [hr2]; norm_num
  have hr7 : Real.sqrt 2 ^ 7 = 8 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 7 = Real.sqrt 2 ^ 6 * Real.sqrt 2 := by ring
      _ = 8 * Real.sqrt 2 := by rw [hr6]
  have hr8 : Real.sqrt 2 ^ 8 = 16 := by
    calc Real.sqrt 2 ^ 8 = ((Real.sqrt 2) ^ 2) ^ 4 := by ring
      _ = 16 := by rw [hr2]; norm_num
  have hr9 : Real.sqrt 2 ^ 9 = 16 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 9 = Real.sqrt 2 ^ 8 * Real.sqrt 2 := by ring
      _ = 16 * Real.sqrt 2 := by rw [hr8]
  have hr10 : Real.sqrt 2 ^ 10 = 32 := by
    calc Real.sqrt 2 ^ 10 = ((Real.sqrt 2) ^ 2) ^ 5 := by ring
      _ = 32 := by rw [hr2]; norm_num
  have hr11 : Real.sqrt 2 ^ 11 = 32 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 11 = Real.sqrt 2 ^ 10 * Real.sqrt 2 := by ring
      _ = 32 * Real.sqrt 2 := by rw [hr10]
  have hr12 : Real.sqrt 2 ^ 12 = 64 := by
    calc Real.sqrt 2 ^ 12 = ((Real.sqrt 2) ^ 2) ^ 6 := by ring
      _ = 64 := by rw [hr2]; norm_num
  have hr13 : Real.sqrt 2 ^ 13 = 64 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 13 = Real.sqrt 2 ^ 12 * Real.sqrt 2 := by ring
      _ = 64 * Real.sqrt 2 := by rw [hr12]
  simp only [pow_two, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11, hr12, hr13, Real.exp_zero, mul_one]
  ring_nf
  try simp only [Real.exp_zero, mul_one]
  ring_nf
lemma eval_minus4_c4 (s : ℝ) (hs : s ≠ 0) : (curveEnergyJet s 1 1 0 (-1)).c4 = 24 * rawMinus4 s := by
  simp only [rawMinus4, rawMinus4_0, rawMinus4_1, rawMinus4_2, exp1, exp2, r2]
  simp only [curveEnergyJet, curveFun, Jet4.smul, Jet4.add, Jet4.sub, Jet4.neg, Jet4.mul,
    Jet4.const, Jet4.expJet, Jet4.sqrtJet, Jet4.cosQuadJet, Jet4.sinQuadJet,
    scaledAtomJet, jetLin, Jet4.congr, Jet4.idJet]
  set sq : ℝ := Real.sqrt codeQ
  set sr : ℝ := Real.sqrt (1 - codeQ)
  have hsq : sq * sq = codeQ := by dsimp only [sq]; exact Real.mul_self_sqrt codeQ_pos_C.le
  have h1q : sr * sr = 1 - codeQ := by dsimp only [sr]; exact Real.mul_self_sqrt one_sub_codeQ_pos_C.le
  simp only [Real.exp_zero, mul_zero, mul_one, one_mul, zero_mul, zero_add, add_zero,
    sub_zero, zero_sub, sub_self, neg_zero, neg_mul, mul_neg, neg_neg, Real.cos_zero, Real.sin_zero,
    Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Real.sqrt_one, pow_two, one_pow, (show (0:ℝ)^2 = 0 by norm_num), (show (0:ℝ)^3 = 0 by norm_num),
    (show (0:ℝ)^4 = 0 by norm_num), zero_div, div_zero, (show (-1 : ℝ) ^ 3 = -1 by norm_num),
    (show (-1 : ℝ) ^ 4 = 1 by norm_num), hsq, h1q,
    Real.sq_sqrt codeQ_pos_C.le, Real.sq_sqrt one_sub_codeQ_pos_C.le,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring_nf
  simp only [pow_two, hsq, h1q, Real.sq_sqrt codeQ_pos_C.le, Real.sq_sqrt one_sub_codeQ_pos_C.le,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring_nf
  simp only [pow_two, hsq, h1q]
  have h1qne : (1 - codeQ) ≠ 0 := one_sub_codeQ_pos_C.ne'
  have hpoly2 : (8 - 16 * codeQ + 8 * codeQ ^ 2 : ℝ) ≠ 0 := by
    have h : 8 - 16 * codeQ + 8 * codeQ ^ 2 = 8 * (1 - codeQ) ^ 2 := by ring
    rw [h]; positivity
  have hpoly3 : (1 - 2 * codeQ + codeQ ^ 2 : ℝ) ≠ 0 := by
    have h : 1 - 2 * codeQ + codeQ ^ 2 = (1 - codeQ) ^ 2 := by ring
    rw [h]; positivity
  field_simp [hs, h1qne, hpoly2, hpoly3]
  ring_nf
  have sr2 : sr ^ 2 = 1 - codeQ := by rw [pow_two, h1q]
  have sr4 : sr ^ 4 = (1 - codeQ) ^ 2 := by
    calc sr ^ 4 = (sr ^ 2) ^ 2 := by ring
      _ = (1 - codeQ) ^ 2 := by rw [sr2]
  have sr6 : sr ^ 6 = (1 - codeQ) ^ 3 := by
    calc sr ^ 6 = (sr ^ 2) ^ 3 := by ring
      _ = (1 - codeQ) ^ 3 := by rw [sr2]
  have sr8 : sr ^ 8 = (1 - codeQ) ^ 4 := by
    calc sr ^ 8 = (sr ^ 2) ^ 4 := by ring
      _ = (1 - codeQ) ^ 4 := by rw [sr2]
  try simp only [sr2, sr4, sr6, sr8]
  have hqeq : codeQ = (2 * Real.sqrt 2 - 1) / 7 := by simpa [r2] using codeQ_eq_r2
  rw [hqeq]
  ring_nf
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hr3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 3 = (Real.sqrt 2) ^ 2 * Real.sqrt 2 := by ring
      _ = 2 * Real.sqrt 2 := by rw [hr2]
  have hr4 : Real.sqrt 2 ^ 4 = 4 := by
    calc Real.sqrt 2 ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 := by ring
      _ = 4 := by rw [hr2]; norm_num
  have hr5 : Real.sqrt 2 ^ 5 = 4 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 5 = Real.sqrt 2 ^ 4 * Real.sqrt 2 := by ring
      _ = 4 * Real.sqrt 2 := by rw [hr4]
  have hr6 : Real.sqrt 2 ^ 6 = 8 := by
    calc Real.sqrt 2 ^ 6 = ((Real.sqrt 2) ^ 2) ^ 3 := by ring
      _ = 8 := by rw [hr2]; norm_num
  have hr7 : Real.sqrt 2 ^ 7 = 8 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 7 = Real.sqrt 2 ^ 6 * Real.sqrt 2 := by ring
      _ = 8 * Real.sqrt 2 := by rw [hr6]
  have hr8 : Real.sqrt 2 ^ 8 = 16 := by
    calc Real.sqrt 2 ^ 8 = ((Real.sqrt 2) ^ 2) ^ 4 := by ring
      _ = 16 := by rw [hr2]; norm_num
  have hr9 : Real.sqrt 2 ^ 9 = 16 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 9 = Real.sqrt 2 ^ 8 * Real.sqrt 2 := by ring
      _ = 16 * Real.sqrt 2 := by rw [hr8]
  have hr10 : Real.sqrt 2 ^ 10 = 32 := by
    calc Real.sqrt 2 ^ 10 = ((Real.sqrt 2) ^ 2) ^ 5 := by ring
      _ = 32 := by rw [hr2]; norm_num
  have hr11 : Real.sqrt 2 ^ 11 = 32 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 11 = Real.sqrt 2 ^ 10 * Real.sqrt 2 := by ring
      _ = 32 * Real.sqrt 2 := by rw [hr10]
  have hr12 : Real.sqrt 2 ^ 12 = 64 := by
    calc Real.sqrt 2 ^ 12 = ((Real.sqrt 2) ^ 2) ^ 6 := by ring
      _ = 64 := by rw [hr2]; norm_num
  have hr13 : Real.sqrt 2 ^ 13 = 64 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 13 = Real.sqrt 2 ^ 12 * Real.sqrt 2 := by ring
      _ = 64 * Real.sqrt 2 := by rw [hr12]
  simp only [pow_two, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11, hr12, hr13, Real.exp_zero, mul_one]
  ring_nf
  try simp only [Real.exp_zero, mul_one]
  ring_nf
