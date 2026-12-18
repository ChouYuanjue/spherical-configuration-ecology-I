import SphereWork.M818.M2Cert
import Mathlib

noncomputable section

namespace Sphere.Proofs.M818M2Pos

open Sphere.Proofs.M818M2Cert

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

lemma sqrt2_sq : (Real.sqrt 2)^2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
lemma sqrt2_pow_eq (n : ℕ) :
    (Real.sqrt 2)^n = if n % 2 = 0 then (2:ℝ)^(n/2) else (2:ℝ)^(n/2) * Real.sqrt 2 := by
  have hn : n = 2*(n/2) + n%2 := by omega
  rw [hn, pow_add, pow_mul, sqrt2_sq]
  by_cases hmod : n % 2 = 0
  · simp [hmod]
  · have h1 : n % 2 = 1 := by omega
    have hd : (2*(n/2)+1)/2 = n/2 := by omega
    simp [h1, hd]

def r : ℝ := Real.sqrt 2 / 2
def Delta (q : ℝ) : ℝ := 2*q + r*(1-q)
def sbn (q : ℝ) : ℝ := 3*q + r*(1-q) - 1
def scn (q : ℝ) : ℝ := 2*r*(1-q)

def NX1 (q : ℝ) : ℝ := -2*Delta q + 3*scn q + 4*(1-q)
def NY1 (q : ℝ) : ℝ := -2*q*Delta q + scn q*(3*q+4*r*q-4*r) + 12*q*(1-q)
def NZ1 (q : ℝ) : ℝ := -4*Delta q - 2*sbn q + (1+2*r)*scn q

def NX2 (q : ℝ) : ℝ :=
  -2*(Delta q)^2 + 3*(scn q)^2 + (1-q)*(2*(2:ℝ)*(Delta q)^1 + (1-r)*(2:ℝ)*(scn q)^1)
def NY2 (q : ℝ) : ℝ :=
  -2*q*(Delta q)^2 + (scn q)^2*(3*q+4*r*q-4*r) + q*(1-q)*(2*(2:ℝ)*(Delta q)^1 + (5+7*r)*(2:ℝ)*(scn q)^1)
def NZ2 (q : ℝ) : ℝ :=
  -4*(Delta q)^2 - 2*(sbn q)^2 + (1+2*r)*(scn q)^2 + (1-q)*(2*(2:ℝ)*(Delta q)^1 - (1+r)*(2:ℝ)*(scn q)^1)

def NX3 (q : ℝ) : ℝ :=
  -2*(Delta q)^3 + 3*(scn q)^3 + (1-q)*(2*(3:ℝ)*(Delta q)^2 + (1-r)*(3:ℝ)*(scn q)^2)
def NY3 (q : ℝ) : ℝ :=
  -2*q*(Delta q)^3 + (scn q)^3*(3*q+4*r*q-4*r) + q*(1-q)*(2*(3:ℝ)*(Delta q)^2 + (5+7*r)*(3:ℝ)*(scn q)^2)
def NZ3 (q : ℝ) : ℝ :=
  -4*(Delta q)^3 - 2*(sbn q)^3 + (1+2*r)*(scn q)^3 + (1-q)*(2*(3:ℝ)*(Delta q)^2 - (1+r)*(3:ℝ)*(scn q)^2)

def NX4 (q : ℝ) : ℝ :=
  -2*(Delta q)^4 + 3*(scn q)^4 + (1-q)*(2*(4:ℝ)*(Delta q)^3 + (1-r)*(4:ℝ)*(scn q)^3)
def NY4 (q : ℝ) : ℝ :=
  -2*q*(Delta q)^4 + (scn q)^4*(3*q+4*r*q-4*r) + q*(1-q)*(2*(4:ℝ)*(Delta q)^3 + (5+7*r)*(4:ℝ)*(scn q)^3)
def NZ4 (q : ℝ) : ℝ :=
  -4*(Delta q)^4 - 2*(sbn q)^4 + (1+2*r)*(scn q)^4 + (1-q)*(2*(4:ℝ)*(Delta q)^3 - (1+r)*(4:ℝ)*(scn q)^3)

def NX5 (q : ℝ) : ℝ :=
  -2*(Delta q)^5 + 3*(scn q)^5 + (1-q)*(2*(5:ℝ)*(Delta q)^4 + (1-r)*(5:ℝ)*(scn q)^4)
def NY5 (q : ℝ) : ℝ :=
  -2*q*(Delta q)^5 + (scn q)^5*(3*q+4*r*q-4*r) + q*(1-q)*(2*(5:ℝ)*(Delta q)^4 + (5+7*r)*(5:ℝ)*(scn q)^4)
def NZ5 (q : ℝ) : ℝ :=
  -4*(Delta q)^5 - 2*(sbn q)^5 + (1+2*r)*(scn q)^5 + (1-q)*(2*(5:ℝ)*(Delta q)^4 - (1+r)*(5:ℝ)*(scn q)^4)

def NX6 (q : ℝ) : ℝ :=
  -2*(Delta q)^6 + 3*(scn q)^6 + (1-q)*(2*(6:ℝ)*(Delta q)^5 + (1-r)*(6:ℝ)*(scn q)^5)
def NY6 (q : ℝ) : ℝ :=
  -2*q*(Delta q)^6 + (scn q)^6*(3*q+4*r*q-4*r) + q*(1-q)*(2*(6:ℝ)*(Delta q)^5 + (5+7*r)*(6:ℝ)*(scn q)^5)
def NZ6 (q : ℝ) : ℝ :=
  -4*(Delta q)^6 - 2*(sbn q)^6 + (1+2*r)*(scn q)^6 + (1-q)*(2*(6:ℝ)*(Delta q)^5 - (1+r)*(6:ℝ)*(scn q)^5)

def NX7 (q : ℝ) : ℝ :=
  -2*(Delta q)^7 + 3*(scn q)^7 + (1-q)*(2*(7:ℝ)*(Delta q)^6 + (1-r)*(7:ℝ)*(scn q)^6)
def NY7 (q : ℝ) : ℝ :=
  -2*q*(Delta q)^7 + (scn q)^7*(3*q+4*r*q-4*r) + q*(1-q)*(2*(7:ℝ)*(Delta q)^6 + (5+7*r)*(7:ℝ)*(scn q)^6)
def NZ7 (q : ℝ) : ℝ :=
  -4*(Delta q)^7 - 2*(sbn q)^7 + (1+2*r)*(scn q)^7 + (1-q)*(2*(7:ℝ)*(Delta q)^6 - (1+r)*(7:ℝ)*(scn q)^6)

def NX8 (q : ℝ) : ℝ :=
  -2*(Delta q)^8 + 3*(scn q)^8 + (1-q)*(2*(8:ℝ)*(Delta q)^7 + (1-r)*(8:ℝ)*(scn q)^7)
def NY8 (q : ℝ) : ℝ :=
  -2*q*(Delta q)^8 + (scn q)^8*(3*q+4*r*q-4*r) + q*(1-q)*(2*(8:ℝ)*(Delta q)^7 + (5+7*r)*(8:ℝ)*(scn q)^7)
def NZ8 (q : ℝ) : ℝ :=
  -4*(Delta q)^8 - 2*(sbn q)^8 + (1+2*r)*(scn q)^8 + (1-q)*(2*(8:ℝ)*(Delta q)^7 - (1+r)*(8:ℝ)*(scn q)^7)

def NX9 (q : ℝ) : ℝ :=
  -2*(Delta q)^9 + 3*(scn q)^9 + (1-q)*(2*(9:ℝ)*(Delta q)^8 + (1-r)*(9:ℝ)*(scn q)^8)
def NY9 (q : ℝ) : ℝ :=
  -2*q*(Delta q)^9 + (scn q)^9*(3*q+4*r*q-4*r) + q*(1-q)*(2*(9:ℝ)*(Delta q)^8 + (5+7*r)*(9:ℝ)*(scn q)^8)
def NZ9 (q : ℝ) : ℝ :=
  -4*(Delta q)^9 - 2*(sbn q)^9 + (1+2*r)*(scn q)^9 + (1-q)*(2*(9:ℝ)*(Delta q)^8 - (1+r)*(9:ℝ)*(scn q)^8)

lemma idX_1 (q : ℝ) : (2:ℝ) * NX1 q = X1 q := by
  unfold NX1 X1 Delta scn r
  ring_nf
  try (simp only [sqrt2_pow_eq]; norm_num; ring)

lemma idD_1 (q : ℝ) : (4:ℝ) * (NX1 q * NY1 q - q * (NZ1 q)^2) = D1 q := by
  unfold NX1 NY1 NZ1 D1 Q1 Delta sbn scn r
  ring_nf
  try (simp only [sqrt2_pow_eq]; norm_num; ring)

lemma idX_2 (q : ℝ) : (4:ℝ) * NX2 q = X2 q := by
  unfold NX2 X2 Delta scn r
  ring_nf
  try (simp only [sqrt2_pow_eq]; norm_num; ring)

lemma idD_2 (q : ℝ) : (16:ℝ) * (NX2 q * NY2 q - q * (NZ2 q)^2) = D2 q := by
  unfold NX2 NY2 NZ2 D2 Delta sbn scn r
  ring_nf
  try (simp only [sqrt2_pow_eq]; norm_num; ring)

lemma idX_3 (q : ℝ) : (8:ℝ) * NX3 q = X3 q := by
  unfold NX3 X3 Delta scn r
  ring_nf
  try (simp only [sqrt2_pow_eq]; norm_num; ring)

lemma idD_3 (q : ℝ) : (64:ℝ) * (NX3 q * NY3 q - q * (NZ3 q)^2) = D3 q := by
  unfold NX3 NY3 NZ3 D3 Delta sbn scn r
  ring_nf
  try (simp only [sqrt2_pow_eq]; norm_num; ring)

lemma idX_4 (q : ℝ) : (16:ℝ) * NX4 q = X4 q := by
  unfold NX4 X4 Delta scn r
  ring_nf
  try (simp only [sqrt2_pow_eq]; norm_num; ring)

lemma idD_4 (q : ℝ) : (256:ℝ) * (NX4 q * NY4 q - q * (NZ4 q)^2) = D4 q := by
  unfold NX4 NY4 NZ4 D4 Delta sbn scn r
  ring_nf
  try (simp only [sqrt2_pow_eq]; norm_num; ring)

lemma idX_5 (q : ℝ) : (32:ℝ) * NX5 q = X5 q := by
  unfold NX5 X5 Delta scn r
  ring_nf
  try (simp only [sqrt2_pow_eq]; norm_num; ring)

lemma idD_5 (q : ℝ) : (1024:ℝ) * (NX5 q * NY5 q - q * (NZ5 q)^2) = D5 q := by
  unfold NX5 NY5 NZ5 D5 Delta sbn scn r
  ring_nf
  try (simp only [sqrt2_pow_eq]; norm_num; ring)

lemma idX_6 (q : ℝ) : (64:ℝ) * NX6 q = X6 q := by
  unfold NX6 X6 Delta scn r
  ring_nf
  try (simp only [sqrt2_pow_eq]; norm_num; ring)

lemma idD_6 (q : ℝ) : (4096:ℝ) * (NX6 q * NY6 q - q * (NZ6 q)^2) = D6 q := by
  unfold NX6 NY6 NZ6 D6 Delta sbn scn r
  ring_nf
  try (simp only [sqrt2_pow_eq]; norm_num; ring)

lemma idX_7 (q : ℝ) : (128:ℝ) * NX7 q = X7 q := by
  unfold NX7 X7 Delta scn r
  ring_nf
  try (simp only [sqrt2_pow_eq]; norm_num; ring)

lemma idD_7 (q : ℝ) : (16384:ℝ) * (NX7 q * NY7 q - q * (NZ7 q)^2) = D7 q := by
  unfold NX7 NY7 NZ7 D7 Delta sbn scn r
  ring_nf
  try (simp only [sqrt2_pow_eq]; norm_num; ring)

lemma idX_8 (q : ℝ) : (256:ℝ) * NX8 q = X8 q := by
  unfold NX8 X8 Delta scn r
  ring_nf
  try (simp only [sqrt2_pow_eq]; norm_num; ring)

lemma idD_8 (q : ℝ) : (65536:ℝ) * (NX8 q * NY8 q - q * (NZ8 q)^2) = D8 q := by
  unfold NX8 NY8 NZ8 D8 Delta sbn scn r
  ring_nf
  try (simp only [sqrt2_pow_eq]; norm_num; ring)

lemma idX_9 (q : ℝ) : (512:ℝ) * NX9 q = X9 q := by
  unfold NX9 X9 Delta scn r
  ring_nf
  try (simp only [sqrt2_pow_eq]; norm_num; ring)

lemma idD_9 (q : ℝ) : (262144:ℝ) * (NX9 q * NY9 q - q * (NZ9 q)^2) = D9 q := by
  unfold NX9 NY9 NZ9 D9 Delta sbn scn r
  ring_nf
  try (simp only [sqrt2_pow_eq]; norm_num; ring)

lemma Delta_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 0 < Delta q := by
  unfold Delta r
  have h2 : Real.sqrt 2 = 2 * (Real.sqrt 2 / 2) := by ring
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 2 < 2 := by
    have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    nlinarith [Real.sqrt_nonneg 2]
  nlinarith

lemma two_pow_pos (n : ℕ) : (0:ℝ) < (2:ℝ)^n := by positivity

lemma NX1_pos (q : ℝ) (hq : q ∈ Set.Icc (13/50 : ℝ) (1/3)) : 0 < NX1 q := by
  have hx := X1_pos q hq
  -- X1_pos is on Icc; direct use
  have h2 := idX_1 q
  have hpow : (0:ℝ) < (2:ℝ) := by norm_num
  nlinarith

lemma ND1_pos (q : ℝ) (hq : q ∈ Set.Ioo (13/50 : ℝ) (1/3)) : 0 < NX1 q * NY1 q - q * (NZ1 q)^2 := by
  have hx := D1_pos q hq
  have h4 := idD_1 q
  have hpow : (0:ℝ) < (4:ℝ) := by norm_num
  nlinarith

lemma NX2_pos (q : ℝ) (hq : q ∈ Set.Icc (13/50 : ℝ) (1/3)) : 0 < NX2 q := by
  have hx := X2_pos q hq
  -- X2_pos is on Icc; direct use
  have h2 := idX_2 q
  have hpow : (0:ℝ) < (4:ℝ) := by norm_num
  nlinarith

lemma ND2_pos (q : ℝ) (hq : q ∈ Set.Ioo (13/50 : ℝ) (1/3)) : 0 < NX2 q * NY2 q - q * (NZ2 q)^2 := by
  have hx := D2_pos q ⟨le_of_lt hq.1, le_of_lt hq.2⟩
  have h4 := idD_2 q
  have hpow : (0:ℝ) < (16:ℝ) := by norm_num
  nlinarith

lemma NX3_pos (q : ℝ) (hq : q ∈ Set.Icc (13/50 : ℝ) (1/3)) : 0 < NX3 q := by
  have hx := X3_pos q hq
  -- X3_pos is on Icc; direct use
  have h2 := idX_3 q
  have hpow : (0:ℝ) < (8:ℝ) := by norm_num
  nlinarith

lemma ND3_pos (q : ℝ) (hq : q ∈ Set.Ioo (13/50 : ℝ) (1/3)) : 0 < NX3 q * NY3 q - q * (NZ3 q)^2 := by
  have hx := D3_pos q ⟨le_of_lt hq.1, le_of_lt hq.2⟩
  have h4 := idD_3 q
  have hpow : (0:ℝ) < (64:ℝ) := by norm_num
  nlinarith

lemma NX4_pos (q : ℝ) (hq : q ∈ Set.Icc (13/50 : ℝ) (1/3)) : 0 < NX4 q := by
  have hx := X4_pos q hq
  -- X4_pos is on Icc; direct use
  have h2 := idX_4 q
  have hpow : (0:ℝ) < (16:ℝ) := by norm_num
  nlinarith

lemma ND4_pos (q : ℝ) (hq : q ∈ Set.Ioo (13/50 : ℝ) (1/3)) : 0 < NX4 q * NY4 q - q * (NZ4 q)^2 := by
  have hx := D4_pos q ⟨le_of_lt hq.1, le_of_lt hq.2⟩
  have h4 := idD_4 q
  have hpow : (0:ℝ) < (256:ℝ) := by norm_num
  nlinarith

lemma NX5_pos (q : ℝ) (hq : q ∈ Set.Icc (13/50 : ℝ) (1/3)) : 0 < NX5 q := by
  have hx := X5_pos q hq
  -- X5_pos is on Icc; direct use
  have h2 := idX_5 q
  have hpow : (0:ℝ) < (32:ℝ) := by norm_num
  nlinarith

lemma ND5_pos (q : ℝ) (hq : q ∈ Set.Ioo (13/50 : ℝ) (1/3)) : 0 < NX5 q * NY5 q - q * (NZ5 q)^2 := by
  have hx := D5_pos q ⟨le_of_lt hq.1, le_of_lt hq.2⟩
  have h4 := idD_5 q
  have hpow : (0:ℝ) < (1024:ℝ) := by norm_num
  nlinarith

lemma NX6_pos (q : ℝ) (hq : q ∈ Set.Icc (13/50 : ℝ) (1/3)) : 0 < NX6 q := by
  have hx := X6_pos q hq
  -- X6_pos is on Icc; direct use
  have h2 := idX_6 q
  have hpow : (0:ℝ) < (64:ℝ) := by norm_num
  nlinarith

lemma ND6_pos (q : ℝ) (hq : q ∈ Set.Ioo (13/50 : ℝ) (1/3)) : 0 < NX6 q * NY6 q - q * (NZ6 q)^2 := by
  have hx := D6_pos q ⟨le_of_lt hq.1, le_of_lt hq.2⟩
  have h4 := idD_6 q
  have hpow : (0:ℝ) < (4096:ℝ) := by norm_num
  nlinarith

lemma NX7_pos (q : ℝ) (hq : q ∈ Set.Icc (13/50 : ℝ) (1/3)) : 0 < NX7 q := by
  have hx := X7_pos q hq
  -- X7_pos is on Icc; direct use
  have h2 := idX_7 q
  have hpow : (0:ℝ) < (128:ℝ) := by norm_num
  nlinarith

lemma ND7_pos (q : ℝ) (hq : q ∈ Set.Ioo (13/50 : ℝ) (1/3)) : 0 < NX7 q * NY7 q - q * (NZ7 q)^2 := by
  have hx := D7_pos q ⟨le_of_lt hq.1, le_of_lt hq.2⟩
  have h4 := idD_7 q
  have hpow : (0:ℝ) < (16384:ℝ) := by norm_num
  nlinarith

lemma NX8_pos (q : ℝ) (hq : q ∈ Set.Icc (13/50 : ℝ) (1/3)) : 0 < NX8 q := by
  have hx := X8_pos q hq
  -- X8_pos is on Icc; direct use
  have h2 := idX_8 q
  have hpow : (0:ℝ) < (256:ℝ) := by norm_num
  nlinarith

lemma ND8_pos (q : ℝ) (hq : q ∈ Set.Ioo (13/50 : ℝ) (1/3)) : 0 < NX8 q * NY8 q - q * (NZ8 q)^2 := by
  have hx := D8_pos q ⟨le_of_lt hq.1, le_of_lt hq.2⟩
  have h4 := idD_8 q
  have hpow : (0:ℝ) < (65536:ℝ) := by norm_num
  nlinarith

lemma NX9_pos (q : ℝ) (hq : q ∈ Set.Icc (13/50 : ℝ) (1/3)) : 0 < NX9 q := by
  have hx := X9_pos q hq
  -- X9_pos is on Icc; direct use
  have h2 := idX_9 q
  have hpow : (0:ℝ) < (512:ℝ) := by norm_num
  nlinarith

lemma ND9_pos (q : ℝ) (hq : q ∈ Set.Ioo (13/50 : ℝ) (1/3)) : 0 < NX9 q * NY9 q - q * (NZ9 q)^2 := by
  have hx := D9_pos q ⟨le_of_lt hq.1, le_of_lt hq.2⟩
  have h4 := idD_9 q
  have hpow : (0:ℝ) < (262144:ℝ) := by norm_num
  nlinarith

end Sphere.Proofs.M818M2Pos