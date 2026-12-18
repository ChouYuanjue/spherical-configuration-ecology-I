import SphereWork.M412.Reduction
import SphereWork.M412.Cert1D4
import SphereWork.M412.CertV4
import SphereWork.M412.CertVL24
import SphereWork.M412.CertVL34
import SphereWork.M412.CertVLL34

set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
open scoped BigOperators
open Sphere.Tasks Sphere.Proofs.M412Aux Sphere.Proofs.M412Cert Sphere.Work.M412
namespace Sphere.Proofs.M412Bridge4

def ca : ℝ := ((1768934:ℝ)/10^7)
def cb : ℝ := ((7621336:ℝ)/10^7)
def cd : ℝ := ((11125491:ℝ)/10^7)
def ce : ℝ := ((5461498:ℝ)/10^7)
def cf : ℝ := ((104390:ℝ)/10^7)
def cg : ℝ := ((-368466:ℝ)/10^7)
def cj : ℝ := ((-2551050:ℝ)/10^7)
def ck : ℝ := ((-2400448:ℝ)/10^7)
def cl : ℝ := ((-506623:ℝ)/10^7)
def cm : ℝ := ((-368902:ℝ)/10^7)

lemma R_eq_4 (t : ℝ) :
    Rpoly 4 ca cb cd ce t = evalMonoZ 4 R4c ((t + 1)/2) / (5479812810000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm]
  unfold Rpoly evalMonoZ R4c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num
  ring

lemma V_eq_4 (t u : ℝ) :
    Vpoly 4 ca cb cd ce cf cg cj ck cl cm t u =
      evalMono2Z 4 V4c ((t + 1)/2) ((u + 1)/2) / (5479812810000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm]
  unfold Vpoly Rpoly Qfun evalMono2Z V4c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num
  ring

lemma R0_4 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ Rpoly 4 ca cb cd ce t := by
  intro t ht
  rw [R_eq_4 t]
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  exact div_nonneg (R_4_nonneg _ hx0 hx1) (by norm_num)

lemma V0_4 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    0 ≤ Vpoly 4 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  rw [V_eq_4 t u]
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  exact div_nonneg (V_4_nonneg _ _ hx0 hx1 hy0 hy1) (by norm_num)

lemma rpos_4 : 0 < cb / 2 + 3 * ce / 10 ∧ 0 < cd / 2 ∧ 0 < ce / 2 := by
  constructor <;> norm_num [cb, cd, ce] <;> norm_num

def alpha4_1 : ℝ := ((1682:ℝ)/100000)
def beta4_1 : ℝ := ((1636:ℝ)/10000)

lemma RL_eq_4_1 (t : ℝ) :
    Rpoly 4 ca cb cd ce t - Lfun (frontLimit 1) alpha4_1 beta4_1 t
      = evalMonoZ 4 RL4_2c ((t + 1)/2) / (5479812810000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha4_1, beta4_1]
  unfold Rpoly Lfun evalMonoZ RL4_2c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma RL_4_1 : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 1) alpha4_1 beta4_1 t ≤ Rpoly 4 ca cb cd ce t := by
  intro t ht
  have h := RL_eq_4_1 t
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hcert := RL2_4_nonneg _ hx0 hx1
  have h2 : 0 ≤ Rpoly 4 ca cb cd ce t - Lfun (frontLimit 1) alpha4_1 beta4_1 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma VL_eq_4_1 (t u : ℝ) :
    Vpoly 4 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 1) alpha4_1 beta4_1 t
      = evalMono2Z 4 VL4_2c ((t + 1)/2) ((u + 1)/2) / (5479812810000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha4_1, beta4_1]
  unfold Vpoly Rpoly Qfun Lfun evalMono2Z VL4_2c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma VL_4_1 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 1) alpha4_1 beta4_1 t ≤ Vpoly 4 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  have h := VL_eq_4_1 t u
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  have hcert := VL2_4_nonneg _ _ hx0 hx1 hy0 hy1
  have h2 : 0 ≤ Vpoly 4 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 1) alpha4_1 beta4_1 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma beta_nonneg_4_1 : 0 ≤ beta4_1 := by unfold beta4_1; norm_num

def alpha4_2 : ℝ := ((1375:ℝ)/100000)
def beta4_2 : ℝ := ((1441:ℝ)/10000)

lemma RL_eq_4_2 (t : ℝ) :
    Rpoly 4 ca cb cd ce t - Lfun (frontLimit 2) alpha4_2 beta4_2 t
      = evalMonoZ 4 RL4_3c ((t + 1)/2) / (2739906405000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha4_2, beta4_2]
  unfold Rpoly Lfun evalMonoZ RL4_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma RL_4_2 : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 2) alpha4_2 beta4_2 t ≤ Rpoly 4 ca cb cd ce t := by
  intro t ht
  have h := RL_eq_4_2 t
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hcert := RL3_4_nonneg _ hx0 hx1
  have h2 : 0 ≤ Rpoly 4 ca cb cd ce t - Lfun (frontLimit 2) alpha4_2 beta4_2 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma VL_eq_4_2 (t u : ℝ) :
    Vpoly 4 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha4_2 beta4_2 t
      = evalMono2Z 4 VL4_3c ((t + 1)/2) ((u + 1)/2) / (5479812810000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha4_2, beta4_2]
  unfold Vpoly Rpoly Qfun Lfun evalMono2Z VL4_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma VL_4_2 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 2) alpha4_2 beta4_2 t ≤ Vpoly 4 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  have h := VL_eq_4_2 t u
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  have hcert := VL3_4_nonneg _ _ hx0 hx1 hy0 hy1
  have h2 : 0 ≤ Vpoly 4 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha4_2 beta4_2 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma beta_nonneg_4_2 : 0 ≤ beta4_2 := by unfold beta4_2; norm_num

lemma VLL_eq_4 (t u : ℝ) :
    Vpoly 4 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha4_2 beta4_2 t
      - Lfun (frontLimit 2) alpha4_2 beta4_2 u
      = evalMono2Z 4 VLL4_3c ((t + 1)/2) ((u + 1)/2) / (5479812810000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha4_2, beta4_2]
  unfold Vpoly Rpoly Qfun Lfun evalMono2Z VLL4_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma VLL_4 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 2) alpha4_2 beta4_2 t + Lfun (frontLimit 2) alpha4_2 beta4_2 u ≤ Vpoly 4 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  have h := VLL_eq_4 t u
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  have hcert := VLL3_4_nonneg _ _ hx0 hx1 hy0 hy1
  have h2 : 0 ≤ Vpoly 4 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha4_2 beta4_2 t - Lfun (frontLimit 2) alpha4_2 beta4_2 u := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma E_eq_4_0 (r : ℝ) :
    Eexpr 4 ca cb cd ce cf cg cj ck cl cm (frontLimit 0) 0 0 r 0
      - frontData 0 1 / 100000 = evalMonoZ 4 Z4_1c ((r - (frontLimit 0))/(1 - (frontLimit 0))) / (979753026189680214929491802629680000000000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm]
  unfold Eexpr Rpoly Qfun c1f c2f c3f q8Ref evalMonoZ Z4_1c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit, frontData, Nat.choose]
  norm_num
  ring

lemma E_4_0 : ∀ r ∈ Set.Icc (frontLimit 0) 1,
    frontData 0 1 / 100000 ≤ Eexpr 4 ca cb cd ce cf cg cj ck cl cm (frontLimit 0) 0 0 r 0 := by
  intro r hr
  have h := E_eq_4_0 r
  have htau : (frontLimit 0 : ℝ) = 53/100 := by norm_num [frontLimit]
  have hden : (1 : ℝ) - frontLimit 0 ≠ 0 := by rw [htau]; norm_num
  have hx0 : 0 ≤ (r - (frontLimit 0))/(1 - (frontLimit 0)) := by
    apply div_nonneg (by linarith [hr.1]) (by rw [htau]; norm_num)
  have hx1 : (r - (frontLimit 0))/(1 - (frontLimit 0)) ≤ 1 := by
    rw [div_le_one (by rw [htau]; norm_num)]
    linarith [hr.2]
  have hcert := Z1_4_nonneg _ hx0 hx1
  have h2 : 0 ≤ Eexpr 4 ca cb cd ce cf cg cj ck cl cm (frontLimit 0) 0 0 r 0 - frontData 0 1 / 100000 := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma E_eq_4_1 (r : ℝ) :
    Eexpr 4 ca cb cd ce cf cg cj ck cl cm (frontLimit 1) alpha4_1 beta4_1 r 1
      - frontData 1 1 / 100000 = evalMonoZ 4 Z4_2c ((r - (frontLimit 1))/(1 - (frontLimit 1))) / (7838024209517441719435934421037440000000000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha4_1, beta4_1, alpha4_2, beta4_2]
  unfold Eexpr Rpoly Qfun c1f c2f c3f q8Ref evalMonoZ Z4_2c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit, frontData, Nat.choose]
  norm_num
  ring

lemma E_4_1 : ∀ r ∈ Set.Icc (frontLimit 1) 1,
    frontData 1 1 / 100000 ≤ Eexpr 4 ca cb cd ce cf cg cj ck cl cm (frontLimit 1) alpha4_1 beta4_1 r 1 := by
  intro r hr
  have h := E_eq_4_1 r
  have htau : (frontLimit 1 : ℝ) = 485/1000 := by norm_num [frontLimit]
  have hden : (1 : ℝ) - frontLimit 1 ≠ 0 := by rw [htau]; norm_num
  have hx0 : 0 ≤ (r - (frontLimit 1))/(1 - (frontLimit 1)) := by
    apply div_nonneg (by linarith [hr.1]) (by rw [htau]; norm_num)
  have hx1 : (r - (frontLimit 1))/(1 - (frontLimit 1)) ≤ 1 := by
    rw [div_le_one (by rw [htau]; norm_num)]
    linarith [hr.2]
  have hcert := Z2_4_nonneg _ hx0 hx1
  have h2 : 0 ≤ Eexpr 4 ca cb cd ce cf cg cj ck cl cm (frontLimit 1) alpha4_1 beta4_1 r 1 - frontData 1 1 / 100000 := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma E_eq_4_2 (r : ℝ) :
    Eexpr 4 ca cb cd ce cf cg cj ck cl cm (frontLimit 2) alpha4_2 beta4_2 r 2
      - frontData 2 1 / 100000 = evalMonoZ 4 Z4_3c ((r - (frontLimit 2))/(1 - (frontLimit 2))) / (7838024209517441719435934421037440000000000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha4_1, beta4_1, alpha4_2, beta4_2]
  unfold Eexpr Rpoly Qfun c1f c2f c3f q8Ref evalMonoZ Z4_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit, frontData, Nat.choose]
  norm_num
  ring

lemma E_4_2 : ∀ r ∈ Set.Icc (frontLimit 2) 1,
    frontData 2 1 / 100000 ≤ Eexpr 4 ca cb cd ce cf cg cj ck cl cm (frontLimit 2) alpha4_2 beta4_2 r 2 := by
  intro r hr
  have h := E_eq_4_2 r
  have htau : (frontLimit 2 : ℝ) = 465/1000 := by norm_num [frontLimit]
  have hden : (1 : ℝ) - frontLimit 2 ≠ 0 := by rw [htau]; norm_num
  have hx0 : 0 ≤ (r - (frontLimit 2))/(1 - (frontLimit 2)) := by
    apply div_nonneg (by linarith [hr.1]) (by rw [htau]; norm_num)
  have hx1 : (r - (frontLimit 2))/(1 - (frontLimit 2)) ≤ 1 := by
    rw [div_le_one (by rw [htau]; norm_num)]
    linarith [hr.2]
  have hcert := Z3_4_nonneg _ hx0 hx1
  have h2 : 0 ≤ Eexpr 4 ca cb cd ce cf cg cj ck cl cm (frontLimit 2) alpha4_2 beta4_2 r 2 - frontData 2 1 / 100000 := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

end Sphere.Proofs.M412Bridge4
end
