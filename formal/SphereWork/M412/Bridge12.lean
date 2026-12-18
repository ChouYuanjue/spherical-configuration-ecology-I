import SphereWork.M412.Reduction
import SphereWork.M412.Cert1D12
import SphereWork.M412.CertV12
import SphereWork.M412.CertVL212
import SphereWork.M412.CertVL312
import SphereWork.M412.CertVLL312

set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
open scoped BigOperators
open Sphere.Tasks Sphere.Proofs.M412Aux Sphere.Proofs.M412Cert Sphere.Work.M412
namespace Sphere.Proofs.M412Bridge12

def ca : ℝ := ((-240772:ℝ)/10^7)
def cb : ℝ := ((2251062:ℝ)/10^7)
def cd : ℝ := ((7244956:ℝ)/10^7)
def ce : ℝ := ((5087655:ℝ)/10^7)
def cf : ℝ := ((212413:ℝ)/10^7)
def cg : ℝ := ((-420036:ℝ)/10^7)
def cj : ℝ := ((-2893028:ℝ)/10^7)
def ck : ℝ := ((-2582098:ℝ)/10^7)
def cl : ℝ := ((4796:ℝ)/10^7)
def cm : ℝ := ((3880370:ℝ)/10^7)

lemma R_eq_12 (t : ℝ) :
    Rpoly 12 ca cb cd ce t = evalMonoZ 12 R12c ((t + 1)/2) / (1645497284043246207284110410000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm]
  unfold Rpoly evalMonoZ R12c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num
  ring

lemma V_eq_12 (t u : ℝ) :
    Vpoly 12 ca cb cd ce cf cg cj ck cl cm t u =
      evalMono2Z 12 V12c ((t + 1)/2) ((u + 1)/2) / (1645497284043246207284110410000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm]
  unfold Vpoly Rpoly Qfun evalMono2Z V12c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num
  ring

lemma R0_12 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ Rpoly 12 ca cb cd ce t := by
  intro t ht
  rw [R_eq_12 t]
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  exact div_nonneg (R_12_nonneg _ hx0 hx1) (by norm_num)

lemma V0_12 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    0 ≤ Vpoly 12 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  rw [V_eq_12 t u]
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  exact div_nonneg (V_12_nonneg _ _ hx0 hx1 hy0 hy1) (by norm_num)

lemma rpos_12 : 0 < cb / 2 + 3 * ce / 10 ∧ 0 < cd / 2 ∧ 0 < ce / 2 := by
  constructor <;> norm_num [cb, cd, ce] <;> norm_num

def alpha12_1 : ℝ := ((37651:ℝ)/100000)
def beta12_1 : ℝ := ((43173:ℝ)/10000)

lemma RL_eq_12_1 (t : ℝ) :
    Rpoly 12 ca cb cd ce t - Lfun (frontLimit 1) alpha12_1 beta12_1 t
      = evalMonoZ 12 RL12_2c ((t + 1)/2) / (822748642021623103642055205000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha12_1, beta12_1]
  unfold Rpoly Lfun evalMonoZ RL12_2c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma RL_12_1 : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 1) alpha12_1 beta12_1 t ≤ Rpoly 12 ca cb cd ce t := by
  intro t ht
  have h := RL_eq_12_1 t
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hcert := RL2_12_nonneg _ hx0 hx1
  have h2 : 0 ≤ Rpoly 12 ca cb cd ce t - Lfun (frontLimit 1) alpha12_1 beta12_1 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma VL_eq_12_1 (t u : ℝ) :
    Vpoly 12 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 1) alpha12_1 beta12_1 t
      = evalMono2Z 12 VL12_2c ((t + 1)/2) ((u + 1)/2) / (411374321010811551821027602500000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha12_1, beta12_1]
  unfold Vpoly Rpoly Qfun Lfun evalMono2Z VL12_2c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma VL_12_1 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 1) alpha12_1 beta12_1 t ≤ Vpoly 12 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  have h := VL_eq_12_1 t u
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  have hcert := VL2_12_nonneg _ _ hx0 hx1 hy0 hy1
  have h2 : 0 ≤ Vpoly 12 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 1) alpha12_1 beta12_1 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma beta_nonneg_12_1 : 0 ≤ beta12_1 := by unfold beta12_1; norm_num

def alpha12_2 : ℝ := ((29757:ℝ)/100000)
def beta12_2 : ℝ := ((35923:ℝ)/10000)

lemma RL_eq_12_2 (t : ℝ) :
    Rpoly 12 ca cb cd ce t - Lfun (frontLimit 2) alpha12_2 beta12_2 t
      = evalMonoZ 12 RL12_3c ((t + 1)/2) / (822748642021623103642055205000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha12_2, beta12_2]
  unfold Rpoly Lfun evalMonoZ RL12_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma RL_12_2 : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 2) alpha12_2 beta12_2 t ≤ Rpoly 12 ca cb cd ce t := by
  intro t ht
  have h := RL_eq_12_2 t
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hcert := RL3_12_nonneg _ hx0 hx1
  have h2 : 0 ≤ Rpoly 12 ca cb cd ce t - Lfun (frontLimit 2) alpha12_2 beta12_2 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma VL_eq_12_2 (t u : ℝ) :
    Vpoly 12 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha12_2 beta12_2 t
      = evalMono2Z 12 VL12_3c ((t + 1)/2) ((u + 1)/2) / (822748642021623103642055205000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha12_2, beta12_2]
  unfold Vpoly Rpoly Qfun Lfun evalMono2Z VL12_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma VL_12_2 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 2) alpha12_2 beta12_2 t ≤ Vpoly 12 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  have h := VL_eq_12_2 t u
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  have hcert := VL3_12_nonneg _ _ hx0 hx1 hy0 hy1
  have h2 : 0 ≤ Vpoly 12 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha12_2 beta12_2 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma beta_nonneg_12_2 : 0 ≤ beta12_2 := by unfold beta12_2; norm_num

lemma VLL_eq_12 (t u : ℝ) :
    Vpoly 12 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha12_2 beta12_2 t
      - Lfun (frontLimit 2) alpha12_2 beta12_2 u
      = evalMono2Z 12 VLL12_3c ((t + 1)/2) ((u + 1)/2) / (1645497284043246207284110410000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha12_2, beta12_2]
  unfold Vpoly Rpoly Qfun Lfun evalMono2Z VLL12_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma VLL_12 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 2) alpha12_2 beta12_2 t + Lfun (frontLimit 2) alpha12_2 beta12_2 u ≤ Vpoly 12 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  have h := VLL_eq_12 t u
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  have hcert := VLL3_12_nonneg _ _ hx0 hx1 hy0 hy1
  have h2 : 0 ≤ Vpoly 12 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha12_2 beta12_2 t - Lfun (frontLimit 2) alpha12_2 beta12_2 u := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma E_eq_12_0 (r : ℝ) :
    Eexpr 12 ca cb cd ce cf cg cj ck cl cm (frontLimit 0) 0 0 r 0
      - frontData 0 9 / 100000 = evalMonoZ 12 Z12_1c ((r - (frontLimit 0))/(1 - (frontLimit 0))) / (659547230146911983963254048725457006843615717024687500000000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm]
  unfold Eexpr Rpoly Qfun c1f c2f c3f q8Ref evalMonoZ Z12_1c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit, frontData, Nat.choose]
  norm_num
  ring

lemma E_12_0 : ∀ r ∈ Set.Icc (frontLimit 0) 1,
    frontData 0 9 / 100000 ≤ Eexpr 12 ca cb cd ce cf cg cj ck cl cm (frontLimit 0) 0 0 r 0 := by
  intro r hr
  have h := E_eq_12_0 r
  have htau : (frontLimit 0 : ℝ) = 53/100 := by norm_num [frontLimit]
  have hden : (1 : ℝ) - frontLimit 0 ≠ 0 := by rw [htau]; norm_num
  have hx0 : 0 ≤ (r - (frontLimit 0))/(1 - (frontLimit 0)) := by
    apply div_nonneg (by linarith [hr.1]) (by rw [htau]; norm_num)
  have hx1 : (r - (frontLimit 0))/(1 - (frontLimit 0)) ≤ 1 := by
    rw [div_le_one (by rw [htau]; norm_num)]
    linarith [hr.2]
  have hcert := Z1_12_nonneg _ hx0 hx1
  have h2 : 0 ≤ Eexpr 12 ca cb cd ce cf cg cj ck cl cm (frontLimit 0) 0 0 r 0 - frontData 0 9 / 100000 := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma E_eq_12_1 (r : ℝ) :
    Eexpr 12 ca cb cd ce cf cg cj ck cl cm (frontLimit 1) alpha12_1 beta12_1 r 1
      - frontData 1 9 / 100000 = evalMonoZ 12 Z12_2c ((r - (frontLimit 1))/(1 - (frontLimit 1))) / (5276377841175295871706032389803656054748925736197500000000000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha12_1, beta12_1, alpha12_2, beta12_2]
  unfold Eexpr Rpoly Qfun c1f c2f c3f q8Ref evalMonoZ Z12_2c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit, frontData, Nat.choose]
  norm_num
  ring

lemma E_12_1 : ∀ r ∈ Set.Icc (frontLimit 1) 1,
    frontData 1 9 / 100000 ≤ Eexpr 12 ca cb cd ce cf cg cj ck cl cm (frontLimit 1) alpha12_1 beta12_1 r 1 := by
  intro r hr
  have h := E_eq_12_1 r
  have htau : (frontLimit 1 : ℝ) = 485/1000 := by norm_num [frontLimit]
  have hden : (1 : ℝ) - frontLimit 1 ≠ 0 := by rw [htau]; norm_num
  have hx0 : 0 ≤ (r - (frontLimit 1))/(1 - (frontLimit 1)) := by
    apply div_nonneg (by linarith [hr.1]) (by rw [htau]; norm_num)
  have hx1 : (r - (frontLimit 1))/(1 - (frontLimit 1)) ≤ 1 := by
    rw [div_le_one (by rw [htau]; norm_num)]
    linarith [hr.2]
  have hcert := Z2_12_nonneg _ hx0 hx1
  have h2 : 0 ≤ Eexpr 12 ca cb cd ce cf cg cj ck cl cm (frontLimit 1) alpha12_1 beta12_1 r 1 - frontData 1 9 / 100000 := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma E_eq_12_2 (r : ℝ) :
    Eexpr 12 ca cb cd ce cf cg cj ck cl cm (frontLimit 2) alpha12_2 beta12_2 r 2
      - frontData 2 9 / 100000 = evalMonoZ 12 Z12_3c ((r - (frontLimit 2))/(1 - (frontLimit 2))) / (5276377841175295871706032389803656054748925736197500000000000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha12_1, beta12_1, alpha12_2, beta12_2]
  unfold Eexpr Rpoly Qfun c1f c2f c3f q8Ref evalMonoZ Z12_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit, frontData, Nat.choose]
  norm_num
  ring

lemma E_12_2 : ∀ r ∈ Set.Icc (frontLimit 2) 1,
    frontData 2 9 / 100000 ≤ Eexpr 12 ca cb cd ce cf cg cj ck cl cm (frontLimit 2) alpha12_2 beta12_2 r 2 := by
  intro r hr
  have h := E_eq_12_2 r
  have htau : (frontLimit 2 : ℝ) = 465/1000 := by norm_num [frontLimit]
  have hden : (1 : ℝ) - frontLimit 2 ≠ 0 := by rw [htau]; norm_num
  have hx0 : 0 ≤ (r - (frontLimit 2))/(1 - (frontLimit 2)) := by
    apply div_nonneg (by linarith [hr.1]) (by rw [htau]; norm_num)
  have hx1 : (r - (frontLimit 2))/(1 - (frontLimit 2)) ≤ 1 := by
    rw [div_le_one (by rw [htau]; norm_num)]
    linarith [hr.2]
  have hcert := Z3_12_nonneg _ hx0 hx1
  have h2 : 0 ≤ Eexpr 12 ca cb cd ce cf cg cj ck cl cm (frontLimit 2) alpha12_2 beta12_2 r 2 - frontData 2 9 / 100000 := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

end Sphere.Proofs.M412Bridge12
end
