import SphereWork.M412.Reduction
import SphereWork.M412.Cert1D5
import SphereWork.M412.CertV5
import SphereWork.M412.CertVL25
import SphereWork.M412.CertVL35
import SphereWork.M412.CertVLL35

set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
open scoped BigOperators
open Sphere.Tasks Sphere.Proofs.M412Aux Sphere.Proofs.M412Cert Sphere.Work.M412
namespace Sphere.Proofs.M412Bridge5

def ca : ℝ := ((1058869:ℝ)/10^7)
def cb : ℝ := ((6758881:ℝ)/10^7)
def cd : ℝ := ((12442850:ℝ)/10^7)
def ce : ℝ := ((7081914:ℝ)/10^7)
def cf : ℝ := ((203703:ℝ)/10^7)
def cg : ℝ := ((-535849:ℝ)/10^7)
def cj : ℝ := ((-3750913:ℝ)/10^7)
def ck : ℝ := ((-3485094:ℝ)/10^7)
def cl : ℝ := ((-582065:ℝ)/10^7)
def cm : ℝ := ((1170213:ℝ)/10^7)

lemma R_eq_5 (t : ℝ) :
    Rpoly 5 ca cb cd ce t = evalMonoZ 5 R5c ((t + 1)/2) / (419205679965000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm]
  unfold Rpoly evalMonoZ R5c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num
  ring

lemma V_eq_5 (t u : ℝ) :
    Vpoly 5 ca cb cd ce cf cg cj ck cl cm t u =
      evalMono2Z 5 V5c ((t + 1)/2) ((u + 1)/2) / (838411359930000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm]
  unfold Vpoly Rpoly Qfun evalMono2Z V5c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num
  ring

lemma R0_5 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ Rpoly 5 ca cb cd ce t := by
  intro t ht
  rw [R_eq_5 t]
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  exact div_nonneg (R_5_nonneg _ hx0 hx1) (by norm_num)

lemma V0_5 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    0 ≤ Vpoly 5 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  rw [V_eq_5 t u]
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  exact div_nonneg (V_5_nonneg _ _ hx0 hx1 hy0 hy1) (by norm_num)

lemma rpos_5 : 0 < cb / 2 + 3 * ce / 10 ∧ 0 < cd / 2 ∧ 0 < ce / 2 := by
  constructor <;> norm_num [cb, cd, ce] <;> norm_num

def alpha5_1 : ℝ := ((5408:ℝ)/100000)
def beta5_1 : ℝ := ((5177:ℝ)/10000)

lemma RL_eq_5_1 (t : ℝ) :
    Rpoly 5 ca cb cd ce t - Lfun (frontLimit 1) alpha5_1 beta5_1 t
      = evalMonoZ 5 RL5_2c ((t + 1)/2) / (838411359930000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha5_1, beta5_1]
  unfold Rpoly Lfun evalMonoZ RL5_2c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma RL_5_1 : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 1) alpha5_1 beta5_1 t ≤ Rpoly 5 ca cb cd ce t := by
  intro t ht
  have h := RL_eq_5_1 t
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hcert := RL2_5_nonneg _ hx0 hx1
  have h2 : 0 ≤ Rpoly 5 ca cb cd ce t - Lfun (frontLimit 1) alpha5_1 beta5_1 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma VL_eq_5_1 (t u : ℝ) :
    Vpoly 5 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 1) alpha5_1 beta5_1 t
      = evalMono2Z 5 VL5_2c ((t + 1)/2) ((u + 1)/2) / (838411359930000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha5_1, beta5_1]
  unfold Vpoly Rpoly Qfun Lfun evalMono2Z VL5_2c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma VL_5_1 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 1) alpha5_1 beta5_1 t ≤ Vpoly 5 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  have h := VL_eq_5_1 t u
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  have hcert := VL2_5_nonneg _ _ hx0 hx1 hy0 hy1
  have h2 : 0 ≤ Vpoly 5 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 1) alpha5_1 beta5_1 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma beta_nonneg_5_1 : 0 ≤ beta5_1 := by unfold beta5_1; norm_num

def alpha5_2 : ℝ := ((4437:ℝ)/100000)
def beta5_2 : ℝ := ((4553:ℝ)/10000)

lemma RL_eq_5_2 (t : ℝ) :
    Rpoly 5 ca cb cd ce t - Lfun (frontLimit 2) alpha5_2 beta5_2 t
      = evalMonoZ 5 RL5_3c ((t + 1)/2) / (838411359930000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha5_2, beta5_2]
  unfold Rpoly Lfun evalMonoZ RL5_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma RL_5_2 : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 2) alpha5_2 beta5_2 t ≤ Rpoly 5 ca cb cd ce t := by
  intro t ht
  have h := RL_eq_5_2 t
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hcert := RL3_5_nonneg _ hx0 hx1
  have h2 : 0 ≤ Rpoly 5 ca cb cd ce t - Lfun (frontLimit 2) alpha5_2 beta5_2 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma VL_eq_5_2 (t u : ℝ) :
    Vpoly 5 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha5_2 beta5_2 t
      = evalMono2Z 5 VL5_3c ((t + 1)/2) ((u + 1)/2) / (838411359930000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha5_2, beta5_2]
  unfold Vpoly Rpoly Qfun Lfun evalMono2Z VL5_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma VL_5_2 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 2) alpha5_2 beta5_2 t ≤ Vpoly 5 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  have h := VL_eq_5_2 t u
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  have hcert := VL3_5_nonneg _ _ hx0 hx1 hy0 hy1
  have h2 : 0 ≤ Vpoly 5 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha5_2 beta5_2 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma beta_nonneg_5_2 : 0 ≤ beta5_2 := by unfold beta5_2; norm_num

lemma VLL_eq_5 (t u : ℝ) :
    Vpoly 5 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha5_2 beta5_2 t
      - Lfun (frontLimit 2) alpha5_2 beta5_2 u
      = evalMono2Z 5 VLL5_3c ((t + 1)/2) ((u + 1)/2) / (838411359930000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha5_2, beta5_2]
  unfold Vpoly Rpoly Qfun Lfun evalMono2Z VLL5_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma VLL_5 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 2) alpha5_2 beta5_2 t + Lfun (frontLimit 2) alpha5_2 beta5_2 u ≤ Vpoly 5 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  have h := VLL_eq_5 t u
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  have hcert := VLL3_5_nonneg _ _ hx0 hx1 hy0 hy1
  have h2 : 0 ≤ Vpoly 5 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha5_2 beta5_2 t - Lfun (frontLimit 2) alpha5_2 beta5_2 u := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma E_eq_5_0 (r : ℝ) :
    Eexpr 5 ca cb cd ce cf cg cj ck cl cm (frontLimit 0) 0 0 r 0
      - frontData 0 2 / 100000 = evalMonoZ 5 Z5_1c ((r - (frontLimit 0))/(1 - (frontLimit 0))) / (7528599854497682859801880412457120000000000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm]
  unfold Eexpr Rpoly Qfun c1f c2f c3f q8Ref evalMonoZ Z5_1c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit, frontData, Nat.choose]
  norm_num
  ring

lemma E_5_0 : ∀ r ∈ Set.Icc (frontLimit 0) 1,
    frontData 0 2 / 100000 ≤ Eexpr 5 ca cb cd ce cf cg cj ck cl cm (frontLimit 0) 0 0 r 0 := by
  intro r hr
  have h := E_eq_5_0 r
  have htau : (frontLimit 0 : ℝ) = 53/100 := by norm_num [frontLimit]
  have hden : (1 : ℝ) - frontLimit 0 ≠ 0 := by rw [htau]; norm_num
  have hx0 : 0 ≤ (r - (frontLimit 0))/(1 - (frontLimit 0)) := by
    apply div_nonneg (by linarith [hr.1]) (by rw [htau]; norm_num)
  have hx1 : (r - (frontLimit 0))/(1 - (frontLimit 0)) ≤ 1 := by
    rw [div_le_one (by rw [htau]; norm_num)]
    linarith [hr.2]
  have hcert := Z1_5_nonneg _ hx0 hx1
  have h2 : 0 ≤ Eexpr 5 ca cb cd ce cf cg cj ck cl cm (frontLimit 0) 0 0 r 0 - frontData 0 2 / 100000 := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma E_eq_5_1 (r : ℝ) :
    Eexpr 5 ca cb cd ce cf cg cj ck cl cm (frontLimit 1) alpha5_1 beta5_1 r 1
      - frontData 1 2 / 100000 = evalMonoZ 5 Z5_2c ((r - (frontLimit 1))/(1 - (frontLimit 1))) / (60228798835981462878415043299656960000000000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha5_1, beta5_1, alpha5_2, beta5_2]
  unfold Eexpr Rpoly Qfun c1f c2f c3f q8Ref evalMonoZ Z5_2c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit, frontData, Nat.choose]
  norm_num
  ring

lemma E_5_1 : ∀ r ∈ Set.Icc (frontLimit 1) 1,
    frontData 1 2 / 100000 ≤ Eexpr 5 ca cb cd ce cf cg cj ck cl cm (frontLimit 1) alpha5_1 beta5_1 r 1 := by
  intro r hr
  have h := E_eq_5_1 r
  have htau : (frontLimit 1 : ℝ) = 485/1000 := by norm_num [frontLimit]
  have hden : (1 : ℝ) - frontLimit 1 ≠ 0 := by rw [htau]; norm_num
  have hx0 : 0 ≤ (r - (frontLimit 1))/(1 - (frontLimit 1)) := by
    apply div_nonneg (by linarith [hr.1]) (by rw [htau]; norm_num)
  have hx1 : (r - (frontLimit 1))/(1 - (frontLimit 1)) ≤ 1 := by
    rw [div_le_one (by rw [htau]; norm_num)]
    linarith [hr.2]
  have hcert := Z2_5_nonneg _ hx0 hx1
  have h2 : 0 ≤ Eexpr 5 ca cb cd ce cf cg cj ck cl cm (frontLimit 1) alpha5_1 beta5_1 r 1 - frontData 1 2 / 100000 := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma E_eq_5_2 (r : ℝ) :
    Eexpr 5 ca cb cd ce cf cg cj ck cl cm (frontLimit 2) alpha5_2 beta5_2 r 2
      - frontData 2 2 / 100000 = evalMonoZ 5 Z5_3c ((r - (frontLimit 2))/(1 - (frontLimit 2))) / (60228798835981462878415043299656960000000000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha5_1, beta5_1, alpha5_2, beta5_2]
  unfold Eexpr Rpoly Qfun c1f c2f c3f q8Ref evalMonoZ Z5_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit, frontData, Nat.choose]
  norm_num
  ring

lemma E_5_2 : ∀ r ∈ Set.Icc (frontLimit 2) 1,
    frontData 2 2 / 100000 ≤ Eexpr 5 ca cb cd ce cf cg cj ck cl cm (frontLimit 2) alpha5_2 beta5_2 r 2 := by
  intro r hr
  have h := E_eq_5_2 r
  have htau : (frontLimit 2 : ℝ) = 465/1000 := by norm_num [frontLimit]
  have hden : (1 : ℝ) - frontLimit 2 ≠ 0 := by rw [htau]; norm_num
  have hx0 : 0 ≤ (r - (frontLimit 2))/(1 - (frontLimit 2)) := by
    apply div_nonneg (by linarith [hr.1]) (by rw [htau]; norm_num)
  have hx1 : (r - (frontLimit 2))/(1 - (frontLimit 2)) ≤ 1 := by
    rw [div_le_one (by rw [htau]; norm_num)]
    linarith [hr.2]
  have hcert := Z3_5_nonneg _ hx0 hx1
  have h2 : 0 ≤ Eexpr 5 ca cb cd ce cf cg cj ck cl cm (frontLimit 2) alpha5_2 beta5_2 r 2 - frontData 2 2 / 100000 := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

end Sphere.Proofs.M412Bridge5
end
