import SphereWork.M412.Reduction
import SphereWork.M412.Cert1D15
import SphereWork.M412.CertV15
import SphereWork.M412.CertVL215
import SphereWork.M412.CertVL315
import SphereWork.M412.CertVLL315

set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
open scoped BigOperators
open Sphere.Tasks Sphere.Proofs.M412Aux Sphere.Proofs.M412Cert Sphere.Work.M412
namespace Sphere.Proofs.M412Bridge15

def ca : ℝ := ((-209977:ℝ)/10^7)
def cb : ℝ := ((1305525:ℝ)/10^7)
def cd : ℝ := ((4570479:ℝ)/10^7)
def ce : ℝ := ((3275448:ℝ)/10^7)
def cf : ℝ := ((138970:ℝ)/10^7)
def cg : ℝ := ((-267083:ℝ)/10^7)
def cj : ℝ := ((-1859073:ℝ)/10^7)
def ck : ℝ := ((-1658933:ℝ)/10^7)
def cl : ℝ := ((57811:ℝ)/10^7)
def cm : ℝ := ((2751023:ℝ)/10^7)

lemma R_eq_15 (t : ℝ) :
    Rpoly 15 ca cb cd ce t = evalMonoZ 15 R15c ((t + 1)/2) / (5893475226091757621346002309916570000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm]
  unfold Rpoly evalMonoZ R15c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num
  ring

lemma V_eq_15 (t u : ℝ) :
    Vpoly 15 ca cb cd ce cf cg cj ck cl cm t u =
      evalMono2Z 15 V15c ((t + 1)/2) ((u + 1)/2) / (5893475226091757621346002309916570000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm]
  unfold Vpoly Rpoly Qfun evalMono2Z V15c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num
  ring

lemma R0_15 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ Rpoly 15 ca cb cd ce t := by
  intro t ht
  rw [R_eq_15 t]
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  exact div_nonneg (R_15_nonneg _ hx0 hx1) (by norm_num)

lemma V0_15 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    0 ≤ Vpoly 15 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  rw [V_eq_15 t u]
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  exact div_nonneg (V_15_nonneg _ _ hx0 hx1 hy0 hy1) (by norm_num)

lemma rpos_15 : 0 < cb / 2 + 3 * ce / 10 ∧ 0 < cd / 2 ∧ 0 < ce / 2 := by
  constructor <;> norm_num [cb, cd, ce] <;> norm_num

def alpha15_1 : ℝ := ((44495:ℝ)/100000)
def beta15_1 : ℝ := ((56351:ℝ)/10000)

lemma RL_eq_15_1 (t : ℝ) :
    Rpoly 15 ca cb cd ce t - Lfun (frontLimit 1) alpha15_1 beta15_1 t
      = evalMonoZ 15 RL15_2c ((t + 1)/2) / (2946737613045878810673001154958285000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha15_1, beta15_1]
  unfold Rpoly Lfun evalMonoZ RL15_2c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma RL_15_1 : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 1) alpha15_1 beta15_1 t ≤ Rpoly 15 ca cb cd ce t := by
  intro t ht
  have h := RL_eq_15_1 t
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hcert := RL2_15_nonneg _ hx0 hx1
  have h2 : 0 ≤ Rpoly 15 ca cb cd ce t - Lfun (frontLimit 1) alpha15_1 beta15_1 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma VL_eq_15_1 (t u : ℝ) :
    Vpoly 15 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 1) alpha15_1 beta15_1 t
      = evalMono2Z 15 VL15_2c ((t + 1)/2) ((u + 1)/2) / (2946737613045878810673001154958285000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha15_1, beta15_1]
  unfold Vpoly Rpoly Qfun Lfun evalMono2Z VL15_2c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma VL_15_1 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 1) alpha15_1 beta15_1 t ≤ Vpoly 15 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  have h := VL_eq_15_1 t u
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  have hcert := VL2_15_nonneg _ _ hx0 hx1 hy0 hy1
  have h2 : 0 ≤ Vpoly 15 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 1) alpha15_1 beta15_1 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma beta_nonneg_15_1 : 0 ≤ beta15_1 := by unfold beta15_1; norm_num

def alpha15_2 : ℝ := ((34374:ℝ)/100000)
def beta15_2 : ℝ := ((45382:ℝ)/10000)

lemma RL_eq_15_2 (t : ℝ) :
    Rpoly 15 ca cb cd ce t - Lfun (frontLimit 2) alpha15_2 beta15_2 t
      = evalMonoZ 15 RL15_3c ((t + 1)/2) / (5893475226091757621346002309916570000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha15_2, beta15_2]
  unfold Rpoly Lfun evalMonoZ RL15_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma RL_15_2 : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 2) alpha15_2 beta15_2 t ≤ Rpoly 15 ca cb cd ce t := by
  intro t ht
  have h := RL_eq_15_2 t
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hcert := RL3_15_nonneg _ hx0 hx1
  have h2 : 0 ≤ Rpoly 15 ca cb cd ce t - Lfun (frontLimit 2) alpha15_2 beta15_2 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma VL_eq_15_2 (t u : ℝ) :
    Vpoly 15 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha15_2 beta15_2 t
      = evalMono2Z 15 VL15_3c ((t + 1)/2) ((u + 1)/2) / (5893475226091757621346002309916570000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha15_2, beta15_2]
  unfold Vpoly Rpoly Qfun Lfun evalMono2Z VL15_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma VL_15_2 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 2) alpha15_2 beta15_2 t ≤ Vpoly 15 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  have h := VL_eq_15_2 t u
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  have hcert := VL3_15_nonneg _ _ hx0 hx1 hy0 hy1
  have h2 : 0 ≤ Vpoly 15 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha15_2 beta15_2 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma beta_nonneg_15_2 : 0 ≤ beta15_2 := by unfold beta15_2; norm_num

lemma VLL_eq_15 (t u : ℝ) :
    Vpoly 15 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha15_2 beta15_2 t
      - Lfun (frontLimit 2) alpha15_2 beta15_2 u
      = evalMono2Z 15 VLL15_3c ((t + 1)/2) ((u + 1)/2) / (5893475226091757621346002309916570000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha15_2, beta15_2]
  unfold Vpoly Rpoly Qfun Lfun evalMono2Z VLL15_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma VLL_15 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 2) alpha15_2 beta15_2 t + Lfun (frontLimit 2) alpha15_2 beta15_2 u ≤ Vpoly 15 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  have h := VLL_eq_15 t u
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  have hcert := VLL3_15_nonneg _ _ hx0 hx1 hy0 hy1
  have h2 : 0 ≤ Vpoly 15 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha15_2 beta15_2 t - Lfun (frontLimit 2) alpha15_2 beta15_2 u := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma E_eq_15_0 (r : ℝ) :
    Eexpr 15 ca cb cd ce cf cg cj ck cl cm (frontLimit 0) 0 0 r 0
      - frontData 0 12 / 100000 = evalMonoZ 15 Z15_1c ((r - (frontLimit 0))/(1 - (frontLimit 0))) / (170400004631249178149179222193534685504086266036676951141280000000000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm]
  unfold Eexpr Rpoly Qfun c1f c2f c3f q8Ref evalMonoZ Z15_1c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit, frontData, Nat.choose]
  norm_num
  ring

lemma E_15_0 : ∀ r ∈ Set.Icc (frontLimit 0) 1,
    frontData 0 12 / 100000 ≤ Eexpr 15 ca cb cd ce cf cg cj ck cl cm (frontLimit 0) 0 0 r 0 := by
  intro r hr
  have h := E_eq_15_0 r
  have htau : (frontLimit 0 : ℝ) = 53/100 := by norm_num [frontLimit]
  have hden : (1 : ℝ) - frontLimit 0 ≠ 0 := by rw [htau]; norm_num
  have hx0 : 0 ≤ (r - (frontLimit 0))/(1 - (frontLimit 0)) := by
    apply div_nonneg (by linarith [hr.1]) (by rw [htau]; norm_num)
  have hx1 : (r - (frontLimit 0))/(1 - (frontLimit 0)) ≤ 1 := by
    rw [div_le_one (by rw [htau]; norm_num)]
    linarith [hr.2]
  have hcert := Z1_15_nonneg _ hx0 hx1
  have h2 : 0 ≤ Eexpr 15 ca cb cd ce cf cg cj ck cl cm (frontLimit 0) 0 0 r 0 - frontData 0 12 / 100000 := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma E_eq_15_1 (r : ℝ) :
    Eexpr 15 ca cb cd ce cf cg cj ck cl cm (frontLimit 1) alpha15_1 beta15_1 r 1
      - frontData 1 12 / 100000 = evalMonoZ 15 Z15_2c ((r - (frontLimit 1))/(1 - (frontLimit 1))) / (1363200037049993425193433777548277484032690128293415609130240000000000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha15_1, beta15_1, alpha15_2, beta15_2]
  unfold Eexpr Rpoly Qfun c1f c2f c3f q8Ref evalMonoZ Z15_2c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit, frontData, Nat.choose]
  norm_num
  ring

lemma E_15_1 : ∀ r ∈ Set.Icc (frontLimit 1) 1,
    frontData 1 12 / 100000 ≤ Eexpr 15 ca cb cd ce cf cg cj ck cl cm (frontLimit 1) alpha15_1 beta15_1 r 1 := by
  intro r hr
  have h := E_eq_15_1 r
  have htau : (frontLimit 1 : ℝ) = 485/1000 := by norm_num [frontLimit]
  have hden : (1 : ℝ) - frontLimit 1 ≠ 0 := by rw [htau]; norm_num
  have hx0 : 0 ≤ (r - (frontLimit 1))/(1 - (frontLimit 1)) := by
    apply div_nonneg (by linarith [hr.1]) (by rw [htau]; norm_num)
  have hx1 : (r - (frontLimit 1))/(1 - (frontLimit 1)) ≤ 1 := by
    rw [div_le_one (by rw [htau]; norm_num)]
    linarith [hr.2]
  have hcert := Z2_15_nonneg _ hx0 hx1
  have h2 : 0 ≤ Eexpr 15 ca cb cd ce cf cg cj ck cl cm (frontLimit 1) alpha15_1 beta15_1 r 1 - frontData 1 12 / 100000 := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma E_eq_15_2 (r : ℝ) :
    Eexpr 15 ca cb cd ce cf cg cj ck cl cm (frontLimit 2) alpha15_2 beta15_2 r 2
      - frontData 2 12 / 100000 = evalMonoZ 15 Z15_3c ((r - (frontLimit 2))/(1 - (frontLimit 2))) / (1363200037049993425193433777548277484032690128293415609130240000000000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha15_1, beta15_1, alpha15_2, beta15_2]
  unfold Eexpr Rpoly Qfun c1f c2f c3f q8Ref evalMonoZ Z15_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit, frontData, Nat.choose]
  norm_num
  ring

lemma E_15_2 : ∀ r ∈ Set.Icc (frontLimit 2) 1,
    frontData 2 12 / 100000 ≤ Eexpr 15 ca cb cd ce cf cg cj ck cl cm (frontLimit 2) alpha15_2 beta15_2 r 2 := by
  intro r hr
  have h := E_eq_15_2 r
  have htau : (frontLimit 2 : ℝ) = 465/1000 := by norm_num [frontLimit]
  have hden : (1 : ℝ) - frontLimit 2 ≠ 0 := by rw [htau]; norm_num
  have hx0 : 0 ≤ (r - (frontLimit 2))/(1 - (frontLimit 2)) := by
    apply div_nonneg (by linarith [hr.1]) (by rw [htau]; norm_num)
  have hx1 : (r - (frontLimit 2))/(1 - (frontLimit 2)) ≤ 1 := by
    rw [div_le_one (by rw [htau]; norm_num)]
    linarith [hr.2]
  have hcert := Z3_15_nonneg _ hx0 hx1
  have h2 : 0 ≤ Eexpr 15 ca cb cd ce cf cg cj ck cl cm (frontLimit 2) alpha15_2 beta15_2 r 2 - frontData 2 12 / 100000 := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

end Sphere.Proofs.M412Bridge15
end
