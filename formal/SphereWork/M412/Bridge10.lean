import SphereWork.M412.Reduction
import SphereWork.M412.Cert1D10
import SphereWork.M412.CertV10
import SphereWork.M412.CertVL210
import SphereWork.M412.CertVL310
import SphereWork.M412.CertVLL310

set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
open scoped BigOperators
open Sphere.Tasks Sphere.Proofs.M412Aux Sphere.Proofs.M412Cert Sphere.Work.M412
namespace Sphere.Proofs.M412Bridge10

def ca : ℝ := ((-178670:ℝ)/10^7)
def cb : ℝ := ((3162250:ℝ)/10^7)
def cd : ℝ := ((9347124:ℝ)/10^7)
def ce : ℝ := ((6417810:ℝ)/10^7)
def cf : ℝ := ((255047:ℝ)/10^7)
def cg : ℝ := ((-518314:ℝ)/10^7)
def cj : ℝ := ((-3615490:ℝ)/10^7)
def ck : ℝ := ((-3258722:ℝ)/10^7)
def cl : ℝ := ((-9640:ℝ)/10^7)
def cm : ℝ := ((4574676:ℝ)/10^7)

lemma R_eq_10 (t : ℝ) :
    Rpoly 10 ca cb cd ce t = evalMonoZ 10 R10c ((t + 1)/2) / (35146680422983600480245000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm]
  unfold Rpoly evalMonoZ R10c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num
  ring

lemma V_eq_10 (t u : ℝ) :
    Vpoly 10 ca cb cd ce cf cg cj ck cl cm t u =
      evalMono2Z 10 V10c ((t + 1)/2) ((u + 1)/2) / (70293360845967200960490000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm]
  unfold Vpoly Rpoly Qfun evalMono2Z V10c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num
  ring

lemma R0_10 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ Rpoly 10 ca cb cd ce t := by
  intro t ht
  rw [R_eq_10 t]
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  exact div_nonneg (R_10_nonneg _ hx0 hx1) (by norm_num)

lemma V0_10 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    0 ≤ Vpoly 10 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  rw [V_eq_10 t u]
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  exact div_nonneg (V_10_nonneg _ _ hx0 hx1 hy0 hy1) (by norm_num)

lemma rpos_10 : 0 < cb / 2 + 3 * ce / 10 ∧ 0 < cd / 2 ∧ 0 < ce / 2 := by
  constructor <;> norm_num [cb, cd, ce] <;> norm_num

def alpha10_1 : ℝ := ((30289:ℝ)/100000)
def beta10_1 : ℝ := ((32618:ℝ)/10000)

lemma RL_eq_10_1 (t : ℝ) :
    Rpoly 10 ca cb cd ce t - Lfun (frontLimit 1) alpha10_1 beta10_1 t
      = evalMonoZ 10 RL10_2c ((t + 1)/2) / (17573340211491800240122500000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha10_1, beta10_1]
  unfold Rpoly Lfun evalMonoZ RL10_2c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma RL_10_1 : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 1) alpha10_1 beta10_1 t ≤ Rpoly 10 ca cb cd ce t := by
  intro t ht
  have h := RL_eq_10_1 t
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hcert := RL2_10_nonneg _ hx0 hx1
  have h2 : 0 ≤ Rpoly 10 ca cb cd ce t - Lfun (frontLimit 1) alpha10_1 beta10_1 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma VL_eq_10_1 (t u : ℝ) :
    Vpoly 10 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 1) alpha10_1 beta10_1 t
      = evalMono2Z 10 VL10_2c ((t + 1)/2) ((u + 1)/2) / (70293360845967200960490000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha10_1, beta10_1]
  unfold Vpoly Rpoly Qfun Lfun evalMono2Z VL10_2c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma VL_10_1 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 1) alpha10_1 beta10_1 t ≤ Vpoly 10 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  have h := VL_eq_10_1 t u
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  have hcert := VL2_10_nonneg _ _ hx0 hx1 hy0 hy1
  have h2 : 0 ≤ Vpoly 10 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 1) alpha10_1 beta10_1 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma beta_nonneg_10_1 : 0 ≤ beta10_1 := by unfold beta10_1; norm_num

def alpha10_2 : ℝ := ((24258:ℝ)/100000)
def beta10_2 : ℝ := ((27733:ℝ)/10000)

lemma RL_eq_10_2 (t : ℝ) :
    Rpoly 10 ca cb cd ce t - Lfun (frontLimit 2) alpha10_2 beta10_2 t
      = evalMonoZ 10 RL10_3c ((t + 1)/2) / (70293360845967200960490000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha10_2, beta10_2]
  unfold Rpoly Lfun evalMonoZ RL10_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma RL_10_2 : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 2) alpha10_2 beta10_2 t ≤ Rpoly 10 ca cb cd ce t := by
  intro t ht
  have h := RL_eq_10_2 t
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hcert := RL3_10_nonneg _ hx0 hx1
  have h2 : 0 ≤ Rpoly 10 ca cb cd ce t - Lfun (frontLimit 2) alpha10_2 beta10_2 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma VL_eq_10_2 (t u : ℝ) :
    Vpoly 10 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha10_2 beta10_2 t
      = evalMono2Z 10 VL10_3c ((t + 1)/2) ((u + 1)/2) / (35146680422983600480245000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha10_2, beta10_2]
  unfold Vpoly Rpoly Qfun Lfun evalMono2Z VL10_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma VL_10_2 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 2) alpha10_2 beta10_2 t ≤ Vpoly 10 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  have h := VL_eq_10_2 t u
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  have hcert := VL3_10_nonneg _ _ hx0 hx1 hy0 hy1
  have h2 : 0 ≤ Vpoly 10 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha10_2 beta10_2 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma beta_nonneg_10_2 : 0 ≤ beta10_2 := by unfold beta10_2; norm_num

lemma VLL_eq_10 (t u : ℝ) :
    Vpoly 10 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha10_2 beta10_2 t
      - Lfun (frontLimit 2) alpha10_2 beta10_2 u
      = evalMono2Z 10 VLL10_3c ((t + 1)/2) ((u + 1)/2) / (70293360845967200960490000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha10_2, beta10_2]
  unfold Vpoly Rpoly Qfun Lfun evalMono2Z VLL10_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma VLL_10 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 2) alpha10_2 beta10_2 t + Lfun (frontLimit 2) alpha10_2 beta10_2 u ≤ Vpoly 10 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  have h := VLL_eq_10 t u
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  have hcert := VLL3_10_nonneg _ _ hx0 hx1 hy0 hy1
  have h2 : 0 ≤ Vpoly 10 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha10_2 beta10_2 t - Lfun (frontLimit 2) alpha10_2 beta10_2 u := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma E_eq_10_0 (r : ℝ) :
    Eexpr 10 ca cb cd ce cf cg cj ck cl cm (frontLimit 0) 0 0 r 0
      - frontData 0 7 / 100000 = evalMonoZ 10 Z10_1c ((r - (frontLimit 0))/(1 - (frontLimit 0))) / (513283473667555319253709292575504906642939200000000000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm]
  unfold Eexpr Rpoly Qfun c1f c2f c3f q8Ref evalMonoZ Z10_1c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit, frontData, Nat.choose]
  norm_num
  ring

lemma E_10_0 : ∀ r ∈ Set.Icc (frontLimit 0) 1,
    frontData 0 7 / 100000 ≤ Eexpr 10 ca cb cd ce cf cg cj ck cl cm (frontLimit 0) 0 0 r 0 := by
  intro r hr
  have h := E_eq_10_0 r
  have htau : (frontLimit 0 : ℝ) = 53/100 := by norm_num [frontLimit]
  have hden : (1 : ℝ) - frontLimit 0 ≠ 0 := by rw [htau]; norm_num
  have hx0 : 0 ≤ (r - (frontLimit 0))/(1 - (frontLimit 0)) := by
    apply div_nonneg (by linarith [hr.1]) (by rw [htau]; norm_num)
  have hx1 : (r - (frontLimit 0))/(1 - (frontLimit 0)) ≤ 1 := by
    rw [div_le_one (by rw [htau]; norm_num)]
    linarith [hr.2]
  have hcert := Z1_10_nonneg _ hx0 hx1
  have h2 : 0 ≤ Eexpr 10 ca cb cd ce cf cg cj ck cl cm (frontLimit 0) 0 0 r 0 - frontData 0 7 / 100000 := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma E_eq_10_1 (r : ℝ) :
    Eexpr 10 ca cb cd ce cf cg cj ck cl cm (frontLimit 1) alpha10_1 beta10_1 r 1
      - frontData 1 7 / 100000 = evalMonoZ 10 Z10_2c ((r - (frontLimit 1))/(1 - (frontLimit 1))) / (4106267789340442554029674340604039253143513600000000000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha10_1, beta10_1, alpha10_2, beta10_2]
  unfold Eexpr Rpoly Qfun c1f c2f c3f q8Ref evalMonoZ Z10_2c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit, frontData, Nat.choose]
  norm_num
  ring

lemma E_10_1 : ∀ r ∈ Set.Icc (frontLimit 1) 1,
    frontData 1 7 / 100000 ≤ Eexpr 10 ca cb cd ce cf cg cj ck cl cm (frontLimit 1) alpha10_1 beta10_1 r 1 := by
  intro r hr
  have h := E_eq_10_1 r
  have htau : (frontLimit 1 : ℝ) = 485/1000 := by norm_num [frontLimit]
  have hden : (1 : ℝ) - frontLimit 1 ≠ 0 := by rw [htau]; norm_num
  have hx0 : 0 ≤ (r - (frontLimit 1))/(1 - (frontLimit 1)) := by
    apply div_nonneg (by linarith [hr.1]) (by rw [htau]; norm_num)
  have hx1 : (r - (frontLimit 1))/(1 - (frontLimit 1)) ≤ 1 := by
    rw [div_le_one (by rw [htau]; norm_num)]
    linarith [hr.2]
  have hcert := Z2_10_nonneg _ hx0 hx1
  have h2 : 0 ≤ Eexpr 10 ca cb cd ce cf cg cj ck cl cm (frontLimit 1) alpha10_1 beta10_1 r 1 - frontData 1 7 / 100000 := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma E_eq_10_2 (r : ℝ) :
    Eexpr 10 ca cb cd ce cf cg cj ck cl cm (frontLimit 2) alpha10_2 beta10_2 r 2
      - frontData 2 7 / 100000 = evalMonoZ 10 Z10_3c ((r - (frontLimit 2))/(1 - (frontLimit 2))) / (4106267789340442554029674340604039253143513600000000000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha10_1, beta10_1, alpha10_2, beta10_2]
  unfold Eexpr Rpoly Qfun c1f c2f c3f q8Ref evalMonoZ Z10_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit, frontData, Nat.choose]
  norm_num
  ring

lemma E_10_2 : ∀ r ∈ Set.Icc (frontLimit 2) 1,
    frontData 2 7 / 100000 ≤ Eexpr 10 ca cb cd ce cf cg cj ck cl cm (frontLimit 2) alpha10_2 beta10_2 r 2 := by
  intro r hr
  have h := E_eq_10_2 r
  have htau : (frontLimit 2 : ℝ) = 465/1000 := by norm_num [frontLimit]
  have hden : (1 : ℝ) - frontLimit 2 ≠ 0 := by rw [htau]; norm_num
  have hx0 : 0 ≤ (r - (frontLimit 2))/(1 - (frontLimit 2)) := by
    apply div_nonneg (by linarith [hr.1]) (by rw [htau]; norm_num)
  have hx1 : (r - (frontLimit 2))/(1 - (frontLimit 2)) ≤ 1 := by
    rw [div_le_one (by rw [htau]; norm_num)]
    linarith [hr.2]
  have hcert := Z3_10_nonneg _ hx0 hx1
  have h2 : 0 ≤ Eexpr 10 ca cb cd ce cf cg cj ck cl cm (frontLimit 2) alpha10_2 beta10_2 r 2 - frontData 2 7 / 100000 := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

end Sphere.Proofs.M412Bridge10
end
