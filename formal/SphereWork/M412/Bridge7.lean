import SphereWork.M412.Reduction
import SphereWork.M412.Cert1D7
import SphereWork.M412.CertV7
import SphereWork.M412.CertVL27
import SphereWork.M412.CertVL37
import SphereWork.M412.CertVLL37

set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
open scoped BigOperators
open Sphere.Tasks Sphere.Proofs.M412Aux Sphere.Proofs.M412Cert Sphere.Work.M412
namespace Sphere.Proofs.M412Bridge7

def ca : ℝ := ((246855:ℝ)/10^7)
def cb : ℝ := ((5108233:ℝ)/10^7)
def cd : ℝ := ((12288448:ℝ)/10^7)
def ce : ℝ := ((7888430:ℝ)/10^7)
def cf : ℝ := ((287018:ℝ)/10^7)
def cg : ℝ := ((-642193:ℝ)/10^7)
def cj : ℝ := ((-4403808:ℝ)/10^7)
def ck : ℝ := ((-3995022:ℝ)/10^7)
def cl : ℝ := ((-308884:ℝ)/10^7)
def cm : ℝ := ((3971398:ℝ)/10^7)

lemma R_eq_7 (t : ℝ) :
    Rpoly 7 ca cb cd ce t = evalMonoZ 7 R7c ((t + 1)/2) / (9813185762300685000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm]
  unfold Rpoly evalMonoZ R7c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num
  ring

lemma V_eq_7 (t u : ℝ) :
    Vpoly 7 ca cb cd ce cf cg cj ck cl cm t u =
      evalMono2Z 7 V7c ((t + 1)/2) ((u + 1)/2) / (19626371524601370000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm]
  unfold Vpoly Rpoly Qfun evalMono2Z V7c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num
  ring

lemma R0_7 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ Rpoly 7 ca cb cd ce t := by
  intro t ht
  rw [R_eq_7 t]
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  exact div_nonneg (R_7_nonneg _ hx0 hx1) (by norm_num)

lemma V0_7 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    0 ≤ Vpoly 7 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  rw [V_eq_7 t u]
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  exact div_nonneg (V_7_nonneg _ _ hx0 hx1 hy0 hy1) (by norm_num)

lemma rpos_7 : 0 < cb / 2 + 3 * ce / 10 ∧ 0 < cd / 2 ∧ 0 < ce / 2 := by
  constructor <;> norm_num [cb, cd, ce] <;> norm_num

def alpha7_1 : ℝ := ((15388:ℝ)/100000)
def beta7_1 : ℝ := ((15355:ℝ)/10000)

lemma RL_eq_7_1 (t : ℝ) :
    Rpoly 7 ca cb cd ce t - Lfun (frontLimit 1) alpha7_1 beta7_1 t
      = evalMonoZ 7 RL7_2c ((t + 1)/2) / (19626371524601370000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha7_1, beta7_1]
  unfold Rpoly Lfun evalMonoZ RL7_2c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma RL_7_1 : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 1) alpha7_1 beta7_1 t ≤ Rpoly 7 ca cb cd ce t := by
  intro t ht
  have h := RL_eq_7_1 t
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hcert := RL2_7_nonneg _ hx0 hx1
  have h2 : 0 ≤ Rpoly 7 ca cb cd ce t - Lfun (frontLimit 1) alpha7_1 beta7_1 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma VL_eq_7_1 (t u : ℝ) :
    Vpoly 7 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 1) alpha7_1 beta7_1 t
      = evalMono2Z 7 VL7_2c ((t + 1)/2) ((u + 1)/2) / (19626371524601370000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha7_1, beta7_1]
  unfold Vpoly Rpoly Qfun Lfun evalMono2Z VL7_2c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma VL_7_1 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 1) alpha7_1 beta7_1 t ≤ Vpoly 7 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  have h := VL_eq_7_1 t u
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  have hcert := VL2_7_nonneg _ _ hx0 hx1 hy0 hy1
  have h2 : 0 ≤ Vpoly 7 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 1) alpha7_1 beta7_1 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma beta_nonneg_7_1 : 0 ≤ beta7_1 := by unfold beta7_1; norm_num

def alpha7_2 : ℝ := ((12516:ℝ)/100000)
def beta7_2 : ℝ := ((13367:ℝ)/10000)

lemma RL_eq_7_2 (t : ℝ) :
    Rpoly 7 ca cb cd ce t - Lfun (frontLimit 2) alpha7_2 beta7_2 t
      = evalMonoZ 7 RL7_3c ((t + 1)/2) / (19626371524601370000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha7_2, beta7_2]
  unfold Rpoly Lfun evalMonoZ RL7_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma RL_7_2 : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 2) alpha7_2 beta7_2 t ≤ Rpoly 7 ca cb cd ce t := by
  intro t ht
  have h := RL_eq_7_2 t
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hcert := RL3_7_nonneg _ hx0 hx1
  have h2 : 0 ≤ Rpoly 7 ca cb cd ce t - Lfun (frontLimit 2) alpha7_2 beta7_2 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma VL_eq_7_2 (t u : ℝ) :
    Vpoly 7 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha7_2 beta7_2 t
      = evalMono2Z 7 VL7_3c ((t + 1)/2) ((u + 1)/2) / (19626371524601370000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha7_2, beta7_2]
  unfold Vpoly Rpoly Qfun Lfun evalMono2Z VL7_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma VL_7_2 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 2) alpha7_2 beta7_2 t ≤ Vpoly 7 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  have h := VL_eq_7_2 t u
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  have hcert := VL3_7_nonneg _ _ hx0 hx1 hy0 hy1
  have h2 : 0 ≤ Vpoly 7 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha7_2 beta7_2 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma beta_nonneg_7_2 : 0 ≤ beta7_2 := by unfold beta7_2; norm_num

lemma VLL_eq_7 (t u : ℝ) :
    Vpoly 7 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha7_2 beta7_2 t
      - Lfun (frontLimit 2) alpha7_2 beta7_2 u
      = evalMono2Z 7 VLL7_3c ((t + 1)/2) ((u + 1)/2) / (19626371524601370000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha7_2, beta7_2]
  unfold Vpoly Rpoly Qfun Lfun evalMono2Z VLL7_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma VLL_7 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 2) alpha7_2 beta7_2 t + Lfun (frontLimit 2) alpha7_2 beta7_2 u ≤ Vpoly 7 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  have h := VLL_eq_7 t u
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  have hcert := VLL3_7_nonneg _ _ hx0 hx1 hy0 hy1
  have h2 : 0 ≤ Vpoly 7 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha7_2 beta7_2 t - Lfun (frontLimit 2) alpha7_2 beta7_2 u := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma E_eq_7_0 (r : ℝ) :
    Eexpr 7 ca cb cd ce cf cg cj ck cl cm (frontLimit 0) 0 0 r 0
      - frontData 0 4 / 100000 = evalMonoZ 7 Z7_1c ((r - (frontLimit 0))/(1 - (frontLimit 0))) / (6398062978181191885129631332274537229000000000000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm]
  unfold Eexpr Rpoly Qfun c1f c2f c3f q8Ref evalMonoZ Z7_1c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit, frontData, Nat.choose]
  norm_num
  ring

lemma E_7_0 : ∀ r ∈ Set.Icc (frontLimit 0) 1,
    frontData 0 4 / 100000 ≤ Eexpr 7 ca cb cd ce cf cg cj ck cl cm (frontLimit 0) 0 0 r 0 := by
  intro r hr
  have h := E_eq_7_0 r
  have htau : (frontLimit 0 : ℝ) = 53/100 := by norm_num [frontLimit]
  have hden : (1 : ℝ) - frontLimit 0 ≠ 0 := by rw [htau]; norm_num
  have hx0 : 0 ≤ (r - (frontLimit 0))/(1 - (frontLimit 0)) := by
    apply div_nonneg (by linarith [hr.1]) (by rw [htau]; norm_num)
  have hx1 : (r - (frontLimit 0))/(1 - (frontLimit 0)) ≤ 1 := by
    rw [div_le_one (by rw [htau]; norm_num)]
    linarith [hr.2]
  have hcert := Z1_7_nonneg _ hx0 hx1
  have h2 : 0 ≤ Eexpr 7 ca cb cd ce cf cg cj ck cl cm (frontLimit 0) 0 0 r 0 - frontData 0 4 / 100000 := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma E_eq_7_1 (r : ℝ) :
    Eexpr 7 ca cb cd ce cf cg cj ck cl cm (frontLimit 1) alpha7_1 beta7_1 r 1
      - frontData 1 4 / 100000 = evalMonoZ 7 Z7_2c ((r - (frontLimit 1))/(1 - (frontLimit 1))) / (25592251912724767540518525329098148916000000000000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha7_1, beta7_1, alpha7_2, beta7_2]
  unfold Eexpr Rpoly Qfun c1f c2f c3f q8Ref evalMonoZ Z7_2c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit, frontData, Nat.choose]
  norm_num
  ring

lemma E_7_1 : ∀ r ∈ Set.Icc (frontLimit 1) 1,
    frontData 1 4 / 100000 ≤ Eexpr 7 ca cb cd ce cf cg cj ck cl cm (frontLimit 1) alpha7_1 beta7_1 r 1 := by
  intro r hr
  have h := E_eq_7_1 r
  have htau : (frontLimit 1 : ℝ) = 485/1000 := by norm_num [frontLimit]
  have hden : (1 : ℝ) - frontLimit 1 ≠ 0 := by rw [htau]; norm_num
  have hx0 : 0 ≤ (r - (frontLimit 1))/(1 - (frontLimit 1)) := by
    apply div_nonneg (by linarith [hr.1]) (by rw [htau]; norm_num)
  have hx1 : (r - (frontLimit 1))/(1 - (frontLimit 1)) ≤ 1 := by
    rw [div_le_one (by rw [htau]; norm_num)]
    linarith [hr.2]
  have hcert := Z2_7_nonneg _ hx0 hx1
  have h2 : 0 ≤ Eexpr 7 ca cb cd ce cf cg cj ck cl cm (frontLimit 1) alpha7_1 beta7_1 r 1 - frontData 1 4 / 100000 := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma E_eq_7_2 (r : ℝ) :
    Eexpr 7 ca cb cd ce cf cg cj ck cl cm (frontLimit 2) alpha7_2 beta7_2 r 2
      - frontData 2 4 / 100000 = evalMonoZ 7 Z7_3c ((r - (frontLimit 2))/(1 - (frontLimit 2))) / (25592251912724767540518525329098148916000000000000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha7_1, beta7_1, alpha7_2, beta7_2]
  unfold Eexpr Rpoly Qfun c1f c2f c3f q8Ref evalMonoZ Z7_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit, frontData, Nat.choose]
  norm_num
  ring

lemma E_7_2 : ∀ r ∈ Set.Icc (frontLimit 2) 1,
    frontData 2 4 / 100000 ≤ Eexpr 7 ca cb cd ce cf cg cj ck cl cm (frontLimit 2) alpha7_2 beta7_2 r 2 := by
  intro r hr
  have h := E_eq_7_2 r
  have htau : (frontLimit 2 : ℝ) = 465/1000 := by norm_num [frontLimit]
  have hden : (1 : ℝ) - frontLimit 2 ≠ 0 := by rw [htau]; norm_num
  have hx0 : 0 ≤ (r - (frontLimit 2))/(1 - (frontLimit 2)) := by
    apply div_nonneg (by linarith [hr.1]) (by rw [htau]; norm_num)
  have hx1 : (r - (frontLimit 2))/(1 - (frontLimit 2)) ≤ 1 := by
    rw [div_le_one (by rw [htau]; norm_num)]
    linarith [hr.2]
  have hcert := Z3_7_nonneg _ hx0 hx1
  have h2 : 0 ≤ Eexpr 7 ca cb cd ce cf cg cj ck cl cm (frontLimit 2) alpha7_2 beta7_2 r 2 - frontData 2 4 / 100000 := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

end Sphere.Proofs.M412Bridge7
end
