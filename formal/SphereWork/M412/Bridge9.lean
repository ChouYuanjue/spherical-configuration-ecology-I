import SphereWork.M412.Reduction
import SphereWork.M412.Cert1D9
import SphereWork.M412.CertV9
import SphereWork.M412.CertVL29
import SphereWork.M412.CertVL39
import SphereWork.M412.CertVLL39

set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
open scoped BigOperators
open Sphere.Tasks Sphere.Proofs.M412Aux Sphere.Proofs.M412Cert Sphere.Work.M412
namespace Sphere.Proofs.M412Bridge9

def ca : ℝ := ((-100462:ℝ)/10^7)
def cb : ℝ := ((3734278:ℝ)/10^7)
def cd : ℝ := ((10453133:ℝ)/10^7)
def ce : ℝ := ((7060800:ℝ)/10^7)
def cf : ℝ := ((277880:ℝ)/10^7)
def cg : ℝ := ((-583112:ℝ)/10^7)
def cj : ℝ := ((-3993533:ℝ)/10^7)
def ck : ℝ := ((-3588735:ℝ)/10^7)
def cl : ℝ := ((-79749:ℝ)/10^7)
def cm : ℝ := ((4769232:ℝ)/10^7)

lemma R_eq_9 (t : ℝ) :
    Rpoly 9 ca cb cd ce t = evalMonoZ 9 R9c ((t + 1)/2) / (459433731019393470330000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm]
  unfold Rpoly evalMonoZ R9c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num
  ring

lemma V_eq_9 (t u : ℝ) :
    Vpoly 9 ca cb cd ce cf cg cj ck cl cm t u =
      evalMono2Z 9 V9c ((t + 1)/2) ((u + 1)/2) / (459433731019393470330000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm]
  unfold Vpoly Rpoly Qfun evalMono2Z V9c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num
  ring

lemma R0_9 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ Rpoly 9 ca cb cd ce t := by
  intro t ht
  rw [R_eq_9 t]
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  exact div_nonneg (R_9_nonneg _ hx0 hx1) (by norm_num)

lemma V0_9 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    0 ≤ Vpoly 9 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  rw [V_eq_9 t u]
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  exact div_nonneg (V_9_nonneg _ _ hx0 hx1 hy0 hy1) (by norm_num)

lemma rpos_9 : 0 < cb / 2 + 3 * ce / 10 ∧ 0 < cd / 2 ∧ 0 < ce / 2 := by
  constructor <;> norm_num [cb, cd, ce] <;> norm_num

def alpha9_1 : ℝ := ((25692:ℝ)/100000)
def beta9_1 : ℝ := ((26966:ℝ)/10000)

lemma RL_eq_9_1 (t : ℝ) :
    Rpoly 9 ca cb cd ce t - Lfun (frontLimit 1) alpha9_1 beta9_1 t
      = evalMonoZ 9 RL9_2c ((t + 1)/2) / (459433731019393470330000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha9_1, beta9_1]
  unfold Rpoly Lfun evalMonoZ RL9_2c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma RL_9_1 : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 1) alpha9_1 beta9_1 t ≤ Rpoly 9 ca cb cd ce t := by
  intro t ht
  have h := RL_eq_9_1 t
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hcert := RL2_9_nonneg _ hx0 hx1
  have h2 : 0 ≤ Rpoly 9 ca cb cd ce t - Lfun (frontLimit 1) alpha9_1 beta9_1 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma VL_eq_9_1 (t u : ℝ) :
    Vpoly 9 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 1) alpha9_1 beta9_1 t
      = evalMono2Z 9 VL9_2c ((t + 1)/2) ((u + 1)/2) / (459433731019393470330000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha9_1, beta9_1]
  unfold Vpoly Rpoly Qfun Lfun evalMono2Z VL9_2c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma VL_9_1 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 1) alpha9_1 beta9_1 t ≤ Vpoly 9 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  have h := VL_eq_9_1 t u
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  have hcert := VL2_9_nonneg _ _ hx0 hx1 hy0 hy1
  have h2 : 0 ≤ Vpoly 9 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 1) alpha9_1 beta9_1 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma beta_nonneg_9_1 : 0 ≤ beta9_1 := by unfold beta9_1; norm_num

def alpha9_2 : ℝ := ((20694:ℝ)/100000)
def beta9_2 : ℝ := ((23061:ℝ)/10000)

lemma RL_eq_9_2 (t : ℝ) :
    Rpoly 9 ca cb cd ce t - Lfun (frontLimit 2) alpha9_2 beta9_2 t
      = evalMonoZ 9 RL9_3c ((t + 1)/2) / (114858432754848367582500000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha9_2, beta9_2]
  unfold Rpoly Lfun evalMonoZ RL9_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma RL_9_2 : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 2) alpha9_2 beta9_2 t ≤ Rpoly 9 ca cb cd ce t := by
  intro t ht
  have h := RL_eq_9_2 t
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hcert := RL3_9_nonneg _ hx0 hx1
  have h2 : 0 ≤ Rpoly 9 ca cb cd ce t - Lfun (frontLimit 2) alpha9_2 beta9_2 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma VL_eq_9_2 (t u : ℝ) :
    Vpoly 9 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha9_2 beta9_2 t
      = evalMono2Z 9 VL9_3c ((t + 1)/2) ((u + 1)/2) / (459433731019393470330000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha9_2, beta9_2]
  unfold Vpoly Rpoly Qfun Lfun evalMono2Z VL9_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma VL_9_2 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 2) alpha9_2 beta9_2 t ≤ Vpoly 9 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  have h := VL_eq_9_2 t u
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  have hcert := VL3_9_nonneg _ _ hx0 hx1 hy0 hy1
  have h2 : 0 ≤ Vpoly 9 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha9_2 beta9_2 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma beta_nonneg_9_2 : 0 ≤ beta9_2 := by unfold beta9_2; norm_num

lemma VLL_eq_9 (t u : ℝ) :
    Vpoly 9 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha9_2 beta9_2 t
      - Lfun (frontLimit 2) alpha9_2 beta9_2 u
      = evalMono2Z 9 VLL9_3c ((t + 1)/2) ((u + 1)/2) / (459433731019393470330000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha9_2, beta9_2]
  unfold Vpoly Rpoly Qfun Lfun evalMono2Z VLL9_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma VLL_9 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 2) alpha9_2 beta9_2 t + Lfun (frontLimit 2) alpha9_2 beta9_2 u ≤ Vpoly 9 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  have h := VLL_eq_9 t u
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  have hcert := VLL3_9_nonneg _ _ hx0 hx1 hy0 hy1
  have h2 : 0 ≤ Vpoly 9 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha9_2 beta9_2 t - Lfun (frontLimit 2) alpha9_2 beta9_2 u := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma E_eq_9_0 (r : ℝ) :
    Eexpr 9 ca cb cd ce cf cg cj ck cl cm (frontLimit 0) 0 0 r 0
      - frontData 0 6 / 100000 = evalMonoZ 9 Z9_1c ((r - (frontLimit 0))/(1 - (frontLimit 0))) / (3940763856794371229109090394013106314359680000000000000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm]
  unfold Eexpr Rpoly Qfun c1f c2f c3f q8Ref evalMonoZ Z9_1c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit, frontData, Nat.choose]
  norm_num
  ring

lemma E_9_0 : ∀ r ∈ Set.Icc (frontLimit 0) 1,
    frontData 0 6 / 100000 ≤ Eexpr 9 ca cb cd ce cf cg cj ck cl cm (frontLimit 0) 0 0 r 0 := by
  intro r hr
  have h := E_eq_9_0 r
  have htau : (frontLimit 0 : ℝ) = 53/100 := by norm_num [frontLimit]
  have hden : (1 : ℝ) - frontLimit 0 ≠ 0 := by rw [htau]; norm_num
  have hx0 : 0 ≤ (r - (frontLimit 0))/(1 - (frontLimit 0)) := by
    apply div_nonneg (by linarith [hr.1]) (by rw [htau]; norm_num)
  have hx1 : (r - (frontLimit 0))/(1 - (frontLimit 0)) ≤ 1 := by
    rw [div_le_one (by rw [htau]; norm_num)]
    linarith [hr.2]
  have hcert := Z1_9_nonneg _ hx0 hx1
  have h2 : 0 ≤ Eexpr 9 ca cb cd ce cf cg cj ck cl cm (frontLimit 0) 0 0 r 0 - frontData 0 6 / 100000 := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma E_eq_9_1 (r : ℝ) :
    Eexpr 9 ca cb cd ce cf cg cj ck cl cm (frontLimit 1) alpha9_1 beta9_1 r 1
      - frontData 1 6 / 100000 = evalMonoZ 9 Z9_2c ((r - (frontLimit 1))/(1 - (frontLimit 1))) / (31526110854354969832872723152104850514877440000000000000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha9_1, beta9_1, alpha9_2, beta9_2]
  unfold Eexpr Rpoly Qfun c1f c2f c3f q8Ref evalMonoZ Z9_2c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit, frontData, Nat.choose]
  norm_num
  ring

lemma E_9_1 : ∀ r ∈ Set.Icc (frontLimit 1) 1,
    frontData 1 6 / 100000 ≤ Eexpr 9 ca cb cd ce cf cg cj ck cl cm (frontLimit 1) alpha9_1 beta9_1 r 1 := by
  intro r hr
  have h := E_eq_9_1 r
  have htau : (frontLimit 1 : ℝ) = 485/1000 := by norm_num [frontLimit]
  have hden : (1 : ℝ) - frontLimit 1 ≠ 0 := by rw [htau]; norm_num
  have hx0 : 0 ≤ (r - (frontLimit 1))/(1 - (frontLimit 1)) := by
    apply div_nonneg (by linarith [hr.1]) (by rw [htau]; norm_num)
  have hx1 : (r - (frontLimit 1))/(1 - (frontLimit 1)) ≤ 1 := by
    rw [div_le_one (by rw [htau]; norm_num)]
    linarith [hr.2]
  have hcert := Z2_9_nonneg _ hx0 hx1
  have h2 : 0 ≤ Eexpr 9 ca cb cd ce cf cg cj ck cl cm (frontLimit 1) alpha9_1 beta9_1 r 1 - frontData 1 6 / 100000 := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma E_eq_9_2 (r : ℝ) :
    Eexpr 9 ca cb cd ce cf cg cj ck cl cm (frontLimit 2) alpha9_2 beta9_2 r 2
      - frontData 2 6 / 100000 = evalMonoZ 9 Z9_3c ((r - (frontLimit 2))/(1 - (frontLimit 2))) / (31526110854354969832872723152104850514877440000000000000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha9_1, beta9_1, alpha9_2, beta9_2]
  unfold Eexpr Rpoly Qfun c1f c2f c3f q8Ref evalMonoZ Z9_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit, frontData, Nat.choose]
  norm_num
  ring

lemma E_9_2 : ∀ r ∈ Set.Icc (frontLimit 2) 1,
    frontData 2 6 / 100000 ≤ Eexpr 9 ca cb cd ce cf cg cj ck cl cm (frontLimit 2) alpha9_2 beta9_2 r 2 := by
  intro r hr
  have h := E_eq_9_2 r
  have htau : (frontLimit 2 : ℝ) = 465/1000 := by norm_num [frontLimit]
  have hden : (1 : ℝ) - frontLimit 2 ≠ 0 := by rw [htau]; norm_num
  have hx0 : 0 ≤ (r - (frontLimit 2))/(1 - (frontLimit 2)) := by
    apply div_nonneg (by linarith [hr.1]) (by rw [htau]; norm_num)
  have hx1 : (r - (frontLimit 2))/(1 - (frontLimit 2)) ≤ 1 := by
    rw [div_le_one (by rw [htau]; norm_num)]
    linarith [hr.2]
  have hcert := Z3_9_nonneg _ hx0 hx1
  have h2 : 0 ≤ Eexpr 9 ca cb cd ce cf cg cj ck cl cm (frontLimit 2) alpha9_2 beta9_2 r 2 - frontData 2 6 / 100000 := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

end Sphere.Proofs.M412Bridge9
end
