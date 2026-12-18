import SphereWork.M412.Reduction
import SphereWork.M412.Cert1D16
import SphereWork.M412.CertV16
import SphereWork.M412.CertVL216
import SphereWork.M412.CertVL316
import SphereWork.M412.CertVLL316

set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
open scoped BigOperators
open Sphere.Tasks Sphere.Proofs.M412Aux Sphere.Proofs.M412Cert Sphere.Work.M412
namespace Sphere.Proofs.M412Bridge16

def ca : ℝ := ((-187909:ℝ)/10^7)
def cb : ℝ := ((1078407:ℝ)/10^7)
def cd : ℝ := ((3852302:ℝ)/10^7)
def ce : ℝ := ((2773917:ℝ)/10^7)
def cf : ℝ := ((117421:ℝ)/10^7)
def cg : ℝ := ((-224112:ℝ)/10^7)
def cj : ℝ := ((-1574011:ℝ)/10^7)
def ck : ℝ := ((-1408446:ℝ)/10^7)
def cl : ℝ := ((84389:ℝ)/10^7)
def cm : ℝ := ((2475027:ℝ)/10^7)

lemma R_eq_16 (t : ℝ) :
    Rpoly 16 ca cb cd ce t = evalMonoZ 16 R16c ((t + 1)/2) / (901701709592038916065938353417235210000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm]
  unfold Rpoly evalMonoZ R16c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num
  ring

lemma V_eq_16 (t u : ℝ) :
    Vpoly 16 ca cb cd ce cf cg cj ck cl cm t u =
      evalMono2Z 16 V16c ((t + 1)/2) ((u + 1)/2) / (901701709592038916065938353417235210000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm]
  unfold Vpoly Rpoly Qfun evalMono2Z V16c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num
  ring

lemma R0_16 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ Rpoly 16 ca cb cd ce t := by
  intro t ht
  rw [R_eq_16 t]
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  exact div_nonneg (R_16_nonneg _ hx0 hx1) (by norm_num)

lemma V0_16 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    0 ≤ Vpoly 16 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  rw [V_eq_16 t u]
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  exact div_nonneg (V_16_nonneg _ _ hx0 hx1 hy0 hy1) (by norm_num)

lemma rpos_16 : 0 < cb / 2 + 3 * ce / 10 ∧ 0 < cd / 2 ∧ 0 < ce / 2 := by
  constructor <;> norm_num [cb, cd, ce] <;> norm_num

def alpha16_1 : ℝ := ((45792:ℝ)/100000)
def beta16_1 : ℝ := ((59392:ℝ)/10000)

lemma RL_eq_16_1 (t : ℝ) :
    Rpoly 16 ca cb cd ce t - Lfun (frontLimit 1) alpha16_1 beta16_1 t
      = evalMonoZ 16 RL16_2c ((t + 1)/2) / (901701709592038916065938353417235210000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha16_1, beta16_1]
  unfold Rpoly Lfun evalMonoZ RL16_2c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma RL_16_1 : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 1) alpha16_1 beta16_1 t ≤ Rpoly 16 ca cb cd ce t := by
  intro t ht
  have h := RL_eq_16_1 t
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hcert := RL2_16_nonneg _ hx0 hx1
  have h2 : 0 ≤ Rpoly 16 ca cb cd ce t - Lfun (frontLimit 1) alpha16_1 beta16_1 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma VL_eq_16_1 (t u : ℝ) :
    Vpoly 16 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 1) alpha16_1 beta16_1 t
      = evalMono2Z 16 VL16_2c ((t + 1)/2) ((u + 1)/2) / (901701709592038916065938353417235210000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha16_1, beta16_1]
  unfold Vpoly Rpoly Qfun Lfun evalMono2Z VL16_2c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma VL_16_1 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 1) alpha16_1 beta16_1 t ≤ Vpoly 16 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  have h := VL_eq_16_1 t u
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  have hcert := VL2_16_nonneg _ _ hx0 hx1 hy0 hy1
  have h2 : 0 ≤ Vpoly 16 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 1) alpha16_1 beta16_1 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma beta_nonneg_16_1 : 0 ≤ beta16_1 := by unfold beta16_1; norm_num

def alpha16_2 : ℝ := ((35082:ℝ)/100000)
def beta16_2 : ℝ := ((48154:ℝ)/10000)

lemma RL_eq_16_2 (t : ℝ) :
    Rpoly 16 ca cb cd ce t - Lfun (frontLimit 2) alpha16_2 beta16_2 t
      = evalMonoZ 16 RL16_3c ((t + 1)/2) / (901701709592038916065938353417235210000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha16_2, beta16_2]
  unfold Rpoly Lfun evalMonoZ RL16_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma RL_16_2 : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 2) alpha16_2 beta16_2 t ≤ Rpoly 16 ca cb cd ce t := by
  intro t ht
  have h := RL_eq_16_2 t
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hcert := RL3_16_nonneg _ hx0 hx1
  have h2 : 0 ≤ Rpoly 16 ca cb cd ce t - Lfun (frontLimit 2) alpha16_2 beta16_2 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma VL_eq_16_2 (t u : ℝ) :
    Vpoly 16 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha16_2 beta16_2 t
      = evalMono2Z 16 VL16_3c ((t + 1)/2) ((u + 1)/2) / (901701709592038916065938353417235210000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha16_2, beta16_2]
  unfold Vpoly Rpoly Qfun Lfun evalMono2Z VL16_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma VL_16_2 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 2) alpha16_2 beta16_2 t ≤ Vpoly 16 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  have h := VL_eq_16_2 t u
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  have hcert := VL3_16_nonneg _ _ hx0 hx1 hy0 hy1
  have h2 : 0 ≤ Vpoly 16 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha16_2 beta16_2 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma beta_nonneg_16_2 : 0 ≤ beta16_2 := by unfold beta16_2; norm_num

lemma VLL_eq_16 (t u : ℝ) :
    Vpoly 16 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha16_2 beta16_2 t
      - Lfun (frontLimit 2) alpha16_2 beta16_2 u
      = evalMono2Z 16 VLL16_3c ((t + 1)/2) ((u + 1)/2) / (901701709592038916065938353417235210000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha16_2, beta16_2]
  unfold Vpoly Rpoly Qfun Lfun evalMono2Z VLL16_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma VLL_16 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 2) alpha16_2 beta16_2 t + Lfun (frontLimit 2) alpha16_2 beta16_2 u ≤ Vpoly 16 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  have h := VLL_eq_16 t u
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  have hcert := VLL3_16_nonneg _ _ hx0 hx1 hy0 hy1
  have h2 : 0 ≤ Vpoly 16 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha16_2 beta16_2 t - Lfun (frontLimit 2) alpha16_2 beta16_2 u := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma E_eq_16_0 (r : ℝ) :
    Eexpr 16 ca cb cd ce cf cg cj ck cl cm (frontLimit 0) 0 0 r 0
      - frontData 0 13 / 100000 = evalMonoZ 16 Z16_1c ((r - (frontLimit 0))/(1 - (frontLimit 0))) / (3671873089664503795412182237357570934189318620874982654671040000000000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm]
  unfold Eexpr Rpoly Qfun c1f c2f c3f q8Ref evalMonoZ Z16_1c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit, frontData, Nat.choose]
  norm_num
  ring

lemma E_16_0 : ∀ r ∈ Set.Icc (frontLimit 0) 1,
    frontData 0 13 / 100000 ≤ Eexpr 16 ca cb cd ce cf cg cj ck cl cm (frontLimit 0) 0 0 r 0 := by
  intro r hr
  have h := E_eq_16_0 r
  have htau : (frontLimit 0 : ℝ) = 53/100 := by norm_num [frontLimit]
  have hden : (1 : ℝ) - frontLimit 0 ≠ 0 := by rw [htau]; norm_num
  have hx0 : 0 ≤ (r - (frontLimit 0))/(1 - (frontLimit 0)) := by
    apply div_nonneg (by linarith [hr.1]) (by rw [htau]; norm_num)
  have hx1 : (r - (frontLimit 0))/(1 - (frontLimit 0)) ≤ 1 := by
    rw [div_le_one (by rw [htau]; norm_num)]
    linarith [hr.2]
  have hcert := Z1_16_nonneg _ hx0 hx1
  have h2 : 0 ≤ Eexpr 16 ca cb cd ce cf cg cj ck cl cm (frontLimit 0) 0 0 r 0 - frontData 0 13 / 100000 := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma E_eq_16_1 (r : ℝ) :
    Eexpr 16 ca cb cd ce cf cg cj ck cl cm (frontLimit 1) alpha16_1 beta16_1 r 1
      - frontData 1 13 / 100000 = evalMonoZ 16 Z16_2c ((r - (frontLimit 1))/(1 - (frontLimit 1))) / (29374984717316030363297457898860567473514548966999861237368320000000000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha16_1, beta16_1, alpha16_2, beta16_2]
  unfold Eexpr Rpoly Qfun c1f c2f c3f q8Ref evalMonoZ Z16_2c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit, frontData, Nat.choose]
  norm_num
  ring

lemma E_16_1 : ∀ r ∈ Set.Icc (frontLimit 1) 1,
    frontData 1 13 / 100000 ≤ Eexpr 16 ca cb cd ce cf cg cj ck cl cm (frontLimit 1) alpha16_1 beta16_1 r 1 := by
  intro r hr
  have h := E_eq_16_1 r
  have htau : (frontLimit 1 : ℝ) = 485/1000 := by norm_num [frontLimit]
  have hden : (1 : ℝ) - frontLimit 1 ≠ 0 := by rw [htau]; norm_num
  have hx0 : 0 ≤ (r - (frontLimit 1))/(1 - (frontLimit 1)) := by
    apply div_nonneg (by linarith [hr.1]) (by rw [htau]; norm_num)
  have hx1 : (r - (frontLimit 1))/(1 - (frontLimit 1)) ≤ 1 := by
    rw [div_le_one (by rw [htau]; norm_num)]
    linarith [hr.2]
  have hcert := Z2_16_nonneg _ hx0 hx1
  have h2 : 0 ≤ Eexpr 16 ca cb cd ce cf cg cj ck cl cm (frontLimit 1) alpha16_1 beta16_1 r 1 - frontData 1 13 / 100000 := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma E_eq_16_2 (r : ℝ) :
    Eexpr 16 ca cb cd ce cf cg cj ck cl cm (frontLimit 2) alpha16_2 beta16_2 r 2
      - frontData 2 13 / 100000 = evalMonoZ 16 Z16_3c ((r - (frontLimit 2))/(1 - (frontLimit 2))) / (29374984717316030363297457898860567473514548966999861237368320000000000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha16_1, beta16_1, alpha16_2, beta16_2]
  unfold Eexpr Rpoly Qfun c1f c2f c3f q8Ref evalMonoZ Z16_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit, frontData, Nat.choose]
  norm_num
  ring

lemma E_16_2 : ∀ r ∈ Set.Icc (frontLimit 2) 1,
    frontData 2 13 / 100000 ≤ Eexpr 16 ca cb cd ce cf cg cj ck cl cm (frontLimit 2) alpha16_2 beta16_2 r 2 := by
  intro r hr
  have h := E_eq_16_2 r
  have htau : (frontLimit 2 : ℝ) = 465/1000 := by norm_num [frontLimit]
  have hden : (1 : ℝ) - frontLimit 2 ≠ 0 := by rw [htau]; norm_num
  have hx0 : 0 ≤ (r - (frontLimit 2))/(1 - (frontLimit 2)) := by
    apply div_nonneg (by linarith [hr.1]) (by rw [htau]; norm_num)
  have hx1 : (r - (frontLimit 2))/(1 - (frontLimit 2)) ≤ 1 := by
    rw [div_le_one (by rw [htau]; norm_num)]
    linarith [hr.2]
  have hcert := Z3_16_nonneg _ hx0 hx1
  have h2 : 0 ≤ Eexpr 16 ca cb cd ce cf cg cj ck cl cm (frontLimit 2) alpha16_2 beta16_2 r 2 - frontData 2 13 / 100000 := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

end Sphere.Proofs.M412Bridge16
end
