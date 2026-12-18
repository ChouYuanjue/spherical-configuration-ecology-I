import SphereWork.M412.Reduction
import SphereWork.M412.Cert1D14
import SphereWork.M412.CertV14
import SphereWork.M412.CertVL214
import SphereWork.M412.CertVL314
import SphereWork.M412.CertVLL314

set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
open scoped BigOperators
open Sphere.Tasks Sphere.Proofs.M412Aux Sphere.Proofs.M412Cert Sphere.Work.M412
namespace Sphere.Proofs.M412Bridge14

def ca : ℝ := ((-229515:ℝ)/10^7)
def cb : ℝ := ((1574884:ℝ)/10^7)
def cd : ℝ := ((5387798:ℝ)/10^7)
def ce : ℝ := ((3840133:ℝ)/10^7)
def cf : ℝ := ((163506:ℝ)/10^7)
def cg : ℝ := ((-315767:ℝ)/10^7)
def cj : ℝ := ((-2188633:ℝ)/10^7)
def ck : ℝ := ((-1950930:ℝ)/10^7)
def cl : ℝ := ((35983:ℝ)/10^7)
def cm : ℝ := ((3110660:ℝ)/10^7)

lemma R_eq_14 (t : ℝ) :
    Rpoly 14 ca cb cd ce t = evalMonoZ 14 R14c ((t + 1)/2) / (19259722961084175233156870293845000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm]
  unfold Rpoly evalMonoZ R14c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num
  ring

lemma V_eq_14 (t u : ℝ) :
    Vpoly 14 ca cb cd ce cf cg cj ck cl cm t u =
      evalMono2Z 14 V14c ((t + 1)/2) ((u + 1)/2) / (38519445922168350466313740587690000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm]
  unfold Vpoly Rpoly Qfun evalMono2Z V14c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num
  ring

lemma R0_14 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ Rpoly 14 ca cb cd ce t := by
  intro t ht
  rw [R_eq_14 t]
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  exact div_nonneg (R_14_nonneg _ hx0 hx1) (by norm_num)

lemma V0_14 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    0 ≤ Vpoly 14 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  rw [V_eq_14 t u]
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  exact div_nonneg (V_14_nonneg _ _ hx0 hx1 hy0 hy1) (by norm_num)

lemma rpos_14 : 0 < cb / 2 + 3 * ce / 10 ∧ 0 < cd / 2 ∧ 0 < ce / 2 := by
  constructor <;> norm_num [cb, cd, ce] <;> norm_num

def alpha14_1 : ℝ := ((42698:ℝ)/100000)
def beta14_1 : ℝ := ((52560:ℝ)/10000)

lemma RL_eq_14_1 (t : ℝ) :
    Rpoly 14 ca cb cd ce t - Lfun (frontLimit 1) alpha14_1 beta14_1 t
      = evalMonoZ 14 RL14_2c ((t + 1)/2) / (19259722961084175233156870293845000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha14_1, beta14_1]
  unfold Rpoly Lfun evalMonoZ RL14_2c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma RL_14_1 : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 1) alpha14_1 beta14_1 t ≤ Rpoly 14 ca cb cd ce t := by
  intro t ht
  have h := RL_eq_14_1 t
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hcert := RL2_14_nonneg _ hx0 hx1
  have h2 : 0 ≤ Rpoly 14 ca cb cd ce t - Lfun (frontLimit 1) alpha14_1 beta14_1 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma VL_eq_14_1 (t u : ℝ) :
    Vpoly 14 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 1) alpha14_1 beta14_1 t
      = evalMono2Z 14 VL14_2c ((t + 1)/2) ((u + 1)/2) / (38519445922168350466313740587690000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha14_1, beta14_1]
  unfold Vpoly Rpoly Qfun Lfun evalMono2Z VL14_2c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma VL_14_1 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 1) alpha14_1 beta14_1 t ≤ Vpoly 14 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  have h := VL_eq_14_1 t u
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  have hcert := VL2_14_nonneg _ _ hx0 hx1 hy0 hy1
  have h2 : 0 ≤ Vpoly 14 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 1) alpha14_1 beta14_1 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma beta_nonneg_14_1 : 0 ≤ beta14_1 := by unfold beta14_1; norm_num

def alpha14_2 : ℝ := ((33245:ℝ)/100000)
def beta14_2 : ℝ := ((42614:ℝ)/10000)

lemma RL_eq_14_2 (t : ℝ) :
    Rpoly 14 ca cb cd ce t - Lfun (frontLimit 2) alpha14_2 beta14_2 t
      = evalMonoZ 14 RL14_3c ((t + 1)/2) / (19259722961084175233156870293845000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha14_2, beta14_2]
  unfold Rpoly Lfun evalMonoZ RL14_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma RL_14_2 : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 2) alpha14_2 beta14_2 t ≤ Rpoly 14 ca cb cd ce t := by
  intro t ht
  have h := RL_eq_14_2 t
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hcert := RL3_14_nonneg _ hx0 hx1
  have h2 : 0 ≤ Rpoly 14 ca cb cd ce t - Lfun (frontLimit 2) alpha14_2 beta14_2 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma VL_eq_14_2 (t u : ℝ) :
    Vpoly 14 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha14_2 beta14_2 t
      = evalMono2Z 14 VL14_3c ((t + 1)/2) ((u + 1)/2) / (38519445922168350466313740587690000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha14_2, beta14_2]
  unfold Vpoly Rpoly Qfun Lfun evalMono2Z VL14_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma VL_14_2 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 2) alpha14_2 beta14_2 t ≤ Vpoly 14 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  have h := VL_eq_14_2 t u
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  have hcert := VL3_14_nonneg _ _ hx0 hx1 hy0 hy1
  have h2 : 0 ≤ Vpoly 14 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha14_2 beta14_2 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma beta_nonneg_14_2 : 0 ≤ beta14_2 := by unfold beta14_2; norm_num

lemma VLL_eq_14 (t u : ℝ) :
    Vpoly 14 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha14_2 beta14_2 t
      - Lfun (frontLimit 2) alpha14_2 beta14_2 u
      = evalMono2Z 14 VLL14_3c ((t + 1)/2) ((u + 1)/2) / (38519445922168350466313740587690000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha14_2, beta14_2]
  unfold Vpoly Rpoly Qfun Lfun evalMono2Z VLL14_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma VLL_14 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 2) alpha14_2 beta14_2 t + Lfun (frontLimit 2) alpha14_2 beta14_2 u ≤ Vpoly 14 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  have h := VLL_eq_14 t u
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  have hcert := VLL3_14_nonneg _ _ hx0 hx1 hy0 hy1
  have h2 : 0 ≤ Vpoly 14 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha14_2 beta14_2 t - Lfun (frontLimit 2) alpha14_2 beta14_2 u := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma E_eq_14_0 (r : ℝ) :
    Eexpr 14 ca cb cd ce cf cg cj ck cl cm (frontLimit 0) 0 0 r 0
      - frontData 0 11 / 100000 = evalMonoZ 14 Z14_1c ((r - (frontLimit 0))/(1 - (frontLimit 0))) / (49286688579170949166876572587227800790186943481667485854040000000000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm]
  unfold Eexpr Rpoly Qfun c1f c2f c3f q8Ref evalMonoZ Z14_1c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit, frontData, Nat.choose]
  norm_num
  ring

lemma E_14_0 : ∀ r ∈ Set.Icc (frontLimit 0) 1,
    frontData 0 11 / 100000 ≤ Eexpr 14 ca cb cd ce cf cg cj ck cl cm (frontLimit 0) 0 0 r 0 := by
  intro r hr
  have h := E_eq_14_0 r
  have htau : (frontLimit 0 : ℝ) = 53/100 := by norm_num [frontLimit]
  have hden : (1 : ℝ) - frontLimit 0 ≠ 0 := by rw [htau]; norm_num
  have hx0 : 0 ≤ (r - (frontLimit 0))/(1 - (frontLimit 0)) := by
    apply div_nonneg (by linarith [hr.1]) (by rw [htau]; norm_num)
  have hx1 : (r - (frontLimit 0))/(1 - (frontLimit 0)) ≤ 1 := by
    rw [div_le_one (by rw [htau]; norm_num)]
    linarith [hr.2]
  have hcert := Z1_14_nonneg _ hx0 hx1
  have h2 : 0 ≤ Eexpr 14 ca cb cd ce cf cg cj ck cl cm (frontLimit 0) 0 0 r 0 - frontData 0 11 / 100000 := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma E_eq_14_1 (r : ℝ) :
    Eexpr 14 ca cb cd ce cf cg cj ck cl cm (frontLimit 1) alpha14_1 beta14_1 r 1
      - frontData 1 11 / 100000 = evalMonoZ 14 Z14_2c ((r - (frontLimit 1))/(1 - (frontLimit 1))) / (394293508633367593335012580697822406321495547853339886832320000000000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha14_1, beta14_1, alpha14_2, beta14_2]
  unfold Eexpr Rpoly Qfun c1f c2f c3f q8Ref evalMonoZ Z14_2c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit, frontData, Nat.choose]
  norm_num
  ring

lemma E_14_1 : ∀ r ∈ Set.Icc (frontLimit 1) 1,
    frontData 1 11 / 100000 ≤ Eexpr 14 ca cb cd ce cf cg cj ck cl cm (frontLimit 1) alpha14_1 beta14_1 r 1 := by
  intro r hr
  have h := E_eq_14_1 r
  have htau : (frontLimit 1 : ℝ) = 485/1000 := by norm_num [frontLimit]
  have hden : (1 : ℝ) - frontLimit 1 ≠ 0 := by rw [htau]; norm_num
  have hx0 : 0 ≤ (r - (frontLimit 1))/(1 - (frontLimit 1)) := by
    apply div_nonneg (by linarith [hr.1]) (by rw [htau]; norm_num)
  have hx1 : (r - (frontLimit 1))/(1 - (frontLimit 1)) ≤ 1 := by
    rw [div_le_one (by rw [htau]; norm_num)]
    linarith [hr.2]
  have hcert := Z2_14_nonneg _ hx0 hx1
  have h2 : 0 ≤ Eexpr 14 ca cb cd ce cf cg cj ck cl cm (frontLimit 1) alpha14_1 beta14_1 r 1 - frontData 1 11 / 100000 := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma E_eq_14_2 (r : ℝ) :
    Eexpr 14 ca cb cd ce cf cg cj ck cl cm (frontLimit 2) alpha14_2 beta14_2 r 2
      - frontData 2 11 / 100000 = evalMonoZ 14 Z14_3c ((r - (frontLimit 2))/(1 - (frontLimit 2))) / (394293508633367593335012580697822406321495547853339886832320000000000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha14_1, beta14_1, alpha14_2, beta14_2]
  unfold Eexpr Rpoly Qfun c1f c2f c3f q8Ref evalMonoZ Z14_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit, frontData, Nat.choose]
  norm_num
  ring

lemma E_14_2 : ∀ r ∈ Set.Icc (frontLimit 2) 1,
    frontData 2 11 / 100000 ≤ Eexpr 14 ca cb cd ce cf cg cj ck cl cm (frontLimit 2) alpha14_2 beta14_2 r 2 := by
  intro r hr
  have h := E_eq_14_2 r
  have htau : (frontLimit 2 : ℝ) = 465/1000 := by norm_num [frontLimit]
  have hden : (1 : ℝ) - frontLimit 2 ≠ 0 := by rw [htau]; norm_num
  have hx0 : 0 ≤ (r - (frontLimit 2))/(1 - (frontLimit 2)) := by
    apply div_nonneg (by linarith [hr.1]) (by rw [htau]; norm_num)
  have hx1 : (r - (frontLimit 2))/(1 - (frontLimit 2)) ≤ 1 := by
    rw [div_le_one (by rw [htau]; norm_num)]
    linarith [hr.2]
  have hcert := Z3_14_nonneg _ hx0 hx1
  have h2 : 0 ≤ Eexpr 14 ca cb cd ce cf cg cj ck cl cm (frontLimit 2) alpha14_2 beta14_2 r 2 - frontData 2 11 / 100000 := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

end Sphere.Proofs.M412Bridge14
end
