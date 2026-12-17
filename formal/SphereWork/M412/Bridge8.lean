import SphereWork.M412.Reduction
import SphereWork.M412.Cert1D8
import SphereWork.M412.CertV8
import SphereWork.M412.CertVL28
import SphereWork.M412.CertVL38
import SphereWork.M412.CertVLL38

set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
open scoped BigOperators
open Sphere.Tasks Sphere.Proofs.M412Aux Sphere.Proofs.M412Cert Sphere.Work.M412
namespace Sphere.Proofs.M412Bridge8

def ca : ℝ := ((29917:ℝ)/10^7)
def cb : ℝ := ((4386999:ℝ)/10^7)
def cd : ℝ := ((11520743:ℝ)/10^7)
def ce : ℝ := ((7632811:ℝ)/10^7)
def cf : ℝ := ((294381:ℝ)/10^7)
def cg : ℝ := ((-628706:ℝ)/10^7)
def cj : ℝ := ((-4314428:ℝ)/10^7)
def ck : ℝ := ((-3891855:ℝ)/10^7)
def cl : ℝ := ((-214045:ℝ)/10^7)
def cm : ℝ := ((4545933:ℝ)/10^7)

lemma R_eq_8 (t : ℝ) :
    Rpoly 8 ca cb cd ce t = evalMonoZ 8 R8c ((t + 1)/2) / (1501417421632004805000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm]
  unfold Rpoly evalMonoZ R8c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num
  ring

lemma V_eq_8 (t u : ℝ) :
    Vpoly 8 ca cb cd ce cf cg cj ck cl cm t u =
      evalMono2Z 8 V8c ((t + 1)/2) ((u + 1)/2) / (3002834843264009610000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm]
  unfold Vpoly Rpoly Qfun evalMono2Z V8c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num
  ring

lemma R0_8 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ Rpoly 8 ca cb cd ce t := by
  intro t ht
  rw [R_eq_8 t]
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  exact div_nonneg (R_8_nonneg _ hx0 hx1) (by norm_num)

lemma V0_8 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    0 ≤ Vpoly 8 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  rw [V_eq_8 t u]
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  exact div_nonneg (V_8_nonneg _ _ hx0 hx1 hy0 hy1) (by norm_num)

lemma rpos_8 : 0 < cb / 2 + 3 * ce / 10 ∧ 0 < cd / 2 ∧ 0 < ce / 2 := by
  constructor <;> norm_num [cb, cd, ce] <;> norm_num

def alpha8_1 : ℝ := ((20563:ℝ)/100000)
def beta8_1 : ℝ := ((21144:ℝ)/10000)

lemma RL_eq_8_1 (t : ℝ) :
    Rpoly 8 ca cb cd ce t - Lfun (frontLimit 1) alpha8_1 beta8_1 t
      = evalMonoZ 8 RL8_2c ((t + 1)/2) / (1501417421632004805000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha8_1, beta8_1]
  unfold Rpoly Lfun evalMonoZ RL8_2c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma RL_8_1 : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 1) alpha8_1 beta8_1 t ≤ Rpoly 8 ca cb cd ce t := by
  intro t ht
  have h := RL_eq_8_1 t
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hcert := RL2_8_nonneg _ hx0 hx1
  have h2 : 0 ≤ Rpoly 8 ca cb cd ce t - Lfun (frontLimit 1) alpha8_1 beta8_1 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma VL_eq_8_1 (t u : ℝ) :
    Vpoly 8 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 1) alpha8_1 beta8_1 t
      = evalMono2Z 8 VL8_2c ((t + 1)/2) ((u + 1)/2) / (3002834843264009610000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha8_1, beta8_1]
  unfold Vpoly Rpoly Qfun Lfun evalMono2Z VL8_2c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma VL_8_1 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 1) alpha8_1 beta8_1 t ≤ Vpoly 8 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  have h := VL_eq_8_1 t u
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  have hcert := VL2_8_nonneg _ _ hx0 hx1 hy0 hy1
  have h2 : 0 ≤ Vpoly 8 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 1) alpha8_1 beta8_1 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma beta_nonneg_8_1 : 0 ≤ beta8_1 := by unfold beta8_1; norm_num

def alpha8_2 : ℝ := ((16641:ℝ)/100000)
def beta8_2 : ℝ := ((18192:ℝ)/10000)

lemma RL_eq_8_2 (t : ℝ) :
    Rpoly 8 ca cb cd ce t - Lfun (frontLimit 2) alpha8_2 beta8_2 t
      = evalMonoZ 8 RL8_3c ((t + 1)/2) / (1501417421632004805000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha8_2, beta8_2]
  unfold Rpoly Lfun evalMonoZ RL8_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma RL_8_2 : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 2) alpha8_2 beta8_2 t ≤ Rpoly 8 ca cb cd ce t := by
  intro t ht
  have h := RL_eq_8_2 t
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hcert := RL3_8_nonneg _ hx0 hx1
  have h2 : 0 ≤ Rpoly 8 ca cb cd ce t - Lfun (frontLimit 2) alpha8_2 beta8_2 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma VL_eq_8_2 (t u : ℝ) :
    Vpoly 8 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha8_2 beta8_2 t
      = evalMono2Z 8 VL8_3c ((t + 1)/2) ((u + 1)/2) / (3002834843264009610000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha8_2, beta8_2]
  unfold Vpoly Rpoly Qfun Lfun evalMono2Z VL8_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma VL_8_2 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 2) alpha8_2 beta8_2 t ≤ Vpoly 8 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  have h := VL_eq_8_2 t u
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  have hcert := VL3_8_nonneg _ _ hx0 hx1 hy0 hy1
  have h2 : 0 ≤ Vpoly 8 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha8_2 beta8_2 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma beta_nonneg_8_2 : 0 ≤ beta8_2 := by unfold beta8_2; norm_num

lemma VLL_eq_8 (t u : ℝ) :
    Vpoly 8 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha8_2 beta8_2 t
      - Lfun (frontLimit 2) alpha8_2 beta8_2 u
      = evalMono2Z 8 VLL8_3c ((t + 1)/2) ((u + 1)/2) / (3002834843264009610000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha8_2, beta8_2]
  unfold Vpoly Rpoly Qfun Lfun evalMono2Z VLL8_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma VLL_8 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 2) alpha8_2 beta8_2 t + Lfun (frontLimit 2) alpha8_2 beta8_2 u ≤ Vpoly 8 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  have h := VLL_eq_8 t u
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  have hcert := VLL3_8_nonneg _ _ hx0 hx1 hy0 hy1
  have h2 : 0 ≤ Vpoly 8 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha8_2 beta8_2 t - Lfun (frontLimit 2) alpha8_2 beta8_2 u := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma E_eq_8_0 (r : ℝ) :
    Eexpr 8 ca cb cd ce cf cg cj ck cl cm (frontLimit 0) 0 0 r 0
      - frontData 0 5 / 100000 = evalMonoZ 8 Z8_1c ((r - (frontLimit 0))/(1 - (frontLimit 0))) / (305497363631226728704332187434811712318880000000000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm]
  unfold Eexpr Rpoly Qfun c1f c2f c3f q8Ref evalMonoZ Z8_1c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit, frontData, Nat.choose]
  norm_num
  ring

lemma E_8_0 : ∀ r ∈ Set.Icc (frontLimit 0) 1,
    frontData 0 5 / 100000 ≤ Eexpr 8 ca cb cd ce cf cg cj ck cl cm (frontLimit 0) 0 0 r 0 := by
  intro r hr
  have h := E_eq_8_0 r
  have htau : (frontLimit 0 : ℝ) = 53/100 := by norm_num [frontLimit]
  have hden : (1 : ℝ) - frontLimit 0 ≠ 0 := by rw [htau]; norm_num
  have hx0 : 0 ≤ (r - (frontLimit 0))/(1 - (frontLimit 0)) := by
    apply div_nonneg (by linarith [hr.1]) (by rw [htau]; norm_num)
  have hx1 : (r - (frontLimit 0))/(1 - (frontLimit 0)) ≤ 1 := by
    rw [div_le_one (by rw [htau]; norm_num)]
    linarith [hr.2]
  have hcert := Z1_8_nonneg _ hx0 hx1
  have h2 : 0 ≤ Eexpr 8 ca cb cd ce cf cg cj ck cl cm (frontLimit 0) 0 0 r 0 - frontData 0 5 / 100000 := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma E_eq_8_1 (r : ℝ) :
    Eexpr 8 ca cb cd ce cf cg cj ck cl cm (frontLimit 1) alpha8_1 beta8_1 r 1
      - frontData 1 5 / 100000 = evalMonoZ 8 Z8_2c ((r - (frontLimit 1))/(1 - (frontLimit 1))) / (2443978909049813829634657499478493698551040000000000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha8_1, beta8_1, alpha8_2, beta8_2]
  unfold Eexpr Rpoly Qfun c1f c2f c3f q8Ref evalMonoZ Z8_2c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit, frontData, Nat.choose]
  norm_num
  ring

lemma E_8_1 : ∀ r ∈ Set.Icc (frontLimit 1) 1,
    frontData 1 5 / 100000 ≤ Eexpr 8 ca cb cd ce cf cg cj ck cl cm (frontLimit 1) alpha8_1 beta8_1 r 1 := by
  intro r hr
  have h := E_eq_8_1 r
  have htau : (frontLimit 1 : ℝ) = 485/1000 := by norm_num [frontLimit]
  have hden : (1 : ℝ) - frontLimit 1 ≠ 0 := by rw [htau]; norm_num
  have hx0 : 0 ≤ (r - (frontLimit 1))/(1 - (frontLimit 1)) := by
    apply div_nonneg (by linarith [hr.1]) (by rw [htau]; norm_num)
  have hx1 : (r - (frontLimit 1))/(1 - (frontLimit 1)) ≤ 1 := by
    rw [div_le_one (by rw [htau]; norm_num)]
    linarith [hr.2]
  have hcert := Z2_8_nonneg _ hx0 hx1
  have h2 : 0 ≤ Eexpr 8 ca cb cd ce cf cg cj ck cl cm (frontLimit 1) alpha8_1 beta8_1 r 1 - frontData 1 5 / 100000 := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma E_eq_8_2 (r : ℝ) :
    Eexpr 8 ca cb cd ce cf cg cj ck cl cm (frontLimit 2) alpha8_2 beta8_2 r 2
      - frontData 2 5 / 100000 = evalMonoZ 8 Z8_3c ((r - (frontLimit 2))/(1 - (frontLimit 2))) / (2443978909049813829634657499478493698551040000000000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha8_1, beta8_1, alpha8_2, beta8_2]
  unfold Eexpr Rpoly Qfun c1f c2f c3f q8Ref evalMonoZ Z8_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit, frontData, Nat.choose]
  norm_num
  ring

lemma E_8_2 : ∀ r ∈ Set.Icc (frontLimit 2) 1,
    frontData 2 5 / 100000 ≤ Eexpr 8 ca cb cd ce cf cg cj ck cl cm (frontLimit 2) alpha8_2 beta8_2 r 2 := by
  intro r hr
  have h := E_eq_8_2 r
  have htau : (frontLimit 2 : ℝ) = 465/1000 := by norm_num [frontLimit]
  have hden : (1 : ℝ) - frontLimit 2 ≠ 0 := by rw [htau]; norm_num
  have hx0 : 0 ≤ (r - (frontLimit 2))/(1 - (frontLimit 2)) := by
    apply div_nonneg (by linarith [hr.1]) (by rw [htau]; norm_num)
  have hx1 : (r - (frontLimit 2))/(1 - (frontLimit 2)) ≤ 1 := by
    rw [div_le_one (by rw [htau]; norm_num)]
    linarith [hr.2]
  have hcert := Z3_8_nonneg _ hx0 hx1
  have h2 : 0 ≤ Eexpr 8 ca cb cd ce cf cg cj ck cl cm (frontLimit 2) alpha8_2 beta8_2 r 2 - frontData 2 5 / 100000 := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

end Sphere.Proofs.M412Bridge8
end
