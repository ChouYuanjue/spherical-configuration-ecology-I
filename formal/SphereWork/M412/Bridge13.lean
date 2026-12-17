import SphereWork.M412.Reduction
import SphereWork.M412.Cert1D13
import SphereWork.M412.CertV13
import SphereWork.M412.CertVL213
import SphereWork.M412.CertVL313
import SphereWork.M412.CertVLL313

set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
open scoped BigOperators
open Sphere.Tasks Sphere.Proofs.M412Aux Sphere.Proofs.M412Cert Sphere.Work.M412
namespace Sphere.Proofs.M412Bridge13

def ca : ℝ := ((-241651:ℝ)/10^7)
def cb : ℝ := ((1888928:ℝ)/10^7)
def cd : ℝ := ((6284574:ℝ)/10^7)
def ce : ℝ := ((4448867:ℝ)/10^7)
def cf : ℝ := ((188925:ℝ)/10^7)
def cg : ℝ := ((-372013:ℝ)/10^7)
def cj : ℝ := ((-2526727:ℝ)/10^7)
def ck : ℝ := ((-2239927:ℝ)/10^7)
def cl : ℝ := ((11061:ℝ)/10^7)
def cm : ℝ := ((3504387:ℝ)/10^7)

lemma R_eq_13 (t : ℝ) :
    Rpoly 13 ca cb cd ce t = evalMonoZ 13 R13c ((t + 1)/2) / (125880542229308334857234446365000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm]
  unfold Rpoly evalMonoZ R13c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num
  ring

lemma V_eq_13 (t u : ℝ) :
    Vpoly 13 ca cb cd ce cf cg cj ck cl cm t u =
      evalMono2Z 13 V13c ((t + 1)/2) ((u + 1)/2) / (125880542229308334857234446365000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm]
  unfold Vpoly Rpoly Qfun evalMono2Z V13c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num
  ring

lemma R0_13 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ Rpoly 13 ca cb cd ce t := by
  intro t ht
  rw [R_eq_13 t]
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  exact div_nonneg (R_13_nonneg _ hx0 hx1) (by norm_num)

lemma V0_13 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    0 ≤ Vpoly 13 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  rw [V_eq_13 t u]
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  exact div_nonneg (V_13_nonneg _ _ hx0 hx1 hy0 hy1) (by norm_num)

lemma rpos_13 : 0 < cb / 2 + 3 * ce / 10 ∧ 0 < cd / 2 ∧ 0 < ce / 2 := by
  constructor <;> norm_num [cb, cd, ce] <;> norm_num

def alpha13_1 : ℝ := ((40438:ℝ)/100000)
def beta13_1 : ℝ := ((48056:ℝ)/10000)

lemma RL_eq_13_1 (t : ℝ) :
    Rpoly 13 ca cb cd ce t - Lfun (frontLimit 1) alpha13_1 beta13_1 t
      = evalMonoZ 13 RL13_2c ((t + 1)/2) / (125880542229308334857234446365000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha13_1, beta13_1]
  unfold Rpoly Lfun evalMonoZ RL13_2c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma RL_13_1 : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 1) alpha13_1 beta13_1 t ≤ Rpoly 13 ca cb cd ce t := by
  intro t ht
  have h := RL_eq_13_1 t
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hcert := RL2_13_nonneg _ hx0 hx1
  have h2 : 0 ≤ Rpoly 13 ca cb cd ce t - Lfun (frontLimit 1) alpha13_1 beta13_1 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma VL_eq_13_1 (t u : ℝ) :
    Vpoly 13 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 1) alpha13_1 beta13_1 t
      = evalMono2Z 13 VL13_2c ((t + 1)/2) ((u + 1)/2) / (125880542229308334857234446365000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha13_1, beta13_1]
  unfold Vpoly Rpoly Qfun Lfun evalMono2Z VL13_2c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma VL_13_1 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 1) alpha13_1 beta13_1 t ≤ Vpoly 13 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  have h := VL_eq_13_1 t u
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  have hcert := VL2_13_nonneg _ _ hx0 hx1 hy0 hy1
  have h2 : 0 ≤ Vpoly 13 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 1) alpha13_1 beta13_1 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma beta_nonneg_13_1 : 0 ≤ beta13_1 := by unfold beta13_1; norm_num

def alpha13_2 : ℝ := ((31727:ℝ)/100000)
def beta13_2 : ℝ := ((39463:ℝ)/10000)

lemma RL_eq_13_2 (t : ℝ) :
    Rpoly 13 ca cb cd ce t - Lfun (frontLimit 2) alpha13_2 beta13_2 t
      = evalMonoZ 13 RL13_3c ((t + 1)/2) / (251761084458616669714468892730000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha13_2, beta13_2]
  unfold Rpoly Lfun evalMonoZ RL13_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma RL_13_2 : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 2) alpha13_2 beta13_2 t ≤ Rpoly 13 ca cb cd ce t := by
  intro t ht
  have h := RL_eq_13_2 t
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hcert := RL3_13_nonneg _ hx0 hx1
  have h2 : 0 ≤ Rpoly 13 ca cb cd ce t - Lfun (frontLimit 2) alpha13_2 beta13_2 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma VL_eq_13_2 (t u : ℝ) :
    Vpoly 13 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha13_2 beta13_2 t
      = evalMono2Z 13 VL13_3c ((t + 1)/2) ((u + 1)/2) / (251761084458616669714468892730000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha13_2, beta13_2]
  unfold Vpoly Rpoly Qfun Lfun evalMono2Z VL13_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma VL_13_2 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 2) alpha13_2 beta13_2 t ≤ Vpoly 13 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  have h := VL_eq_13_2 t u
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  have hcert := VL3_13_nonneg _ _ hx0 hx1 hy0 hy1
  have h2 : 0 ≤ Vpoly 13 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha13_2 beta13_2 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma beta_nonneg_13_2 : 0 ≤ beta13_2 := by unfold beta13_2; norm_num

lemma VLL_eq_13 (t u : ℝ) :
    Vpoly 13 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha13_2 beta13_2 t
      - Lfun (frontLimit 2) alpha13_2 beta13_2 u
      = evalMono2Z 13 VLL13_3c ((t + 1)/2) ((u + 1)/2) / (125880542229308334857234446365000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha13_2, beta13_2]
  unfold Vpoly Rpoly Qfun Lfun evalMono2Z VLL13_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma VLL_13 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 2) alpha13_2 beta13_2 t + Lfun (frontLimit 2) alpha13_2 beta13_2 u ≤ Vpoly 13 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  have h := VLL_eq_13 t u
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  have hcert := VLL3_13_nonneg _ _ hx0 hx1 hy0 hy1
  have h2 : 0 ≤ Vpoly 13 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha13_2 beta13_2 t - Lfun (frontLimit 2) alpha13_2 beta13_2 u := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma E_eq_13_0 (r : ℝ) :
    Eexpr 13 ca cb cd ce cf cg cj ck cl cm (frontLimit 0) 0 0 r 0
      - frontData 0 10 / 100000 = evalMonoZ 13 Z13_1c ((r - (frontLimit 0))/(1 - (frontLimit 0))) / (18946298873892539423290998437683722145363305093043938120000000000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm]
  unfold Eexpr Rpoly Qfun c1f c2f c3f q8Ref evalMonoZ Z13_1c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit, frontData, Nat.choose]
  norm_num
  ring

lemma E_13_0 : ∀ r ∈ Set.Icc (frontLimit 0) 1,
    frontData 0 10 / 100000 ≤ Eexpr 13 ca cb cd ce cf cg cj ck cl cm (frontLimit 0) 0 0 r 0 := by
  intro r hr
  have h := E_eq_13_0 r
  have htau : (frontLimit 0 : ℝ) = 53/100 := by norm_num [frontLimit]
  have hden : (1 : ℝ) - frontLimit 0 ≠ 0 := by rw [htau]; norm_num
  have hx0 : 0 ≤ (r - (frontLimit 0))/(1 - (frontLimit 0)) := by
    apply div_nonneg (by linarith [hr.1]) (by rw [htau]; norm_num)
  have hx1 : (r - (frontLimit 0))/(1 - (frontLimit 0)) ≤ 1 := by
    rw [div_le_one (by rw [htau]; norm_num)]
    linarith [hr.2]
  have hcert := Z1_13_nonneg _ hx0 hx1
  have h2 : 0 ≤ Eexpr 13 ca cb cd ce cf cg cj ck cl cm (frontLimit 0) 0 0 r 0 - frontData 0 10 / 100000 := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma E_eq_13_1 (r : ℝ) :
    Eexpr 13 ca cb cd ce cf cg cj ck cl cm (frontLimit 1) alpha13_1 beta13_1 r 1
      - frontData 1 10 / 100000 = evalMonoZ 13 Z13_2c ((r - (frontLimit 1))/(1 - (frontLimit 1))) / (151570390991140315386327987501469777162906440744351504960000000000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha13_1, beta13_1, alpha13_2, beta13_2]
  unfold Eexpr Rpoly Qfun c1f c2f c3f q8Ref evalMonoZ Z13_2c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit, frontData, Nat.choose]
  norm_num
  ring

lemma E_13_1 : ∀ r ∈ Set.Icc (frontLimit 1) 1,
    frontData 1 10 / 100000 ≤ Eexpr 13 ca cb cd ce cf cg cj ck cl cm (frontLimit 1) alpha13_1 beta13_1 r 1 := by
  intro r hr
  have h := E_eq_13_1 r
  have htau : (frontLimit 1 : ℝ) = 485/1000 := by norm_num [frontLimit]
  have hden : (1 : ℝ) - frontLimit 1 ≠ 0 := by rw [htau]; norm_num
  have hx0 : 0 ≤ (r - (frontLimit 1))/(1 - (frontLimit 1)) := by
    apply div_nonneg (by linarith [hr.1]) (by rw [htau]; norm_num)
  have hx1 : (r - (frontLimit 1))/(1 - (frontLimit 1)) ≤ 1 := by
    rw [div_le_one (by rw [htau]; norm_num)]
    linarith [hr.2]
  have hcert := Z2_13_nonneg _ hx0 hx1
  have h2 : 0 ≤ Eexpr 13 ca cb cd ce cf cg cj ck cl cm (frontLimit 1) alpha13_1 beta13_1 r 1 - frontData 1 10 / 100000 := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma E_eq_13_2 (r : ℝ) :
    Eexpr 13 ca cb cd ce cf cg cj ck cl cm (frontLimit 2) alpha13_2 beta13_2 r 2
      - frontData 2 10 / 100000 = evalMonoZ 13 Z13_3c ((r - (frontLimit 2))/(1 - (frontLimit 2))) / (151570390991140315386327987501469777162906440744351504960000000000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha13_1, beta13_1, alpha13_2, beta13_2]
  unfold Eexpr Rpoly Qfun c1f c2f c3f q8Ref evalMonoZ Z13_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit, frontData, Nat.choose]
  norm_num
  ring

lemma E_13_2 : ∀ r ∈ Set.Icc (frontLimit 2) 1,
    frontData 2 10 / 100000 ≤ Eexpr 13 ca cb cd ce cf cg cj ck cl cm (frontLimit 2) alpha13_2 beta13_2 r 2 := by
  intro r hr
  have h := E_eq_13_2 r
  have htau : (frontLimit 2 : ℝ) = 465/1000 := by norm_num [frontLimit]
  have hden : (1 : ℝ) - frontLimit 2 ≠ 0 := by rw [htau]; norm_num
  have hx0 : 0 ≤ (r - (frontLimit 2))/(1 - (frontLimit 2)) := by
    apply div_nonneg (by linarith [hr.1]) (by rw [htau]; norm_num)
  have hx1 : (r - (frontLimit 2))/(1 - (frontLimit 2)) ≤ 1 := by
    rw [div_le_one (by rw [htau]; norm_num)]
    linarith [hr.2]
  have hcert := Z3_13_nonneg _ hx0 hx1
  have h2 : 0 ≤ Eexpr 13 ca cb cd ce cf cg cj ck cl cm (frontLimit 2) alpha13_2 beta13_2 r 2 - frontData 2 10 / 100000 := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

end Sphere.Proofs.M412Bridge13
end
