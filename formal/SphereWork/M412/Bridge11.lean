import SphereWork.M412.Reduction
import SphereWork.M412.Cert1D11
import SphereWork.M412.CertV11
import SphereWork.M412.CertVL211
import SphereWork.M412.CertVL311
import SphereWork.M412.CertVLL311

set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
open scoped BigOperators
open Sphere.Tasks Sphere.Proofs.M412Aux Sphere.Proofs.M412Cert Sphere.Work.M412
namespace Sphere.Proofs.M412Bridge11

def ca : ℝ := ((-222605:ℝ)/10^7)
def cb : ℝ := ((2672009:ℝ)/10^7)
def cd : ℝ := ((8277255:ℝ)/10^7)
def ce : ℝ := ((5758714:ℝ)/10^7)
def cf : ℝ := ((235737:ℝ)/10^7)
def cg : ℝ := ((-473174:ℝ)/10^7)
def cj : ℝ := ((-3263103:ℝ)/10^7)
def ck : ℝ := ((-2922162:ℝ)/10^7)
def cl : ℝ := ((20521:ℝ)/10^7)
def cm : ℝ := ((4411060:ℝ)/10^7)

lemma R_eq_11 (t : ℝ) :
    Rpoly 11 ca cb cd ce t = evalMonoZ 11 R11c ((t + 1)/2) / (10754884209432981746954970000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm]
  unfold Rpoly evalMonoZ R11c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num
  ring

lemma V_eq_11 (t u : ℝ) :
    Vpoly 11 ca cb cd ce cf cg cj ck cl cm t u =
      evalMono2Z 11 V11c ((t + 1)/2) ((u + 1)/2) / (5377442104716490873477485000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm]
  unfold Vpoly Rpoly Qfun evalMono2Z V11c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num
  ring

lemma R0_11 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ Rpoly 11 ca cb cd ce t := by
  intro t ht
  rw [R_eq_11 t]
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  exact div_nonneg (R_11_nonneg _ hx0 hx1) (by norm_num)

lemma V0_11 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    0 ≤ Vpoly 11 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  rw [V_eq_11 t u]
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  exact div_nonneg (V_11_nonneg _ _ hx0 hx1 hy0 hy1) (by norm_num)

lemma rpos_11 : 0 < cb / 2 + 3 * ce / 10 ∧ 0 < cd / 2 ∧ 0 < ce / 2 := by
  constructor <;> norm_num [cb, cd, ce] <;> norm_num

def alpha11_1 : ℝ := ((34221:ℝ)/100000)
def beta11_1 : ℝ := ((38173:ℝ)/10000)

lemma RL_eq_11_1 (t : ℝ) :
    Rpoly 11 ca cb cd ce t - Lfun (frontLimit 1) alpha11_1 beta11_1 t
      = evalMonoZ 11 RL11_2c ((t + 1)/2) / (5377442104716490873477485000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha11_1, beta11_1]
  unfold Rpoly Lfun evalMonoZ RL11_2c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma RL_11_1 : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 1) alpha11_1 beta11_1 t ≤ Rpoly 11 ca cb cd ce t := by
  intro t ht
  have h := RL_eq_11_1 t
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hcert := RL2_11_nonneg _ hx0 hx1
  have h2 : 0 ≤ Rpoly 11 ca cb cd ce t - Lfun (frontLimit 1) alpha11_1 beta11_1 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma VL_eq_11_1 (t u : ℝ) :
    Vpoly 11 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 1) alpha11_1 beta11_1 t
      = evalMono2Z 11 VL11_2c ((t + 1)/2) ((u + 1)/2) / (10754884209432981746954970000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha11_1, beta11_1]
  unfold Vpoly Rpoly Qfun Lfun evalMono2Z VL11_2c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma VL_11_1 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 1) alpha11_1 beta11_1 t ≤ Vpoly 11 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  have h := VL_eq_11_1 t u
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  have hcert := VL2_11_nonneg _ _ hx0 hx1 hy0 hy1
  have h2 : 0 ≤ Vpoly 11 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 1) alpha11_1 beta11_1 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma beta_nonneg_11_1 : 0 ≤ beta11_1 := by unfold beta11_1; norm_num

def alpha11_2 : ℝ := ((27229:ℝ)/100000)
def beta11_2 : ℝ := ((31988:ℝ)/10000)

lemma RL_eq_11_2 (t : ℝ) :
    Rpoly 11 ca cb cd ce t - Lfun (frontLimit 2) alpha11_2 beta11_2 t
      = evalMonoZ 11 RL11_3c ((t + 1)/2) / (10754884209432981746954970000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha11_2, beta11_2]
  unfold Rpoly Lfun evalMonoZ RL11_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma RL_11_2 : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 2) alpha11_2 beta11_2 t ≤ Rpoly 11 ca cb cd ce t := by
  intro t ht
  have h := RL_eq_11_2 t
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hcert := RL3_11_nonneg _ hx0 hx1
  have h2 : 0 ≤ Rpoly 11 ca cb cd ce t - Lfun (frontLimit 2) alpha11_2 beta11_2 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma VL_eq_11_2 (t u : ℝ) :
    Vpoly 11 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha11_2 beta11_2 t
      = evalMono2Z 11 VL11_3c ((t + 1)/2) ((u + 1)/2) / (5377442104716490873477485000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha11_2, beta11_2]
  unfold Vpoly Rpoly Qfun Lfun evalMono2Z VL11_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma VL_11_2 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 2) alpha11_2 beta11_2 t ≤ Vpoly 11 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  have h := VL_eq_11_2 t u
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  have hcert := VL3_11_nonneg _ _ hx0 hx1 hy0 hy1
  have h2 : 0 ≤ Vpoly 11 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha11_2 beta11_2 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma beta_nonneg_11_2 : 0 ≤ beta11_2 := by unfold beta11_2; norm_num

lemma VLL_eq_11 (t u : ℝ) :
    Vpoly 11 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha11_2 beta11_2 t
      - Lfun (frontLimit 2) alpha11_2 beta11_2 u
      = evalMono2Z 11 VLL11_3c ((t + 1)/2) ((u + 1)/2) / (5377442104716490873477485000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha11_2, beta11_2]
  unfold Vpoly Rpoly Qfun Lfun evalMono2Z VLL11_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma VLL_11 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 2) alpha11_2 beta11_2 t + Lfun (frontLimit 2) alpha11_2 beta11_2 u ≤ Vpoly 11 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  have h := VLL_eq_11 t u
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  have hcert := VLL3_11_nonneg _ _ hx0 hx1 hy0 hy1
  have h2 : 0 ≤ Vpoly 11 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha11_2 beta11_2 t - Lfun (frontLimit 2) alpha11_2 beta11_2 u := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma E_eq_11_0 (r : ℝ) :
    Eexpr 11 ca cb cd ce cf cg cj ck cl cm (frontLimit 0) 0 0 r 0
      - frontData 0 8 / 100000 = evalMonoZ 11 Z11_1c ((r - (frontLimit 0))/(1 - (frontLimit 0))) / (3434797031987532392522473288902068061282354411510000000000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm]
  unfold Eexpr Rpoly Qfun c1f c2f c3f q8Ref evalMonoZ Z11_1c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit, frontData, Nat.choose]
  norm_num
  ring

lemma E_11_0 : ∀ r ∈ Set.Icc (frontLimit 0) 1,
    frontData 0 8 / 100000 ≤ Eexpr 11 ca cb cd ce cf cg cj ck cl cm (frontLimit 0) 0 0 r 0 := by
  intro r hr
  have h := E_eq_11_0 r
  have htau : (frontLimit 0 : ℝ) = 53/100 := by norm_num [frontLimit]
  have hden : (1 : ℝ) - frontLimit 0 ≠ 0 := by rw [htau]; norm_num
  have hx0 : 0 ≤ (r - (frontLimit 0))/(1 - (frontLimit 0)) := by
    apply div_nonneg (by linarith [hr.1]) (by rw [htau]; norm_num)
  have hx1 : (r - (frontLimit 0))/(1 - (frontLimit 0)) ≤ 1 := by
    rw [div_le_one (by rw [htau]; norm_num)]
    linarith [hr.2]
  have hcert := Z1_11_nonneg _ hx0 hx1
  have h2 : 0 ≤ Eexpr 11 ca cb cd ce cf cg cj ck cl cm (frontLimit 0) 0 0 r 0 - frontData 0 8 / 100000 := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma E_eq_11_1 (r : ℝ) :
    Eexpr 11 ca cb cd ce cf cg cj ck cl cm (frontLimit 1) alpha11_1 beta11_1 r 1
      - frontData 1 8 / 100000 = evalMonoZ 11 Z11_2c ((r - (frontLimit 1))/(1 - (frontLimit 1))) / (13739188127950129570089893155608272245129417646040000000000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha11_1, beta11_1, alpha11_2, beta11_2]
  unfold Eexpr Rpoly Qfun c1f c2f c3f q8Ref evalMonoZ Z11_2c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit, frontData, Nat.choose]
  norm_num
  ring

lemma E_11_1 : ∀ r ∈ Set.Icc (frontLimit 1) 1,
    frontData 1 8 / 100000 ≤ Eexpr 11 ca cb cd ce cf cg cj ck cl cm (frontLimit 1) alpha11_1 beta11_1 r 1 := by
  intro r hr
  have h := E_eq_11_1 r
  have htau : (frontLimit 1 : ℝ) = 485/1000 := by norm_num [frontLimit]
  have hden : (1 : ℝ) - frontLimit 1 ≠ 0 := by rw [htau]; norm_num
  have hx0 : 0 ≤ (r - (frontLimit 1))/(1 - (frontLimit 1)) := by
    apply div_nonneg (by linarith [hr.1]) (by rw [htau]; norm_num)
  have hx1 : (r - (frontLimit 1))/(1 - (frontLimit 1)) ≤ 1 := by
    rw [div_le_one (by rw [htau]; norm_num)]
    linarith [hr.2]
  have hcert := Z2_11_nonneg _ hx0 hx1
  have h2 : 0 ≤ Eexpr 11 ca cb cd ce cf cg cj ck cl cm (frontLimit 1) alpha11_1 beta11_1 r 1 - frontData 1 8 / 100000 := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma E_eq_11_2 (r : ℝ) :
    Eexpr 11 ca cb cd ce cf cg cj ck cl cm (frontLimit 2) alpha11_2 beta11_2 r 2
      - frontData 2 8 / 100000 = evalMonoZ 11 Z11_3c ((r - (frontLimit 2))/(1 - (frontLimit 2))) / (13739188127950129570089893155608272245129417646040000000000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha11_1, beta11_1, alpha11_2, beta11_2]
  unfold Eexpr Rpoly Qfun c1f c2f c3f q8Ref evalMonoZ Z11_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit, frontData, Nat.choose]
  norm_num
  ring

lemma E_11_2 : ∀ r ∈ Set.Icc (frontLimit 2) 1,
    frontData 2 8 / 100000 ≤ Eexpr 11 ca cb cd ce cf cg cj ck cl cm (frontLimit 2) alpha11_2 beta11_2 r 2 := by
  intro r hr
  have h := E_eq_11_2 r
  have htau : (frontLimit 2 : ℝ) = 465/1000 := by norm_num [frontLimit]
  have hden : (1 : ℝ) - frontLimit 2 ≠ 0 := by rw [htau]; norm_num
  have hx0 : 0 ≤ (r - (frontLimit 2))/(1 - (frontLimit 2)) := by
    apply div_nonneg (by linarith [hr.1]) (by rw [htau]; norm_num)
  have hx1 : (r - (frontLimit 2))/(1 - (frontLimit 2)) ≤ 1 := by
    rw [div_le_one (by rw [htau]; norm_num)]
    linarith [hr.2]
  have hcert := Z3_11_nonneg _ hx0 hx1
  have h2 : 0 ≤ Eexpr 11 ca cb cd ce cf cg cj ck cl cm (frontLimit 2) alpha11_2 beta11_2 r 2 - frontData 2 8 / 100000 := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

end Sphere.Proofs.M412Bridge11
end
