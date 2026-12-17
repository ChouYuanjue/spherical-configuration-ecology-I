import SphereWork.M412.Reduction
import SphereWork.M412.Cert1D6
import SphereWork.M412.CertV6
import SphereWork.M412.CertVL26
import SphereWork.M412.CertVL36
import SphereWork.M412.CertVLL36

set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
open scoped BigOperators
open Sphere.Tasks Sphere.Proofs.M412Aux Sphere.Proofs.M412Cert Sphere.Work.M412
namespace Sphere.Proofs.M412Bridge6

def ca : ℝ := ((572854:ℝ)/10^7)
def cb : ℝ := ((5906012:ℝ)/10^7)
def cd : ℝ := ((12710087:ℝ)/10^7)
def ce : ℝ := ((7804641:ℝ)/10^7)
def cf : ℝ := ((261377:ℝ)/10^7)
def cg : ℝ := ((-610752:ℝ)/10^7)
def cj : ℝ := ((-4291523:ℝ)/10^7)
def ck : ℝ := ((-3949083:ℝ)/10^7)
def cl : ℝ := ((-474123:ℝ)/10^7)
def cm : ℝ := ((2701398:ℝ)/10^7)

lemma R_eq_6 (t : ℝ) :
    Rpoly 6 ca cb cd ce t = evalMonoZ 6 R6c ((t + 1)/2) / (64138469034645000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm]
  unfold Rpoly evalMonoZ R6c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num
  ring

lemma V_eq_6 (t u : ℝ) :
    Vpoly 6 ca cb cd ce cf cg cj ck cl cm t u =
      evalMono2Z 6 V6c ((t + 1)/2) ((u + 1)/2) / (128276938069290000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm]
  unfold Vpoly Rpoly Qfun evalMono2Z V6c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num
  ring

lemma R0_6 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ Rpoly 6 ca cb cd ce t := by
  intro t ht
  rw [R_eq_6 t]
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  exact div_nonneg (R_6_nonneg _ hx0 hx1) (by norm_num)

lemma V0_6 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    0 ≤ Vpoly 6 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  rw [V_eq_6 t u]
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  exact div_nonneg (V_6_nonneg _ _ hx0 hx1 hy0 hy1) (by norm_num)

lemma rpos_6 : 0 < cb / 2 + 3 * ce / 10 ∧ 0 < cd / 2 ∧ 0 < ce / 2 := by
  constructor <;> norm_num [cb, cd, ce] <;> norm_num

def alpha6_1 : ℝ := ((10219:ℝ)/100000)
def beta6_1 : ℝ := ((10018:ℝ)/10000)

lemma RL_eq_6_1 (t : ℝ) :
    Rpoly 6 ca cb cd ce t - Lfun (frontLimit 1) alpha6_1 beta6_1 t
      = evalMonoZ 6 RL6_2c ((t + 1)/2) / (64138469034645000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha6_1, beta6_1]
  unfold Rpoly Lfun evalMonoZ RL6_2c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma RL_6_1 : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 1) alpha6_1 beta6_1 t ≤ Rpoly 6 ca cb cd ce t := by
  intro t ht
  have h := RL_eq_6_1 t
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hcert := RL2_6_nonneg _ hx0 hx1
  have h2 : 0 ≤ Rpoly 6 ca cb cd ce t - Lfun (frontLimit 1) alpha6_1 beta6_1 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma VL_eq_6_1 (t u : ℝ) :
    Vpoly 6 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 1) alpha6_1 beta6_1 t
      = evalMono2Z 6 VL6_2c ((t + 1)/2) ((u + 1)/2) / (128276938069290000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha6_1, beta6_1]
  unfold Vpoly Rpoly Qfun Lfun evalMono2Z VL6_2c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma VL_6_1 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 1) alpha6_1 beta6_1 t ≤ Vpoly 6 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  have h := VL_eq_6_1 t u
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  have hcert := VL2_6_nonneg _ _ hx0 hx1 hy0 hy1
  have h2 : 0 ≤ Vpoly 6 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 1) alpha6_1 beta6_1 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma beta_nonneg_6_1 : 0 ≤ beta6_1 := by unfold beta6_1; norm_num

def alpha6_2 : ℝ := ((8347:ℝ)/100000)
def beta6_2 : ℝ := ((8708:ℝ)/10000)

lemma RL_eq_6_2 (t : ℝ) :
    Rpoly 6 ca cb cd ce t - Lfun (frontLimit 2) alpha6_2 beta6_2 t
      = evalMonoZ 6 RL6_3c ((t + 1)/2) / (64138469034645000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha6_2, beta6_2]
  unfold Rpoly Lfun evalMonoZ RL6_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma RL_6_2 : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 2) alpha6_2 beta6_2 t ≤ Rpoly 6 ca cb cd ce t := by
  intro t ht
  have h := RL_eq_6_2 t
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hcert := RL3_6_nonneg _ hx0 hx1
  have h2 : 0 ≤ Rpoly 6 ca cb cd ce t - Lfun (frontLimit 2) alpha6_2 beta6_2 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma VL_eq_6_2 (t u : ℝ) :
    Vpoly 6 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha6_2 beta6_2 t
      = evalMono2Z 6 VL6_3c ((t + 1)/2) ((u + 1)/2) / (128276938069290000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha6_2, beta6_2]
  unfold Vpoly Rpoly Qfun Lfun evalMono2Z VL6_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma VL_6_2 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 2) alpha6_2 beta6_2 t ≤ Vpoly 6 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  have h := VL_eq_6_2 t u
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  have hcert := VL3_6_nonneg _ _ hx0 hx1 hy0 hy1
  have h2 : 0 ≤ Vpoly 6 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha6_2 beta6_2 t := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma beta_nonneg_6_2 : 0 ≤ beta6_2 := by unfold beta6_2; norm_num

lemma VLL_eq_6 (t u : ℝ) :
    Vpoly 6 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha6_2 beta6_2 t
      - Lfun (frontLimit 2) alpha6_2 beta6_2 u
      = evalMono2Z 6 VLL6_3c ((t + 1)/2) ((u + 1)/2) / (128276938069290000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha6_2, beta6_2]
  unfold Vpoly Rpoly Qfun Lfun evalMono2Z VLL6_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit]
  norm_num
  ring

lemma VLL_6 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
    Lfun (frontLimit 2) alpha6_2 beta6_2 t + Lfun (frontLimit 2) alpha6_2 beta6_2 u ≤ Vpoly 6 ca cb cd ce cf cg cj ck cl cm t u := by
  intro t ht u hu
  have h := VLL_eq_6 t u
  have hx0 : 0 ≤ (t + 1)/2 := by linarith [ht.1]
  have hx1 : (t + 1)/2 ≤ 1 := by linarith [ht.2]
  have hy0 : 0 ≤ (u + 1)/2 := by linarith [hu.1]
  have hy1 : (u + 1)/2 ≤ 1 := by linarith [hu.2]
  have hcert := VLL3_6_nonneg _ _ hx0 hx1 hy0 hy1
  have h2 : 0 ≤ Vpoly 6 ca cb cd ce cf cg cj ck cl cm t u - Lfun (frontLimit 2) alpha6_2 beta6_2 t - Lfun (frontLimit 2) alpha6_2 beta6_2 u := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma E_eq_6_0 (r : ℝ) :
    Eexpr 6 ca cb cd ce cf cg cj ck cl cm (frontLimit 0) 0 0 r 0
      - frontData 0 3 / 100000 = evalMonoZ 6 Z6_1c ((r - (frontLimit 0))/(1 - (frontLimit 0))) / (67162723508568226992045592818342120480000000000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm]
  unfold Eexpr Rpoly Qfun c1f c2f c3f q8Ref evalMonoZ Z6_1c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit, frontData, Nat.choose]
  norm_num
  ring

lemma E_6_0 : ∀ r ∈ Set.Icc (frontLimit 0) 1,
    frontData 0 3 / 100000 ≤ Eexpr 6 ca cb cd ce cf cg cj ck cl cm (frontLimit 0) 0 0 r 0 := by
  intro r hr
  have h := E_eq_6_0 r
  have htau : (frontLimit 0 : ℝ) = 53/100 := by norm_num [frontLimit]
  have hden : (1 : ℝ) - frontLimit 0 ≠ 0 := by rw [htau]; norm_num
  have hx0 : 0 ≤ (r - (frontLimit 0))/(1 - (frontLimit 0)) := by
    apply div_nonneg (by linarith [hr.1]) (by rw [htau]; norm_num)
  have hx1 : (r - (frontLimit 0))/(1 - (frontLimit 0)) ≤ 1 := by
    rw [div_le_one (by rw [htau]; norm_num)]
    linarith [hr.2]
  have hcert := Z1_6_nonneg _ hx0 hx1
  have h2 : 0 ≤ Eexpr 6 ca cb cd ce cf cg cj ck cl cm (frontLimit 0) 0 0 r 0 - frontData 0 3 / 100000 := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma E_eq_6_1 (r : ℝ) :
    Eexpr 6 ca cb cd ce cf cg cj ck cl cm (frontLimit 1) alpha6_1 beta6_1 r 1
      - frontData 1 3 / 100000 = evalMonoZ 6 Z6_2c ((r - (frontLimit 1))/(1 - (frontLimit 1))) / (537301788068545815936364742546736963840000000000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha6_1, beta6_1, alpha6_2, beta6_2]
  unfold Eexpr Rpoly Qfun c1f c2f c3f q8Ref evalMonoZ Z6_2c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit, frontData, Nat.choose]
  norm_num
  ring

lemma E_6_1 : ∀ r ∈ Set.Icc (frontLimit 1) 1,
    frontData 1 3 / 100000 ≤ Eexpr 6 ca cb cd ce cf cg cj ck cl cm (frontLimit 1) alpha6_1 beta6_1 r 1 := by
  intro r hr
  have h := E_eq_6_1 r
  have htau : (frontLimit 1 : ℝ) = 485/1000 := by norm_num [frontLimit]
  have hden : (1 : ℝ) - frontLimit 1 ≠ 0 := by rw [htau]; norm_num
  have hx0 : 0 ≤ (r - (frontLimit 1))/(1 - (frontLimit 1)) := by
    apply div_nonneg (by linarith [hr.1]) (by rw [htau]; norm_num)
  have hx1 : (r - (frontLimit 1))/(1 - (frontLimit 1)) ≤ 1 := by
    rw [div_le_one (by rw [htau]; norm_num)]
    linarith [hr.2]
  have hcert := Z2_6_nonneg _ hx0 hx1
  have h2 : 0 ≤ Eexpr 6 ca cb cd ce cf cg cj ck cl cm (frontLimit 1) alpha6_1 beta6_1 r 1 - frontData 1 3 / 100000 := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

lemma E_eq_6_2 (r : ℝ) :
    Eexpr 6 ca cb cd ce cf cg cj ck cl cm (frontLimit 2) alpha6_2 beta6_2 r 2
      - frontData 2 3 / 100000 = evalMonoZ 6 Z6_3c ((r - (frontLimit 2))/(1 - (frontLimit 2))) / (537301788068545815936364742546736963840000000000000 : ℝ) := by
  simp only [ca, cb, cd, ce, cf, cg, cj, ck, cl, cm, alpha6_1, beta6_1, alpha6_2, beta6_2]
  unfold Eexpr Rpoly Qfun c1f c2f c3f q8Ref evalMonoZ Z6_3c sig
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, frontLimit, frontData, Nat.choose]
  norm_num
  ring

lemma E_6_2 : ∀ r ∈ Set.Icc (frontLimit 2) 1,
    frontData 2 3 / 100000 ≤ Eexpr 6 ca cb cd ce cf cg cj ck cl cm (frontLimit 2) alpha6_2 beta6_2 r 2 := by
  intro r hr
  have h := E_eq_6_2 r
  have htau : (frontLimit 2 : ℝ) = 465/1000 := by norm_num [frontLimit]
  have hden : (1 : ℝ) - frontLimit 2 ≠ 0 := by rw [htau]; norm_num
  have hx0 : 0 ≤ (r - (frontLimit 2))/(1 - (frontLimit 2)) := by
    apply div_nonneg (by linarith [hr.1]) (by rw [htau]; norm_num)
  have hx1 : (r - (frontLimit 2))/(1 - (frontLimit 2)) ≤ 1 := by
    rw [div_le_one (by rw [htau]; norm_num)]
    linarith [hr.2]
  have hcert := Z3_6_nonneg _ hx0 hx1
  have h2 : 0 ≤ Eexpr 6 ca cb cd ce cf cg cj ck cl cm (frontLimit 2) alpha6_2 beta6_2 r 2 - frontData 2 3 / 100000 := by
    rw [h]
    exact div_nonneg hcert (by norm_num)
  linarith

end Sphere.Proofs.M412Bridge6
end
