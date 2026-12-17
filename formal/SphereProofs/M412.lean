import SphereTasks.Part1B
import SphereTasks.Part4
import SphereWork.M412.Bridge4
import SphereWork.M412.Bridge5
import SphereWork.M412.Bridge6
import SphereWork.M412.Bridge7
import SphereWork.M412.Bridge8
import SphereWork.M412.Bridge9
import SphereWork.M412.Bridge10
import SphereWork.M412.Bridge11
import SphereWork.M412.Bridge12
import SphereWork.M412.Bridge13
import SphereWork.M412.Bridge14
import SphereWork.M412.Bridge15
import SphereWork.M412.Bridge16

noncomputable section
open scoped BigOperators
open Sphere.Tasks Sphere.Proofs.M412Aux
namespace Sphere.Proofs

set_option maxHeartbeats 0
theorem verifiedM412 (hM408 : M408) (hM405 : M405) (hM121 : M121) (hM122 : M122) : M412 := by
  intro X hX k hmiss j
  fin_cases j
  · dsimp only
    change frontData k 0 / 100000 ≤ (shiftSum X 3 - shiftSum qEight 3) / (1.53 : ℝ) ^ 3
    exact M412_three hM408 hM405 X hX k hmiss
  · dsimp only
    fin_cases k
    · -- n=4, kidx=0
      change frontData 0 1 / 100000 ≤ (shiftSum X 4 - shiftSum qEight 4) / (1.53 : ℝ) ^ 4
      refine reduction_n hM405 hM121 hM122 4 (by norm_num) (by norm_num)
        Sphere.Proofs.M412Bridge4.ca Sphere.Proofs.M412Bridge4.cb Sphere.Proofs.M412Bridge4.cd Sphere.Proofs.M412Bridge4.ce Sphere.Proofs.M412Bridge4.cf Sphere.Proofs.M412Bridge4.cg Sphere.Proofs.M412Bridge4.cj Sphere.Proofs.M412Bridge4.ck Sphere.Proofs.M412Bridge4.cl Sphere.Proofs.M412Bridge4.cm (frontLimit 0) (0:ℝ) (0:ℝ) (frontData 0 1 / 100000) X hX 0
        (by norm_num) Sphere.Proofs.M412Bridge4.rpos_4.1 Sphere.Proofs.M412Bridge4.rpos_4.2.1 Sphere.Proofs.M412Bridge4.rpos_4.2.2
        Sphere.Proofs.M412Bridge4.R0_4 Sphere.Proofs.M412Bridge4.V0_4 (by intro t ht; simpa [Lfun] using Sphere.Proofs.M412Bridge4.R0_4 t ht) (by intro t ht u hu; simpa [Lfun] using Sphere.Proofs.M412Bridge4.V0_4 t ht u hu) (by intro hk; norm_num at hk) Sphere.Proofs.M412Bridge4.E_4_0 rfl hmiss
    · -- n=4, kidx=1
      change frontData 1 1 / 100000 ≤ (shiftSum X 4 - shiftSum qEight 4) / (1.53 : ℝ) ^ 4
      refine reduction_n hM405 hM121 hM122 4 (by norm_num) (by norm_num)
        Sphere.Proofs.M412Bridge4.ca Sphere.Proofs.M412Bridge4.cb Sphere.Proofs.M412Bridge4.cd Sphere.Proofs.M412Bridge4.ce Sphere.Proofs.M412Bridge4.cf Sphere.Proofs.M412Bridge4.cg Sphere.Proofs.M412Bridge4.cj Sphere.Proofs.M412Bridge4.ck Sphere.Proofs.M412Bridge4.cl Sphere.Proofs.M412Bridge4.cm (frontLimit 1) Sphere.Proofs.M412Bridge4.alpha4_1 Sphere.Proofs.M412Bridge4.beta4_1 (frontData 1 1 / 100000) X hX 1
        Sphere.Proofs.M412Bridge4.beta_nonneg_4_1 Sphere.Proofs.M412Bridge4.rpos_4.1 Sphere.Proofs.M412Bridge4.rpos_4.2.1 Sphere.Proofs.M412Bridge4.rpos_4.2.2
        Sphere.Proofs.M412Bridge4.R0_4 Sphere.Proofs.M412Bridge4.V0_4 (Sphere.Proofs.M412Bridge4.RL_4_1) (Sphere.Proofs.M412Bridge4.VL_4_1) (by intro hk; norm_num at hk) Sphere.Proofs.M412Bridge4.E_4_1 rfl hmiss
    · -- n=4, kidx=2
      change frontData 2 1 / 100000 ≤ (shiftSum X 4 - shiftSum qEight 4) / (1.53 : ℝ) ^ 4
      refine reduction_n hM405 hM121 hM122 4 (by norm_num) (by norm_num)
        Sphere.Proofs.M412Bridge4.ca Sphere.Proofs.M412Bridge4.cb Sphere.Proofs.M412Bridge4.cd Sphere.Proofs.M412Bridge4.ce Sphere.Proofs.M412Bridge4.cf Sphere.Proofs.M412Bridge4.cg Sphere.Proofs.M412Bridge4.cj Sphere.Proofs.M412Bridge4.ck Sphere.Proofs.M412Bridge4.cl Sphere.Proofs.M412Bridge4.cm (frontLimit 2) Sphere.Proofs.M412Bridge4.alpha4_2 Sphere.Proofs.M412Bridge4.beta4_2 (frontData 2 1 / 100000) X hX 2
        Sphere.Proofs.M412Bridge4.beta_nonneg_4_2 Sphere.Proofs.M412Bridge4.rpos_4.1 Sphere.Proofs.M412Bridge4.rpos_4.2.1 Sphere.Proofs.M412Bridge4.rpos_4.2.2
        Sphere.Proofs.M412Bridge4.R0_4 Sphere.Proofs.M412Bridge4.V0_4 (Sphere.Proofs.M412Bridge4.RL_4_2) (Sphere.Proofs.M412Bridge4.VL_4_2) (by intro _ t ht u hu; exact Sphere.Proofs.M412Bridge4.VLL_4 t ht u hu) Sphere.Proofs.M412Bridge4.E_4_2 rfl hmiss
  · dsimp only
    fin_cases k
    · -- n=5, kidx=0
      change frontData 0 2 / 100000 ≤ (shiftSum X 5 - shiftSum qEight 5) / (1.53 : ℝ) ^ 5
      refine reduction_n hM405 hM121 hM122 5 (by norm_num) (by norm_num)
        Sphere.Proofs.M412Bridge5.ca Sphere.Proofs.M412Bridge5.cb Sphere.Proofs.M412Bridge5.cd Sphere.Proofs.M412Bridge5.ce Sphere.Proofs.M412Bridge5.cf Sphere.Proofs.M412Bridge5.cg Sphere.Proofs.M412Bridge5.cj Sphere.Proofs.M412Bridge5.ck Sphere.Proofs.M412Bridge5.cl Sphere.Proofs.M412Bridge5.cm (frontLimit 0) (0:ℝ) (0:ℝ) (frontData 0 2 / 100000) X hX 0
        (by norm_num) Sphere.Proofs.M412Bridge5.rpos_5.1 Sphere.Proofs.M412Bridge5.rpos_5.2.1 Sphere.Proofs.M412Bridge5.rpos_5.2.2
        Sphere.Proofs.M412Bridge5.R0_5 Sphere.Proofs.M412Bridge5.V0_5 (by intro t ht; simpa [Lfun] using Sphere.Proofs.M412Bridge5.R0_5 t ht) (by intro t ht u hu; simpa [Lfun] using Sphere.Proofs.M412Bridge5.V0_5 t ht u hu) (by intro hk; norm_num at hk) Sphere.Proofs.M412Bridge5.E_5_0 rfl hmiss
    · -- n=5, kidx=1
      change frontData 1 2 / 100000 ≤ (shiftSum X 5 - shiftSum qEight 5) / (1.53 : ℝ) ^ 5
      refine reduction_n hM405 hM121 hM122 5 (by norm_num) (by norm_num)
        Sphere.Proofs.M412Bridge5.ca Sphere.Proofs.M412Bridge5.cb Sphere.Proofs.M412Bridge5.cd Sphere.Proofs.M412Bridge5.ce Sphere.Proofs.M412Bridge5.cf Sphere.Proofs.M412Bridge5.cg Sphere.Proofs.M412Bridge5.cj Sphere.Proofs.M412Bridge5.ck Sphere.Proofs.M412Bridge5.cl Sphere.Proofs.M412Bridge5.cm (frontLimit 1) Sphere.Proofs.M412Bridge5.alpha5_1 Sphere.Proofs.M412Bridge5.beta5_1 (frontData 1 2 / 100000) X hX 1
        Sphere.Proofs.M412Bridge5.beta_nonneg_5_1 Sphere.Proofs.M412Bridge5.rpos_5.1 Sphere.Proofs.M412Bridge5.rpos_5.2.1 Sphere.Proofs.M412Bridge5.rpos_5.2.2
        Sphere.Proofs.M412Bridge5.R0_5 Sphere.Proofs.M412Bridge5.V0_5 (Sphere.Proofs.M412Bridge5.RL_5_1) (Sphere.Proofs.M412Bridge5.VL_5_1) (by intro hk; norm_num at hk) Sphere.Proofs.M412Bridge5.E_5_1 rfl hmiss
    · -- n=5, kidx=2
      change frontData 2 2 / 100000 ≤ (shiftSum X 5 - shiftSum qEight 5) / (1.53 : ℝ) ^ 5
      refine reduction_n hM405 hM121 hM122 5 (by norm_num) (by norm_num)
        Sphere.Proofs.M412Bridge5.ca Sphere.Proofs.M412Bridge5.cb Sphere.Proofs.M412Bridge5.cd Sphere.Proofs.M412Bridge5.ce Sphere.Proofs.M412Bridge5.cf Sphere.Proofs.M412Bridge5.cg Sphere.Proofs.M412Bridge5.cj Sphere.Proofs.M412Bridge5.ck Sphere.Proofs.M412Bridge5.cl Sphere.Proofs.M412Bridge5.cm (frontLimit 2) Sphere.Proofs.M412Bridge5.alpha5_2 Sphere.Proofs.M412Bridge5.beta5_2 (frontData 2 2 / 100000) X hX 2
        Sphere.Proofs.M412Bridge5.beta_nonneg_5_2 Sphere.Proofs.M412Bridge5.rpos_5.1 Sphere.Proofs.M412Bridge5.rpos_5.2.1 Sphere.Proofs.M412Bridge5.rpos_5.2.2
        Sphere.Proofs.M412Bridge5.R0_5 Sphere.Proofs.M412Bridge5.V0_5 (Sphere.Proofs.M412Bridge5.RL_5_2) (Sphere.Proofs.M412Bridge5.VL_5_2) (by intro _ t ht u hu; exact Sphere.Proofs.M412Bridge5.VLL_5 t ht u hu) Sphere.Proofs.M412Bridge5.E_5_2 rfl hmiss
  · dsimp only
    fin_cases k
    · -- n=6, kidx=0
      change frontData 0 3 / 100000 ≤ (shiftSum X 6 - shiftSum qEight 6) / (1.53 : ℝ) ^ 6
      refine reduction_n hM405 hM121 hM122 6 (by norm_num) (by norm_num)
        Sphere.Proofs.M412Bridge6.ca Sphere.Proofs.M412Bridge6.cb Sphere.Proofs.M412Bridge6.cd Sphere.Proofs.M412Bridge6.ce Sphere.Proofs.M412Bridge6.cf Sphere.Proofs.M412Bridge6.cg Sphere.Proofs.M412Bridge6.cj Sphere.Proofs.M412Bridge6.ck Sphere.Proofs.M412Bridge6.cl Sphere.Proofs.M412Bridge6.cm (frontLimit 0) (0:ℝ) (0:ℝ) (frontData 0 3 / 100000) X hX 0
        (by norm_num) Sphere.Proofs.M412Bridge6.rpos_6.1 Sphere.Proofs.M412Bridge6.rpos_6.2.1 Sphere.Proofs.M412Bridge6.rpos_6.2.2
        Sphere.Proofs.M412Bridge6.R0_6 Sphere.Proofs.M412Bridge6.V0_6 (by intro t ht; simpa [Lfun] using Sphere.Proofs.M412Bridge6.R0_6 t ht) (by intro t ht u hu; simpa [Lfun] using Sphere.Proofs.M412Bridge6.V0_6 t ht u hu) (by intro hk; norm_num at hk) Sphere.Proofs.M412Bridge6.E_6_0 rfl hmiss
    · -- n=6, kidx=1
      change frontData 1 3 / 100000 ≤ (shiftSum X 6 - shiftSum qEight 6) / (1.53 : ℝ) ^ 6
      refine reduction_n hM405 hM121 hM122 6 (by norm_num) (by norm_num)
        Sphere.Proofs.M412Bridge6.ca Sphere.Proofs.M412Bridge6.cb Sphere.Proofs.M412Bridge6.cd Sphere.Proofs.M412Bridge6.ce Sphere.Proofs.M412Bridge6.cf Sphere.Proofs.M412Bridge6.cg Sphere.Proofs.M412Bridge6.cj Sphere.Proofs.M412Bridge6.ck Sphere.Proofs.M412Bridge6.cl Sphere.Proofs.M412Bridge6.cm (frontLimit 1) Sphere.Proofs.M412Bridge6.alpha6_1 Sphere.Proofs.M412Bridge6.beta6_1 (frontData 1 3 / 100000) X hX 1
        Sphere.Proofs.M412Bridge6.beta_nonneg_6_1 Sphere.Proofs.M412Bridge6.rpos_6.1 Sphere.Proofs.M412Bridge6.rpos_6.2.1 Sphere.Proofs.M412Bridge6.rpos_6.2.2
        Sphere.Proofs.M412Bridge6.R0_6 Sphere.Proofs.M412Bridge6.V0_6 (Sphere.Proofs.M412Bridge6.RL_6_1) (Sphere.Proofs.M412Bridge6.VL_6_1) (by intro hk; norm_num at hk) Sphere.Proofs.M412Bridge6.E_6_1 rfl hmiss
    · -- n=6, kidx=2
      change frontData 2 3 / 100000 ≤ (shiftSum X 6 - shiftSum qEight 6) / (1.53 : ℝ) ^ 6
      refine reduction_n hM405 hM121 hM122 6 (by norm_num) (by norm_num)
        Sphere.Proofs.M412Bridge6.ca Sphere.Proofs.M412Bridge6.cb Sphere.Proofs.M412Bridge6.cd Sphere.Proofs.M412Bridge6.ce Sphere.Proofs.M412Bridge6.cf Sphere.Proofs.M412Bridge6.cg Sphere.Proofs.M412Bridge6.cj Sphere.Proofs.M412Bridge6.ck Sphere.Proofs.M412Bridge6.cl Sphere.Proofs.M412Bridge6.cm (frontLimit 2) Sphere.Proofs.M412Bridge6.alpha6_2 Sphere.Proofs.M412Bridge6.beta6_2 (frontData 2 3 / 100000) X hX 2
        Sphere.Proofs.M412Bridge6.beta_nonneg_6_2 Sphere.Proofs.M412Bridge6.rpos_6.1 Sphere.Proofs.M412Bridge6.rpos_6.2.1 Sphere.Proofs.M412Bridge6.rpos_6.2.2
        Sphere.Proofs.M412Bridge6.R0_6 Sphere.Proofs.M412Bridge6.V0_6 (Sphere.Proofs.M412Bridge6.RL_6_2) (Sphere.Proofs.M412Bridge6.VL_6_2) (by intro _ t ht u hu; exact Sphere.Proofs.M412Bridge6.VLL_6 t ht u hu) Sphere.Proofs.M412Bridge6.E_6_2 rfl hmiss
  · dsimp only
    fin_cases k
    · -- n=7, kidx=0
      change frontData 0 4 / 100000 ≤ (shiftSum X 7 - shiftSum qEight 7) / (1.53 : ℝ) ^ 7
      refine reduction_n hM405 hM121 hM122 7 (by norm_num) (by norm_num)
        Sphere.Proofs.M412Bridge7.ca Sphere.Proofs.M412Bridge7.cb Sphere.Proofs.M412Bridge7.cd Sphere.Proofs.M412Bridge7.ce Sphere.Proofs.M412Bridge7.cf Sphere.Proofs.M412Bridge7.cg Sphere.Proofs.M412Bridge7.cj Sphere.Proofs.M412Bridge7.ck Sphere.Proofs.M412Bridge7.cl Sphere.Proofs.M412Bridge7.cm (frontLimit 0) (0:ℝ) (0:ℝ) (frontData 0 4 / 100000) X hX 0
        (by norm_num) Sphere.Proofs.M412Bridge7.rpos_7.1 Sphere.Proofs.M412Bridge7.rpos_7.2.1 Sphere.Proofs.M412Bridge7.rpos_7.2.2
        Sphere.Proofs.M412Bridge7.R0_7 Sphere.Proofs.M412Bridge7.V0_7 (by intro t ht; simpa [Lfun] using Sphere.Proofs.M412Bridge7.R0_7 t ht) (by intro t ht u hu; simpa [Lfun] using Sphere.Proofs.M412Bridge7.V0_7 t ht u hu) (by intro hk; norm_num at hk) Sphere.Proofs.M412Bridge7.E_7_0 rfl hmiss
    · -- n=7, kidx=1
      change frontData 1 4 / 100000 ≤ (shiftSum X 7 - shiftSum qEight 7) / (1.53 : ℝ) ^ 7
      refine reduction_n hM405 hM121 hM122 7 (by norm_num) (by norm_num)
        Sphere.Proofs.M412Bridge7.ca Sphere.Proofs.M412Bridge7.cb Sphere.Proofs.M412Bridge7.cd Sphere.Proofs.M412Bridge7.ce Sphere.Proofs.M412Bridge7.cf Sphere.Proofs.M412Bridge7.cg Sphere.Proofs.M412Bridge7.cj Sphere.Proofs.M412Bridge7.ck Sphere.Proofs.M412Bridge7.cl Sphere.Proofs.M412Bridge7.cm (frontLimit 1) Sphere.Proofs.M412Bridge7.alpha7_1 Sphere.Proofs.M412Bridge7.beta7_1 (frontData 1 4 / 100000) X hX 1
        Sphere.Proofs.M412Bridge7.beta_nonneg_7_1 Sphere.Proofs.M412Bridge7.rpos_7.1 Sphere.Proofs.M412Bridge7.rpos_7.2.1 Sphere.Proofs.M412Bridge7.rpos_7.2.2
        Sphere.Proofs.M412Bridge7.R0_7 Sphere.Proofs.M412Bridge7.V0_7 (Sphere.Proofs.M412Bridge7.RL_7_1) (Sphere.Proofs.M412Bridge7.VL_7_1) (by intro hk; norm_num at hk) Sphere.Proofs.M412Bridge7.E_7_1 rfl hmiss
    · -- n=7, kidx=2
      change frontData 2 4 / 100000 ≤ (shiftSum X 7 - shiftSum qEight 7) / (1.53 : ℝ) ^ 7
      refine reduction_n hM405 hM121 hM122 7 (by norm_num) (by norm_num)
        Sphere.Proofs.M412Bridge7.ca Sphere.Proofs.M412Bridge7.cb Sphere.Proofs.M412Bridge7.cd Sphere.Proofs.M412Bridge7.ce Sphere.Proofs.M412Bridge7.cf Sphere.Proofs.M412Bridge7.cg Sphere.Proofs.M412Bridge7.cj Sphere.Proofs.M412Bridge7.ck Sphere.Proofs.M412Bridge7.cl Sphere.Proofs.M412Bridge7.cm (frontLimit 2) Sphere.Proofs.M412Bridge7.alpha7_2 Sphere.Proofs.M412Bridge7.beta7_2 (frontData 2 4 / 100000) X hX 2
        Sphere.Proofs.M412Bridge7.beta_nonneg_7_2 Sphere.Proofs.M412Bridge7.rpos_7.1 Sphere.Proofs.M412Bridge7.rpos_7.2.1 Sphere.Proofs.M412Bridge7.rpos_7.2.2
        Sphere.Proofs.M412Bridge7.R0_7 Sphere.Proofs.M412Bridge7.V0_7 (Sphere.Proofs.M412Bridge7.RL_7_2) (Sphere.Proofs.M412Bridge7.VL_7_2) (by intro _ t ht u hu; exact Sphere.Proofs.M412Bridge7.VLL_7 t ht u hu) Sphere.Proofs.M412Bridge7.E_7_2 rfl hmiss
  · dsimp only
    fin_cases k
    · -- n=8, kidx=0
      change frontData 0 5 / 100000 ≤ (shiftSum X 8 - shiftSum qEight 8) / (1.53 : ℝ) ^ 8
      refine reduction_n hM405 hM121 hM122 8 (by norm_num) (by norm_num)
        Sphere.Proofs.M412Bridge8.ca Sphere.Proofs.M412Bridge8.cb Sphere.Proofs.M412Bridge8.cd Sphere.Proofs.M412Bridge8.ce Sphere.Proofs.M412Bridge8.cf Sphere.Proofs.M412Bridge8.cg Sphere.Proofs.M412Bridge8.cj Sphere.Proofs.M412Bridge8.ck Sphere.Proofs.M412Bridge8.cl Sphere.Proofs.M412Bridge8.cm (frontLimit 0) (0:ℝ) (0:ℝ) (frontData 0 5 / 100000) X hX 0
        (by norm_num) Sphere.Proofs.M412Bridge8.rpos_8.1 Sphere.Proofs.M412Bridge8.rpos_8.2.1 Sphere.Proofs.M412Bridge8.rpos_8.2.2
        Sphere.Proofs.M412Bridge8.R0_8 Sphere.Proofs.M412Bridge8.V0_8 (by intro t ht; simpa [Lfun] using Sphere.Proofs.M412Bridge8.R0_8 t ht) (by intro t ht u hu; simpa [Lfun] using Sphere.Proofs.M412Bridge8.V0_8 t ht u hu) (by intro hk; norm_num at hk) Sphere.Proofs.M412Bridge8.E_8_0 rfl hmiss
    · -- n=8, kidx=1
      change frontData 1 5 / 100000 ≤ (shiftSum X 8 - shiftSum qEight 8) / (1.53 : ℝ) ^ 8
      refine reduction_n hM405 hM121 hM122 8 (by norm_num) (by norm_num)
        Sphere.Proofs.M412Bridge8.ca Sphere.Proofs.M412Bridge8.cb Sphere.Proofs.M412Bridge8.cd Sphere.Proofs.M412Bridge8.ce Sphere.Proofs.M412Bridge8.cf Sphere.Proofs.M412Bridge8.cg Sphere.Proofs.M412Bridge8.cj Sphere.Proofs.M412Bridge8.ck Sphere.Proofs.M412Bridge8.cl Sphere.Proofs.M412Bridge8.cm (frontLimit 1) Sphere.Proofs.M412Bridge8.alpha8_1 Sphere.Proofs.M412Bridge8.beta8_1 (frontData 1 5 / 100000) X hX 1
        Sphere.Proofs.M412Bridge8.beta_nonneg_8_1 Sphere.Proofs.M412Bridge8.rpos_8.1 Sphere.Proofs.M412Bridge8.rpos_8.2.1 Sphere.Proofs.M412Bridge8.rpos_8.2.2
        Sphere.Proofs.M412Bridge8.R0_8 Sphere.Proofs.M412Bridge8.V0_8 (Sphere.Proofs.M412Bridge8.RL_8_1) (Sphere.Proofs.M412Bridge8.VL_8_1) (by intro hk; norm_num at hk) Sphere.Proofs.M412Bridge8.E_8_1 rfl hmiss
    · -- n=8, kidx=2
      change frontData 2 5 / 100000 ≤ (shiftSum X 8 - shiftSum qEight 8) / (1.53 : ℝ) ^ 8
      refine reduction_n hM405 hM121 hM122 8 (by norm_num) (by norm_num)
        Sphere.Proofs.M412Bridge8.ca Sphere.Proofs.M412Bridge8.cb Sphere.Proofs.M412Bridge8.cd Sphere.Proofs.M412Bridge8.ce Sphere.Proofs.M412Bridge8.cf Sphere.Proofs.M412Bridge8.cg Sphere.Proofs.M412Bridge8.cj Sphere.Proofs.M412Bridge8.ck Sphere.Proofs.M412Bridge8.cl Sphere.Proofs.M412Bridge8.cm (frontLimit 2) Sphere.Proofs.M412Bridge8.alpha8_2 Sphere.Proofs.M412Bridge8.beta8_2 (frontData 2 5 / 100000) X hX 2
        Sphere.Proofs.M412Bridge8.beta_nonneg_8_2 Sphere.Proofs.M412Bridge8.rpos_8.1 Sphere.Proofs.M412Bridge8.rpos_8.2.1 Sphere.Proofs.M412Bridge8.rpos_8.2.2
        Sphere.Proofs.M412Bridge8.R0_8 Sphere.Proofs.M412Bridge8.V0_8 (Sphere.Proofs.M412Bridge8.RL_8_2) (Sphere.Proofs.M412Bridge8.VL_8_2) (by intro _ t ht u hu; exact Sphere.Proofs.M412Bridge8.VLL_8 t ht u hu) Sphere.Proofs.M412Bridge8.E_8_2 rfl hmiss
  · dsimp only
    fin_cases k
    · -- n=9, kidx=0
      change frontData 0 6 / 100000 ≤ (shiftSum X 9 - shiftSum qEight 9) / (1.53 : ℝ) ^ 9
      refine reduction_n hM405 hM121 hM122 9 (by norm_num) (by norm_num)
        Sphere.Proofs.M412Bridge9.ca Sphere.Proofs.M412Bridge9.cb Sphere.Proofs.M412Bridge9.cd Sphere.Proofs.M412Bridge9.ce Sphere.Proofs.M412Bridge9.cf Sphere.Proofs.M412Bridge9.cg Sphere.Proofs.M412Bridge9.cj Sphere.Proofs.M412Bridge9.ck Sphere.Proofs.M412Bridge9.cl Sphere.Proofs.M412Bridge9.cm (frontLimit 0) (0:ℝ) (0:ℝ) (frontData 0 6 / 100000) X hX 0
        (by norm_num) Sphere.Proofs.M412Bridge9.rpos_9.1 Sphere.Proofs.M412Bridge9.rpos_9.2.1 Sphere.Proofs.M412Bridge9.rpos_9.2.2
        Sphere.Proofs.M412Bridge9.R0_9 Sphere.Proofs.M412Bridge9.V0_9 (by intro t ht; simpa [Lfun] using Sphere.Proofs.M412Bridge9.R0_9 t ht) (by intro t ht u hu; simpa [Lfun] using Sphere.Proofs.M412Bridge9.V0_9 t ht u hu) (by intro hk; norm_num at hk) Sphere.Proofs.M412Bridge9.E_9_0 rfl hmiss
    · -- n=9, kidx=1
      change frontData 1 6 / 100000 ≤ (shiftSum X 9 - shiftSum qEight 9) / (1.53 : ℝ) ^ 9
      refine reduction_n hM405 hM121 hM122 9 (by norm_num) (by norm_num)
        Sphere.Proofs.M412Bridge9.ca Sphere.Proofs.M412Bridge9.cb Sphere.Proofs.M412Bridge9.cd Sphere.Proofs.M412Bridge9.ce Sphere.Proofs.M412Bridge9.cf Sphere.Proofs.M412Bridge9.cg Sphere.Proofs.M412Bridge9.cj Sphere.Proofs.M412Bridge9.ck Sphere.Proofs.M412Bridge9.cl Sphere.Proofs.M412Bridge9.cm (frontLimit 1) Sphere.Proofs.M412Bridge9.alpha9_1 Sphere.Proofs.M412Bridge9.beta9_1 (frontData 1 6 / 100000) X hX 1
        Sphere.Proofs.M412Bridge9.beta_nonneg_9_1 Sphere.Proofs.M412Bridge9.rpos_9.1 Sphere.Proofs.M412Bridge9.rpos_9.2.1 Sphere.Proofs.M412Bridge9.rpos_9.2.2
        Sphere.Proofs.M412Bridge9.R0_9 Sphere.Proofs.M412Bridge9.V0_9 (Sphere.Proofs.M412Bridge9.RL_9_1) (Sphere.Proofs.M412Bridge9.VL_9_1) (by intro hk; norm_num at hk) Sphere.Proofs.M412Bridge9.E_9_1 rfl hmiss
    · -- n=9, kidx=2
      change frontData 2 6 / 100000 ≤ (shiftSum X 9 - shiftSum qEight 9) / (1.53 : ℝ) ^ 9
      refine reduction_n hM405 hM121 hM122 9 (by norm_num) (by norm_num)
        Sphere.Proofs.M412Bridge9.ca Sphere.Proofs.M412Bridge9.cb Sphere.Proofs.M412Bridge9.cd Sphere.Proofs.M412Bridge9.ce Sphere.Proofs.M412Bridge9.cf Sphere.Proofs.M412Bridge9.cg Sphere.Proofs.M412Bridge9.cj Sphere.Proofs.M412Bridge9.ck Sphere.Proofs.M412Bridge9.cl Sphere.Proofs.M412Bridge9.cm (frontLimit 2) Sphere.Proofs.M412Bridge9.alpha9_2 Sphere.Proofs.M412Bridge9.beta9_2 (frontData 2 6 / 100000) X hX 2
        Sphere.Proofs.M412Bridge9.beta_nonneg_9_2 Sphere.Proofs.M412Bridge9.rpos_9.1 Sphere.Proofs.M412Bridge9.rpos_9.2.1 Sphere.Proofs.M412Bridge9.rpos_9.2.2
        Sphere.Proofs.M412Bridge9.R0_9 Sphere.Proofs.M412Bridge9.V0_9 (Sphere.Proofs.M412Bridge9.RL_9_2) (Sphere.Proofs.M412Bridge9.VL_9_2) (by intro _ t ht u hu; exact Sphere.Proofs.M412Bridge9.VLL_9 t ht u hu) Sphere.Proofs.M412Bridge9.E_9_2 rfl hmiss
  · dsimp only
    fin_cases k
    · -- n=10, kidx=0
      change frontData 0 7 / 100000 ≤ (shiftSum X 10 - shiftSum qEight 10) / (1.53 : ℝ) ^ 10
      refine reduction_n hM405 hM121 hM122 10 (by norm_num) (by norm_num)
        Sphere.Proofs.M412Bridge10.ca Sphere.Proofs.M412Bridge10.cb Sphere.Proofs.M412Bridge10.cd Sphere.Proofs.M412Bridge10.ce Sphere.Proofs.M412Bridge10.cf Sphere.Proofs.M412Bridge10.cg Sphere.Proofs.M412Bridge10.cj Sphere.Proofs.M412Bridge10.ck Sphere.Proofs.M412Bridge10.cl Sphere.Proofs.M412Bridge10.cm (frontLimit 0) (0:ℝ) (0:ℝ) (frontData 0 7 / 100000) X hX 0
        (by norm_num) Sphere.Proofs.M412Bridge10.rpos_10.1 Sphere.Proofs.M412Bridge10.rpos_10.2.1 Sphere.Proofs.M412Bridge10.rpos_10.2.2
        Sphere.Proofs.M412Bridge10.R0_10 Sphere.Proofs.M412Bridge10.V0_10 (by intro t ht; simpa [Lfun] using Sphere.Proofs.M412Bridge10.R0_10 t ht) (by intro t ht u hu; simpa [Lfun] using Sphere.Proofs.M412Bridge10.V0_10 t ht u hu) (by intro hk; norm_num at hk) Sphere.Proofs.M412Bridge10.E_10_0 rfl hmiss
    · -- n=10, kidx=1
      change frontData 1 7 / 100000 ≤ (shiftSum X 10 - shiftSum qEight 10) / (1.53 : ℝ) ^ 10
      refine reduction_n hM405 hM121 hM122 10 (by norm_num) (by norm_num)
        Sphere.Proofs.M412Bridge10.ca Sphere.Proofs.M412Bridge10.cb Sphere.Proofs.M412Bridge10.cd Sphere.Proofs.M412Bridge10.ce Sphere.Proofs.M412Bridge10.cf Sphere.Proofs.M412Bridge10.cg Sphere.Proofs.M412Bridge10.cj Sphere.Proofs.M412Bridge10.ck Sphere.Proofs.M412Bridge10.cl Sphere.Proofs.M412Bridge10.cm (frontLimit 1) Sphere.Proofs.M412Bridge10.alpha10_1 Sphere.Proofs.M412Bridge10.beta10_1 (frontData 1 7 / 100000) X hX 1
        Sphere.Proofs.M412Bridge10.beta_nonneg_10_1 Sphere.Proofs.M412Bridge10.rpos_10.1 Sphere.Proofs.M412Bridge10.rpos_10.2.1 Sphere.Proofs.M412Bridge10.rpos_10.2.2
        Sphere.Proofs.M412Bridge10.R0_10 Sphere.Proofs.M412Bridge10.V0_10 (Sphere.Proofs.M412Bridge10.RL_10_1) (Sphere.Proofs.M412Bridge10.VL_10_1) (by intro hk; norm_num at hk) Sphere.Proofs.M412Bridge10.E_10_1 rfl hmiss
    · -- n=10, kidx=2
      change frontData 2 7 / 100000 ≤ (shiftSum X 10 - shiftSum qEight 10) / (1.53 : ℝ) ^ 10
      refine reduction_n hM405 hM121 hM122 10 (by norm_num) (by norm_num)
        Sphere.Proofs.M412Bridge10.ca Sphere.Proofs.M412Bridge10.cb Sphere.Proofs.M412Bridge10.cd Sphere.Proofs.M412Bridge10.ce Sphere.Proofs.M412Bridge10.cf Sphere.Proofs.M412Bridge10.cg Sphere.Proofs.M412Bridge10.cj Sphere.Proofs.M412Bridge10.ck Sphere.Proofs.M412Bridge10.cl Sphere.Proofs.M412Bridge10.cm (frontLimit 2) Sphere.Proofs.M412Bridge10.alpha10_2 Sphere.Proofs.M412Bridge10.beta10_2 (frontData 2 7 / 100000) X hX 2
        Sphere.Proofs.M412Bridge10.beta_nonneg_10_2 Sphere.Proofs.M412Bridge10.rpos_10.1 Sphere.Proofs.M412Bridge10.rpos_10.2.1 Sphere.Proofs.M412Bridge10.rpos_10.2.2
        Sphere.Proofs.M412Bridge10.R0_10 Sphere.Proofs.M412Bridge10.V0_10 (Sphere.Proofs.M412Bridge10.RL_10_2) (Sphere.Proofs.M412Bridge10.VL_10_2) (by intro _ t ht u hu; exact Sphere.Proofs.M412Bridge10.VLL_10 t ht u hu) Sphere.Proofs.M412Bridge10.E_10_2 rfl hmiss
  · dsimp only
    fin_cases k
    · -- n=11, kidx=0
      change frontData 0 8 / 100000 ≤ (shiftSum X 11 - shiftSum qEight 11) / (1.53 : ℝ) ^ 11
      refine reduction_n hM405 hM121 hM122 11 (by norm_num) (by norm_num)
        Sphere.Proofs.M412Bridge11.ca Sphere.Proofs.M412Bridge11.cb Sphere.Proofs.M412Bridge11.cd Sphere.Proofs.M412Bridge11.ce Sphere.Proofs.M412Bridge11.cf Sphere.Proofs.M412Bridge11.cg Sphere.Proofs.M412Bridge11.cj Sphere.Proofs.M412Bridge11.ck Sphere.Proofs.M412Bridge11.cl Sphere.Proofs.M412Bridge11.cm (frontLimit 0) (0:ℝ) (0:ℝ) (frontData 0 8 / 100000) X hX 0
        (by norm_num) Sphere.Proofs.M412Bridge11.rpos_11.1 Sphere.Proofs.M412Bridge11.rpos_11.2.1 Sphere.Proofs.M412Bridge11.rpos_11.2.2
        Sphere.Proofs.M412Bridge11.R0_11 Sphere.Proofs.M412Bridge11.V0_11 (by intro t ht; simpa [Lfun] using Sphere.Proofs.M412Bridge11.R0_11 t ht) (by intro t ht u hu; simpa [Lfun] using Sphere.Proofs.M412Bridge11.V0_11 t ht u hu) (by intro hk; norm_num at hk) Sphere.Proofs.M412Bridge11.E_11_0 rfl hmiss
    · -- n=11, kidx=1
      change frontData 1 8 / 100000 ≤ (shiftSum X 11 - shiftSum qEight 11) / (1.53 : ℝ) ^ 11
      refine reduction_n hM405 hM121 hM122 11 (by norm_num) (by norm_num)
        Sphere.Proofs.M412Bridge11.ca Sphere.Proofs.M412Bridge11.cb Sphere.Proofs.M412Bridge11.cd Sphere.Proofs.M412Bridge11.ce Sphere.Proofs.M412Bridge11.cf Sphere.Proofs.M412Bridge11.cg Sphere.Proofs.M412Bridge11.cj Sphere.Proofs.M412Bridge11.ck Sphere.Proofs.M412Bridge11.cl Sphere.Proofs.M412Bridge11.cm (frontLimit 1) Sphere.Proofs.M412Bridge11.alpha11_1 Sphere.Proofs.M412Bridge11.beta11_1 (frontData 1 8 / 100000) X hX 1
        Sphere.Proofs.M412Bridge11.beta_nonneg_11_1 Sphere.Proofs.M412Bridge11.rpos_11.1 Sphere.Proofs.M412Bridge11.rpos_11.2.1 Sphere.Proofs.M412Bridge11.rpos_11.2.2
        Sphere.Proofs.M412Bridge11.R0_11 Sphere.Proofs.M412Bridge11.V0_11 (Sphere.Proofs.M412Bridge11.RL_11_1) (Sphere.Proofs.M412Bridge11.VL_11_1) (by intro hk; norm_num at hk) Sphere.Proofs.M412Bridge11.E_11_1 rfl hmiss
    · -- n=11, kidx=2
      change frontData 2 8 / 100000 ≤ (shiftSum X 11 - shiftSum qEight 11) / (1.53 : ℝ) ^ 11
      refine reduction_n hM405 hM121 hM122 11 (by norm_num) (by norm_num)
        Sphere.Proofs.M412Bridge11.ca Sphere.Proofs.M412Bridge11.cb Sphere.Proofs.M412Bridge11.cd Sphere.Proofs.M412Bridge11.ce Sphere.Proofs.M412Bridge11.cf Sphere.Proofs.M412Bridge11.cg Sphere.Proofs.M412Bridge11.cj Sphere.Proofs.M412Bridge11.ck Sphere.Proofs.M412Bridge11.cl Sphere.Proofs.M412Bridge11.cm (frontLimit 2) Sphere.Proofs.M412Bridge11.alpha11_2 Sphere.Proofs.M412Bridge11.beta11_2 (frontData 2 8 / 100000) X hX 2
        Sphere.Proofs.M412Bridge11.beta_nonneg_11_2 Sphere.Proofs.M412Bridge11.rpos_11.1 Sphere.Proofs.M412Bridge11.rpos_11.2.1 Sphere.Proofs.M412Bridge11.rpos_11.2.2
        Sphere.Proofs.M412Bridge11.R0_11 Sphere.Proofs.M412Bridge11.V0_11 (Sphere.Proofs.M412Bridge11.RL_11_2) (Sphere.Proofs.M412Bridge11.VL_11_2) (by intro _ t ht u hu; exact Sphere.Proofs.M412Bridge11.VLL_11 t ht u hu) Sphere.Proofs.M412Bridge11.E_11_2 rfl hmiss
  · dsimp only
    fin_cases k
    · -- n=12, kidx=0
      change frontData 0 9 / 100000 ≤ (shiftSum X 12 - shiftSum qEight 12) / (1.53 : ℝ) ^ 12
      refine reduction_n hM405 hM121 hM122 12 (by norm_num) (by norm_num)
        Sphere.Proofs.M412Bridge12.ca Sphere.Proofs.M412Bridge12.cb Sphere.Proofs.M412Bridge12.cd Sphere.Proofs.M412Bridge12.ce Sphere.Proofs.M412Bridge12.cf Sphere.Proofs.M412Bridge12.cg Sphere.Proofs.M412Bridge12.cj Sphere.Proofs.M412Bridge12.ck Sphere.Proofs.M412Bridge12.cl Sphere.Proofs.M412Bridge12.cm (frontLimit 0) (0:ℝ) (0:ℝ) (frontData 0 9 / 100000) X hX 0
        (by norm_num) Sphere.Proofs.M412Bridge12.rpos_12.1 Sphere.Proofs.M412Bridge12.rpos_12.2.1 Sphere.Proofs.M412Bridge12.rpos_12.2.2
        Sphere.Proofs.M412Bridge12.R0_12 Sphere.Proofs.M412Bridge12.V0_12 (by intro t ht; simpa [Lfun] using Sphere.Proofs.M412Bridge12.R0_12 t ht) (by intro t ht u hu; simpa [Lfun] using Sphere.Proofs.M412Bridge12.V0_12 t ht u hu) (by intro hk; norm_num at hk) Sphere.Proofs.M412Bridge12.E_12_0 rfl hmiss
    · -- n=12, kidx=1
      change frontData 1 9 / 100000 ≤ (shiftSum X 12 - shiftSum qEight 12) / (1.53 : ℝ) ^ 12
      refine reduction_n hM405 hM121 hM122 12 (by norm_num) (by norm_num)
        Sphere.Proofs.M412Bridge12.ca Sphere.Proofs.M412Bridge12.cb Sphere.Proofs.M412Bridge12.cd Sphere.Proofs.M412Bridge12.ce Sphere.Proofs.M412Bridge12.cf Sphere.Proofs.M412Bridge12.cg Sphere.Proofs.M412Bridge12.cj Sphere.Proofs.M412Bridge12.ck Sphere.Proofs.M412Bridge12.cl Sphere.Proofs.M412Bridge12.cm (frontLimit 1) Sphere.Proofs.M412Bridge12.alpha12_1 Sphere.Proofs.M412Bridge12.beta12_1 (frontData 1 9 / 100000) X hX 1
        Sphere.Proofs.M412Bridge12.beta_nonneg_12_1 Sphere.Proofs.M412Bridge12.rpos_12.1 Sphere.Proofs.M412Bridge12.rpos_12.2.1 Sphere.Proofs.M412Bridge12.rpos_12.2.2
        Sphere.Proofs.M412Bridge12.R0_12 Sphere.Proofs.M412Bridge12.V0_12 (Sphere.Proofs.M412Bridge12.RL_12_1) (Sphere.Proofs.M412Bridge12.VL_12_1) (by intro hk; norm_num at hk) Sphere.Proofs.M412Bridge12.E_12_1 rfl hmiss
    · -- n=12, kidx=2
      change frontData 2 9 / 100000 ≤ (shiftSum X 12 - shiftSum qEight 12) / (1.53 : ℝ) ^ 12
      refine reduction_n hM405 hM121 hM122 12 (by norm_num) (by norm_num)
        Sphere.Proofs.M412Bridge12.ca Sphere.Proofs.M412Bridge12.cb Sphere.Proofs.M412Bridge12.cd Sphere.Proofs.M412Bridge12.ce Sphere.Proofs.M412Bridge12.cf Sphere.Proofs.M412Bridge12.cg Sphere.Proofs.M412Bridge12.cj Sphere.Proofs.M412Bridge12.ck Sphere.Proofs.M412Bridge12.cl Sphere.Proofs.M412Bridge12.cm (frontLimit 2) Sphere.Proofs.M412Bridge12.alpha12_2 Sphere.Proofs.M412Bridge12.beta12_2 (frontData 2 9 / 100000) X hX 2
        Sphere.Proofs.M412Bridge12.beta_nonneg_12_2 Sphere.Proofs.M412Bridge12.rpos_12.1 Sphere.Proofs.M412Bridge12.rpos_12.2.1 Sphere.Proofs.M412Bridge12.rpos_12.2.2
        Sphere.Proofs.M412Bridge12.R0_12 Sphere.Proofs.M412Bridge12.V0_12 (Sphere.Proofs.M412Bridge12.RL_12_2) (Sphere.Proofs.M412Bridge12.VL_12_2) (by intro _ t ht u hu; exact Sphere.Proofs.M412Bridge12.VLL_12 t ht u hu) Sphere.Proofs.M412Bridge12.E_12_2 rfl hmiss
  · dsimp only
    fin_cases k
    · -- n=13, kidx=0
      change frontData 0 10 / 100000 ≤ (shiftSum X 13 - shiftSum qEight 13) / (1.53 : ℝ) ^ 13
      refine reduction_n hM405 hM121 hM122 13 (by norm_num) (by norm_num)
        Sphere.Proofs.M412Bridge13.ca Sphere.Proofs.M412Bridge13.cb Sphere.Proofs.M412Bridge13.cd Sphere.Proofs.M412Bridge13.ce Sphere.Proofs.M412Bridge13.cf Sphere.Proofs.M412Bridge13.cg Sphere.Proofs.M412Bridge13.cj Sphere.Proofs.M412Bridge13.ck Sphere.Proofs.M412Bridge13.cl Sphere.Proofs.M412Bridge13.cm (frontLimit 0) (0:ℝ) (0:ℝ) (frontData 0 10 / 100000) X hX 0
        (by norm_num) Sphere.Proofs.M412Bridge13.rpos_13.1 Sphere.Proofs.M412Bridge13.rpos_13.2.1 Sphere.Proofs.M412Bridge13.rpos_13.2.2
        Sphere.Proofs.M412Bridge13.R0_13 Sphere.Proofs.M412Bridge13.V0_13 (by intro t ht; simpa [Lfun] using Sphere.Proofs.M412Bridge13.R0_13 t ht) (by intro t ht u hu; simpa [Lfun] using Sphere.Proofs.M412Bridge13.V0_13 t ht u hu) (by intro hk; norm_num at hk) Sphere.Proofs.M412Bridge13.E_13_0 rfl hmiss
    · -- n=13, kidx=1
      change frontData 1 10 / 100000 ≤ (shiftSum X 13 - shiftSum qEight 13) / (1.53 : ℝ) ^ 13
      refine reduction_n hM405 hM121 hM122 13 (by norm_num) (by norm_num)
        Sphere.Proofs.M412Bridge13.ca Sphere.Proofs.M412Bridge13.cb Sphere.Proofs.M412Bridge13.cd Sphere.Proofs.M412Bridge13.ce Sphere.Proofs.M412Bridge13.cf Sphere.Proofs.M412Bridge13.cg Sphere.Proofs.M412Bridge13.cj Sphere.Proofs.M412Bridge13.ck Sphere.Proofs.M412Bridge13.cl Sphere.Proofs.M412Bridge13.cm (frontLimit 1) Sphere.Proofs.M412Bridge13.alpha13_1 Sphere.Proofs.M412Bridge13.beta13_1 (frontData 1 10 / 100000) X hX 1
        Sphere.Proofs.M412Bridge13.beta_nonneg_13_1 Sphere.Proofs.M412Bridge13.rpos_13.1 Sphere.Proofs.M412Bridge13.rpos_13.2.1 Sphere.Proofs.M412Bridge13.rpos_13.2.2
        Sphere.Proofs.M412Bridge13.R0_13 Sphere.Proofs.M412Bridge13.V0_13 (Sphere.Proofs.M412Bridge13.RL_13_1) (Sphere.Proofs.M412Bridge13.VL_13_1) (by intro hk; norm_num at hk) Sphere.Proofs.M412Bridge13.E_13_1 rfl hmiss
    · -- n=13, kidx=2
      change frontData 2 10 / 100000 ≤ (shiftSum X 13 - shiftSum qEight 13) / (1.53 : ℝ) ^ 13
      refine reduction_n hM405 hM121 hM122 13 (by norm_num) (by norm_num)
        Sphere.Proofs.M412Bridge13.ca Sphere.Proofs.M412Bridge13.cb Sphere.Proofs.M412Bridge13.cd Sphere.Proofs.M412Bridge13.ce Sphere.Proofs.M412Bridge13.cf Sphere.Proofs.M412Bridge13.cg Sphere.Proofs.M412Bridge13.cj Sphere.Proofs.M412Bridge13.ck Sphere.Proofs.M412Bridge13.cl Sphere.Proofs.M412Bridge13.cm (frontLimit 2) Sphere.Proofs.M412Bridge13.alpha13_2 Sphere.Proofs.M412Bridge13.beta13_2 (frontData 2 10 / 100000) X hX 2
        Sphere.Proofs.M412Bridge13.beta_nonneg_13_2 Sphere.Proofs.M412Bridge13.rpos_13.1 Sphere.Proofs.M412Bridge13.rpos_13.2.1 Sphere.Proofs.M412Bridge13.rpos_13.2.2
        Sphere.Proofs.M412Bridge13.R0_13 Sphere.Proofs.M412Bridge13.V0_13 (Sphere.Proofs.M412Bridge13.RL_13_2) (Sphere.Proofs.M412Bridge13.VL_13_2) (by intro _ t ht u hu; exact Sphere.Proofs.M412Bridge13.VLL_13 t ht u hu) Sphere.Proofs.M412Bridge13.E_13_2 rfl hmiss
  · dsimp only
    fin_cases k
    · -- n=14, kidx=0
      change frontData 0 11 / 100000 ≤ (shiftSum X 14 - shiftSum qEight 14) / (1.53 : ℝ) ^ 14
      refine reduction_n hM405 hM121 hM122 14 (by norm_num) (by norm_num)
        Sphere.Proofs.M412Bridge14.ca Sphere.Proofs.M412Bridge14.cb Sphere.Proofs.M412Bridge14.cd Sphere.Proofs.M412Bridge14.ce Sphere.Proofs.M412Bridge14.cf Sphere.Proofs.M412Bridge14.cg Sphere.Proofs.M412Bridge14.cj Sphere.Proofs.M412Bridge14.ck Sphere.Proofs.M412Bridge14.cl Sphere.Proofs.M412Bridge14.cm (frontLimit 0) (0:ℝ) (0:ℝ) (frontData 0 11 / 100000) X hX 0
        (by norm_num) Sphere.Proofs.M412Bridge14.rpos_14.1 Sphere.Proofs.M412Bridge14.rpos_14.2.1 Sphere.Proofs.M412Bridge14.rpos_14.2.2
        Sphere.Proofs.M412Bridge14.R0_14 Sphere.Proofs.M412Bridge14.V0_14 (by intro t ht; simpa [Lfun] using Sphere.Proofs.M412Bridge14.R0_14 t ht) (by intro t ht u hu; simpa [Lfun] using Sphere.Proofs.M412Bridge14.V0_14 t ht u hu) (by intro hk; norm_num at hk) Sphere.Proofs.M412Bridge14.E_14_0 rfl hmiss
    · -- n=14, kidx=1
      change frontData 1 11 / 100000 ≤ (shiftSum X 14 - shiftSum qEight 14) / (1.53 : ℝ) ^ 14
      refine reduction_n hM405 hM121 hM122 14 (by norm_num) (by norm_num)
        Sphere.Proofs.M412Bridge14.ca Sphere.Proofs.M412Bridge14.cb Sphere.Proofs.M412Bridge14.cd Sphere.Proofs.M412Bridge14.ce Sphere.Proofs.M412Bridge14.cf Sphere.Proofs.M412Bridge14.cg Sphere.Proofs.M412Bridge14.cj Sphere.Proofs.M412Bridge14.ck Sphere.Proofs.M412Bridge14.cl Sphere.Proofs.M412Bridge14.cm (frontLimit 1) Sphere.Proofs.M412Bridge14.alpha14_1 Sphere.Proofs.M412Bridge14.beta14_1 (frontData 1 11 / 100000) X hX 1
        Sphere.Proofs.M412Bridge14.beta_nonneg_14_1 Sphere.Proofs.M412Bridge14.rpos_14.1 Sphere.Proofs.M412Bridge14.rpos_14.2.1 Sphere.Proofs.M412Bridge14.rpos_14.2.2
        Sphere.Proofs.M412Bridge14.R0_14 Sphere.Proofs.M412Bridge14.V0_14 (Sphere.Proofs.M412Bridge14.RL_14_1) (Sphere.Proofs.M412Bridge14.VL_14_1) (by intro hk; norm_num at hk) Sphere.Proofs.M412Bridge14.E_14_1 rfl hmiss
    · -- n=14, kidx=2
      change frontData 2 11 / 100000 ≤ (shiftSum X 14 - shiftSum qEight 14) / (1.53 : ℝ) ^ 14
      refine reduction_n hM405 hM121 hM122 14 (by norm_num) (by norm_num)
        Sphere.Proofs.M412Bridge14.ca Sphere.Proofs.M412Bridge14.cb Sphere.Proofs.M412Bridge14.cd Sphere.Proofs.M412Bridge14.ce Sphere.Proofs.M412Bridge14.cf Sphere.Proofs.M412Bridge14.cg Sphere.Proofs.M412Bridge14.cj Sphere.Proofs.M412Bridge14.ck Sphere.Proofs.M412Bridge14.cl Sphere.Proofs.M412Bridge14.cm (frontLimit 2) Sphere.Proofs.M412Bridge14.alpha14_2 Sphere.Proofs.M412Bridge14.beta14_2 (frontData 2 11 / 100000) X hX 2
        Sphere.Proofs.M412Bridge14.beta_nonneg_14_2 Sphere.Proofs.M412Bridge14.rpos_14.1 Sphere.Proofs.M412Bridge14.rpos_14.2.1 Sphere.Proofs.M412Bridge14.rpos_14.2.2
        Sphere.Proofs.M412Bridge14.R0_14 Sphere.Proofs.M412Bridge14.V0_14 (Sphere.Proofs.M412Bridge14.RL_14_2) (Sphere.Proofs.M412Bridge14.VL_14_2) (by intro _ t ht u hu; exact Sphere.Proofs.M412Bridge14.VLL_14 t ht u hu) Sphere.Proofs.M412Bridge14.E_14_2 rfl hmiss
  · dsimp only
    fin_cases k
    · -- n=15, kidx=0
      change frontData 0 12 / 100000 ≤ (shiftSum X 15 - shiftSum qEight 15) / (1.53 : ℝ) ^ 15
      refine reduction_n hM405 hM121 hM122 15 (by norm_num) (by norm_num)
        Sphere.Proofs.M412Bridge15.ca Sphere.Proofs.M412Bridge15.cb Sphere.Proofs.M412Bridge15.cd Sphere.Proofs.M412Bridge15.ce Sphere.Proofs.M412Bridge15.cf Sphere.Proofs.M412Bridge15.cg Sphere.Proofs.M412Bridge15.cj Sphere.Proofs.M412Bridge15.ck Sphere.Proofs.M412Bridge15.cl Sphere.Proofs.M412Bridge15.cm (frontLimit 0) (0:ℝ) (0:ℝ) (frontData 0 12 / 100000) X hX 0
        (by norm_num) Sphere.Proofs.M412Bridge15.rpos_15.1 Sphere.Proofs.M412Bridge15.rpos_15.2.1 Sphere.Proofs.M412Bridge15.rpos_15.2.2
        Sphere.Proofs.M412Bridge15.R0_15 Sphere.Proofs.M412Bridge15.V0_15 (by intro t ht; simpa [Lfun] using Sphere.Proofs.M412Bridge15.R0_15 t ht) (by intro t ht u hu; simpa [Lfun] using Sphere.Proofs.M412Bridge15.V0_15 t ht u hu) (by intro hk; norm_num at hk) Sphere.Proofs.M412Bridge15.E_15_0 rfl hmiss
    · -- n=15, kidx=1
      change frontData 1 12 / 100000 ≤ (shiftSum X 15 - shiftSum qEight 15) / (1.53 : ℝ) ^ 15
      refine reduction_n hM405 hM121 hM122 15 (by norm_num) (by norm_num)
        Sphere.Proofs.M412Bridge15.ca Sphere.Proofs.M412Bridge15.cb Sphere.Proofs.M412Bridge15.cd Sphere.Proofs.M412Bridge15.ce Sphere.Proofs.M412Bridge15.cf Sphere.Proofs.M412Bridge15.cg Sphere.Proofs.M412Bridge15.cj Sphere.Proofs.M412Bridge15.ck Sphere.Proofs.M412Bridge15.cl Sphere.Proofs.M412Bridge15.cm (frontLimit 1) Sphere.Proofs.M412Bridge15.alpha15_1 Sphere.Proofs.M412Bridge15.beta15_1 (frontData 1 12 / 100000) X hX 1
        Sphere.Proofs.M412Bridge15.beta_nonneg_15_1 Sphere.Proofs.M412Bridge15.rpos_15.1 Sphere.Proofs.M412Bridge15.rpos_15.2.1 Sphere.Proofs.M412Bridge15.rpos_15.2.2
        Sphere.Proofs.M412Bridge15.R0_15 Sphere.Proofs.M412Bridge15.V0_15 (Sphere.Proofs.M412Bridge15.RL_15_1) (Sphere.Proofs.M412Bridge15.VL_15_1) (by intro hk; norm_num at hk) Sphere.Proofs.M412Bridge15.E_15_1 rfl hmiss
    · -- n=15, kidx=2
      change frontData 2 12 / 100000 ≤ (shiftSum X 15 - shiftSum qEight 15) / (1.53 : ℝ) ^ 15
      refine reduction_n hM405 hM121 hM122 15 (by norm_num) (by norm_num)
        Sphere.Proofs.M412Bridge15.ca Sphere.Proofs.M412Bridge15.cb Sphere.Proofs.M412Bridge15.cd Sphere.Proofs.M412Bridge15.ce Sphere.Proofs.M412Bridge15.cf Sphere.Proofs.M412Bridge15.cg Sphere.Proofs.M412Bridge15.cj Sphere.Proofs.M412Bridge15.ck Sphere.Proofs.M412Bridge15.cl Sphere.Proofs.M412Bridge15.cm (frontLimit 2) Sphere.Proofs.M412Bridge15.alpha15_2 Sphere.Proofs.M412Bridge15.beta15_2 (frontData 2 12 / 100000) X hX 2
        Sphere.Proofs.M412Bridge15.beta_nonneg_15_2 Sphere.Proofs.M412Bridge15.rpos_15.1 Sphere.Proofs.M412Bridge15.rpos_15.2.1 Sphere.Proofs.M412Bridge15.rpos_15.2.2
        Sphere.Proofs.M412Bridge15.R0_15 Sphere.Proofs.M412Bridge15.V0_15 (Sphere.Proofs.M412Bridge15.RL_15_2) (Sphere.Proofs.M412Bridge15.VL_15_2) (by intro _ t ht u hu; exact Sphere.Proofs.M412Bridge15.VLL_15 t ht u hu) Sphere.Proofs.M412Bridge15.E_15_2 rfl hmiss
  · dsimp only
    fin_cases k
    · -- n=16, kidx=0
      change frontData 0 13 / 100000 ≤ (shiftSum X 16 - shiftSum qEight 16) / (1.53 : ℝ) ^ 16
      refine reduction_n hM405 hM121 hM122 16 (by norm_num) (by norm_num)
        Sphere.Proofs.M412Bridge16.ca Sphere.Proofs.M412Bridge16.cb Sphere.Proofs.M412Bridge16.cd Sphere.Proofs.M412Bridge16.ce Sphere.Proofs.M412Bridge16.cf Sphere.Proofs.M412Bridge16.cg Sphere.Proofs.M412Bridge16.cj Sphere.Proofs.M412Bridge16.ck Sphere.Proofs.M412Bridge16.cl Sphere.Proofs.M412Bridge16.cm (frontLimit 0) (0:ℝ) (0:ℝ) (frontData 0 13 / 100000) X hX 0
        (by norm_num) Sphere.Proofs.M412Bridge16.rpos_16.1 Sphere.Proofs.M412Bridge16.rpos_16.2.1 Sphere.Proofs.M412Bridge16.rpos_16.2.2
        Sphere.Proofs.M412Bridge16.R0_16 Sphere.Proofs.M412Bridge16.V0_16 (by intro t ht; simpa [Lfun] using Sphere.Proofs.M412Bridge16.R0_16 t ht) (by intro t ht u hu; simpa [Lfun] using Sphere.Proofs.M412Bridge16.V0_16 t ht u hu) (by intro hk; norm_num at hk) Sphere.Proofs.M412Bridge16.E_16_0 rfl hmiss
    · -- n=16, kidx=1
      change frontData 1 13 / 100000 ≤ (shiftSum X 16 - shiftSum qEight 16) / (1.53 : ℝ) ^ 16
      refine reduction_n hM405 hM121 hM122 16 (by norm_num) (by norm_num)
        Sphere.Proofs.M412Bridge16.ca Sphere.Proofs.M412Bridge16.cb Sphere.Proofs.M412Bridge16.cd Sphere.Proofs.M412Bridge16.ce Sphere.Proofs.M412Bridge16.cf Sphere.Proofs.M412Bridge16.cg Sphere.Proofs.M412Bridge16.cj Sphere.Proofs.M412Bridge16.ck Sphere.Proofs.M412Bridge16.cl Sphere.Proofs.M412Bridge16.cm (frontLimit 1) Sphere.Proofs.M412Bridge16.alpha16_1 Sphere.Proofs.M412Bridge16.beta16_1 (frontData 1 13 / 100000) X hX 1
        Sphere.Proofs.M412Bridge16.beta_nonneg_16_1 Sphere.Proofs.M412Bridge16.rpos_16.1 Sphere.Proofs.M412Bridge16.rpos_16.2.1 Sphere.Proofs.M412Bridge16.rpos_16.2.2
        Sphere.Proofs.M412Bridge16.R0_16 Sphere.Proofs.M412Bridge16.V0_16 (Sphere.Proofs.M412Bridge16.RL_16_1) (Sphere.Proofs.M412Bridge16.VL_16_1) (by intro hk; norm_num at hk) Sphere.Proofs.M412Bridge16.E_16_1 rfl hmiss
    · -- n=16, kidx=2
      change frontData 2 13 / 100000 ≤ (shiftSum X 16 - shiftSum qEight 16) / (1.53 : ℝ) ^ 16
      refine reduction_n hM405 hM121 hM122 16 (by norm_num) (by norm_num)
        Sphere.Proofs.M412Bridge16.ca Sphere.Proofs.M412Bridge16.cb Sphere.Proofs.M412Bridge16.cd Sphere.Proofs.M412Bridge16.ce Sphere.Proofs.M412Bridge16.cf Sphere.Proofs.M412Bridge16.cg Sphere.Proofs.M412Bridge16.cj Sphere.Proofs.M412Bridge16.ck Sphere.Proofs.M412Bridge16.cl Sphere.Proofs.M412Bridge16.cm (frontLimit 2) Sphere.Proofs.M412Bridge16.alpha16_2 Sphere.Proofs.M412Bridge16.beta16_2 (frontData 2 13 / 100000) X hX 2
        Sphere.Proofs.M412Bridge16.beta_nonneg_16_2 Sphere.Proofs.M412Bridge16.rpos_16.1 Sphere.Proofs.M412Bridge16.rpos_16.2.1 Sphere.Proofs.M412Bridge16.rpos_16.2.2
        Sphere.Proofs.M412Bridge16.R0_16 Sphere.Proofs.M412Bridge16.V0_16 (Sphere.Proofs.M412Bridge16.RL_16_2) (Sphere.Proofs.M412Bridge16.VL_16_2) (by intro _ t ht u hu; exact Sphere.Proofs.M412Bridge16.VLL_16 t ht u hu) Sphere.Proofs.M412Bridge16.E_16_2 rfl hmiss
end Sphere.Proofs
end
