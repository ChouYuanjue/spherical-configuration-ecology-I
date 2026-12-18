import SphereWork.M412.Mono
import SphereWork.M412.Mono2

set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
open scoped BigOperators
namespace Sphere.Proofs.M412Cert
open Sphere.Work.M412

def R5c : List Int := [14214258513981234, -261494047394695539, 1476088930607383512, -2375022859058922408, 0, 1600000000000000000]
def RL5_2c : List Int := [627644888821053153, -1391079216860913078, 2952177861214767024, -4750045718117844816, 0, 3200000000000000000]
def RL5_3c : List Int := [550460739025897353, -1286445479141649078, 2952177861214767024, -4750045718117844816, 0, 3200000000000000000]
def Z5_1c : List Int := [41372652888490622212982161787830555392505, 5011173858154587830691165377248155245938494549, 4087685936913788976463573121833047229498900587, 1669201720992552385135389900987599582263852359, 335204567568021612721848610125600000000000000, 20594267549930739605133182582880000000000000]
def Z5_2c : List Int := [6172918043765034947771832326851574073035537, 21400427099359810601634109209161396231587843917, 34833353673970690836492719438761912958462536755, 16236908715926791901557164470991575041449703791, 3752082871916640530826890593398600000000000000, 260245478658191228737488034424280000000000000]
def Z5_3c : List Int := [10015701479761153048177747435627425666133589, 21507024689374614678354437904877885166170106241, 35586408873401307663940187882532158034287959551, 17553978156488721147155213507584911553848920619, 4310918426634449769420946297151400000000000000, 314858888498215785206854098153720000000000000]

theorem R_5_nonneg (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ evalMonoZ 5 R5c u := by
  have hlen : (bern1Z 5 R5c).length = 5+1 := by
    unfold bern1Z
    simp [List.length_map, List.length_range]
  have hchk : check1Z 23 (bern1Z 5 R5c) = true := by decide +kernel
  have h := check1Z_sound 23 (bern1Z 5 R5c) 5 hlen hchk u hu0 hu1
  rw [bernEval_bern1Z 5 (by norm_num) (by norm_num)] at h
  have hfac : (0:ℝ) < (Lbin 5 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac

theorem RL2_5_nonneg (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ evalMonoZ 5 RL5_2c u := by
  have hlen : (bern1Z 5 RL5_2c).length = 5+1 := by
    unfold bern1Z
    simp [List.length_map, List.length_range]
  have hchk : check1Z 23 (bern1Z 5 RL5_2c) = true := by decide +kernel
  have h := check1Z_sound 23 (bern1Z 5 RL5_2c) 5 hlen hchk u hu0 hu1
  rw [bernEval_bern1Z 5 (by norm_num) (by norm_num)] at h
  have hfac : (0:ℝ) < (Lbin 5 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac

theorem RL3_5_nonneg (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ evalMonoZ 5 RL5_3c u := by
  have hlen : (bern1Z 5 RL5_3c).length = 5+1 := by
    unfold bern1Z
    simp [List.length_map, List.length_range]
  have hchk : check1Z 23 (bern1Z 5 RL5_3c) = true := by decide +kernel
  have h := check1Z_sound 23 (bern1Z 5 RL5_3c) 5 hlen hchk u hu0 hu1
  rw [bernEval_bern1Z 5 (by norm_num) (by norm_num)] at h
  have hfac : (0:ℝ) < (Lbin 5 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac

theorem Z1_5_nonneg (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ evalMonoZ 5 Z5_1c u := by
  have hlen : (bern1Z 5 Z5_1c).length = 5+1 := by
    unfold bern1Z
    simp [List.length_map, List.length_range]
  have hchk : check1Z 23 (bern1Z 5 Z5_1c) = true := by decide +kernel
  have h := check1Z_sound 23 (bern1Z 5 Z5_1c) 5 hlen hchk u hu0 hu1
  rw [bernEval_bern1Z 5 (by norm_num) (by norm_num)] at h
  have hfac : (0:ℝ) < (Lbin 5 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac

theorem Z2_5_nonneg (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ evalMonoZ 5 Z5_2c u := by
  have hlen : (bern1Z 5 Z5_2c).length = 5+1 := by
    unfold bern1Z
    simp [List.length_map, List.length_range]
  have hchk : check1Z 23 (bern1Z 5 Z5_2c) = true := by decide +kernel
  have h := check1Z_sound 23 (bern1Z 5 Z5_2c) 5 hlen hchk u hu0 hu1
  rw [bernEval_bern1Z 5 (by norm_num) (by norm_num)] at h
  have hfac : (0:ℝ) < (Lbin 5 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac

theorem Z3_5_nonneg (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ evalMonoZ 5 Z5_3c u := by
  have hlen : (bern1Z 5 Z5_3c).length = 5+1 := by
    unfold bern1Z
    simp [List.length_map, List.length_range]
  have hchk : check1Z 23 (bern1Z 5 Z5_3c) = true := by decide +kernel
  have h := check1Z_sound 23 (bern1Z 5 Z5_3c) 5 hlen hchk u hu0 hu1
  rw [bernEval_bern1Z 5 (by norm_num) (by norm_num)] at h
  have hfac : (0:ℝ) < (Lbin 5 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac


end Sphere.Proofs.M412Cert
end
