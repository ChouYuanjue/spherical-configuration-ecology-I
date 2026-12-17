import SphereWork.M412.Mono
import SphereWork.M412.Mono2

set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
open scoped BigOperators
namespace Sphere.Proofs.M412Cert
open Sphere.Work.M412

def R8c : List Int := [70438998335865505426575, -1274386892173092052832106, 6833064793571297899920180, -9168028329139523382125484, 0, 0, 0, 0, 12800000000000000000000000]
def RL8_2c : List Int := [4475979073429262132517045, -7623580884770513972216106, 6833064793571297899920180, -9168028329139523382125484, 0, 0, 0, 0, 12800000000000000000000000]
def RL8_3c : List Int := [3822057735281345287766565, -6737144039038978335344106, 6833064793571297899920180, -9168028329139523382125484, 0, 0, 0, 0, 12800000000000000000000000]
def Z8_1c : List Int := [699477756044396980252199352068072217966602853863, 546120635017152807395567086840671360162431975579800011, 684679783656781530759302682051065321863089502616428389, 470846092808370117496033907751379344089432447918917737, 190428179352895022033695905554091840561600000000000000, 46798036233129757048803699665580739902720000000000000, 7187933669794439808149587857131682272640000000000000, 630873730122014324898283154594190600960000000000000, 24224726565142706920113813942750782880000000000000]
def Z8_2c : List Int := [1218146802584138548231221101971592989744326755271487, 1084505008325070232982629872966198201138911240608148739, 5374224019388995850574442207802312916605951209529528061, 4231872101233980537395055077492670317565153098611051713, 1948941385917357236558736809654279799497550000000000000, 540716397978418304014949202409133520129960000000000000, 93760587528244251369595568767913724871020000000000000, 9290370866194476085683832210769710112280000000000000, 402739141085029897653802490618383897965000000000000]
def Z8_3c : List Int := [939325445030815098671029489329897877568807242740283, 1098400940265861166915697568329346856611036201558414351, 5286367395041484764950256949896711319151489317782110449, 4413913209030465786765091968885671599900484956280734917, 2149956505496470972239304444506048811649550000000000000, 628110159967569676531346281398354192072360000000000000, 114689056512849753223300430221201192067820000000000000, 11966581225621573471373131188365214579480000000000000, 546256054241257833377527746226569095565000000000000]

theorem R_8_nonneg (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ evalMonoZ 8 R8c u := by
  have hlen : (bern1Z 8 R8c).length = 8+1 := by
    unfold bern1Z
    simp [List.length_map, List.length_range]
  have hchk : check1Z 23 (bern1Z 8 R8c) = true := by decide +kernel
  have h := check1Z_sound 23 (bern1Z 8 R8c) 8 hlen hchk u hu0 hu1
  rw [bernEval_bern1Z 8 (by norm_num) (by norm_num)] at h
  have hfac : (0:ℝ) < (Lbin 8 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac

theorem RL2_8_nonneg (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ evalMonoZ 8 RL8_2c u := by
  have hlen : (bern1Z 8 RL8_2c).length = 8+1 := by
    unfold bern1Z
    simp [List.length_map, List.length_range]
  have hchk : check1Z 23 (bern1Z 8 RL8_2c) = true := by decide +kernel
  have h := check1Z_sound 23 (bern1Z 8 RL8_2c) 8 hlen hchk u hu0 hu1
  rw [bernEval_bern1Z 8 (by norm_num) (by norm_num)] at h
  have hfac : (0:ℝ) < (Lbin 8 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac

theorem RL3_8_nonneg (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ evalMonoZ 8 RL8_3c u := by
  have hlen : (bern1Z 8 RL8_3c).length = 8+1 := by
    unfold bern1Z
    simp [List.length_map, List.length_range]
  have hchk : check1Z 23 (bern1Z 8 RL8_3c) = true := by decide +kernel
  have h := check1Z_sound 23 (bern1Z 8 RL8_3c) 8 hlen hchk u hu0 hu1
  rw [bernEval_bern1Z 8 (by norm_num) (by norm_num)] at h
  have hfac : (0:ℝ) < (Lbin 8 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac

theorem Z1_8_nonneg (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ evalMonoZ 8 Z8_1c u := by
  have hlen : (bern1Z 8 Z8_1c).length = 8+1 := by
    unfold bern1Z
    simp [List.length_map, List.length_range]
  have hchk : check1Z 23 (bern1Z 8 Z8_1c) = true := by decide +kernel
  have h := check1Z_sound 23 (bern1Z 8 Z8_1c) 8 hlen hchk u hu0 hu1
  rw [bernEval_bern1Z 8 (by norm_num) (by norm_num)] at h
  have hfac : (0:ℝ) < (Lbin 8 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac

theorem Z2_8_nonneg (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ evalMonoZ 8 Z8_2c u := by
  have hlen : (bern1Z 8 Z8_2c).length = 8+1 := by
    unfold bern1Z
    simp [List.length_map, List.length_range]
  have hchk : check1Z 23 (bern1Z 8 Z8_2c) = true := by decide +kernel
  have h := check1Z_sound 23 (bern1Z 8 Z8_2c) 8 hlen hchk u hu0 hu1
  rw [bernEval_bern1Z 8 (by norm_num) (by norm_num)] at h
  have hfac : (0:ℝ) < (Lbin 8 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac

theorem Z3_8_nonneg (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ evalMonoZ 8 Z8_3c u := by
  have hlen : (bern1Z 8 Z8_3c).length = 8+1 := by
    unfold bern1Z
    simp [List.length_map, List.length_range]
  have hchk : check1Z 23 (bern1Z 8 Z8_3c) = true := by decide +kernel
  have h := check1Z_sound 23 (bern1Z 8 Z8_3c) 8 hlen hchk u hu0 hu1
  rw [bernEval_bern1Z 8 (by norm_num) (by norm_num)] at h
  have hfac : (0:ℝ) < (Lbin 8 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac


end Sphere.Proofs.M412Cert
end
