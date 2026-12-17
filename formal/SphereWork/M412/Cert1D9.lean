import SphereWork.M412.Mono
import SphereWork.M412.Mono2

set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
open scoped BigOperators
namespace Sphere.Proofs.M412Cert
open Sphere.Work.M412

def R9c : List Int := [20325669863909680702828431, -368503709616989561226615192, 1971754867565301888490859244, -2595175750385386732244851200, 0, 0, 0, 0, 0, 5120000000000000000000000000]
def RL9_2c : List Int := [1742067819304748311962083661, -2846321707750782425410371192, 1971754867565301888490859244, -2595175750385386732244851200, 0, 0, 0, 0, 0, 5120000000000000000000000000]
def RL9_3c : List Int := [369354534943464375994319319, -621875990956159031270660298, 492938716891325472122714811, -648793937596346683061212800, 0, 0, 0, 0, 0, 1280000000000000000000000000]
def Z9_1c : List Int := [20110799626702473899497900783503067625053711028005297, 8562709367345671718269435608035103217746180674219922267909, 11928956516948597879310354816949958916084001540229172048291, 9290109389515007322116398739082105756005237104601677678503, 4421571628836830629616734464131233431271680000000000000000, 1358260565721117905829977253687372361240320000000000000000, 278162294504978394657990984415278871365120000000000000000, 36620806279366903498390969937025509675520000000000000000, 2812382181585366771935254227189867573120000000000000000, 95992710627822976238893935132842248320000000000000000]
def Z9_2c : List Int := [10324285137810596577546553131309170341347653006429011553, 13363105355909881754886725746268402321064977389201760092941, 91174393360276361530121288670317894210348168242431470379459, 81215176730607518541335484581275002130705163544494740516047, 43921711050792838674850999177983298423177380000000000000000, 15232108546234553479830481196404982281438620000000000000000, 3521677172305631893204353677283306790096920000000000000000, 523423879866493629148699031399972004877320000000000000000, 45381026621421585692185185382320805136670000000000000000, 1748689016837419875157154543351680856370000000000000000]
def Z9_3c : List Int := [3411645600333075872070765542563768101224190280315488677, 13483114486102427195863634290077334164308284947602582437569, 88601676370887006698763398271565550500594904569807043058831, 83653365370379755730234025778980555732222256540964459014923, 47799275897496196433760465810702844293280020000000000000000, 17455708262908167298335733248277147915975980000000000000000, 4249740123165355861028267252709112234378680000000000000000, 665122661889848479468587902544917126882280000000000000000, 60723655991649989166500772672616154075430000000000000000, 2463948119494330239217134120580177658730000000000000000]

theorem R_9_nonneg (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ evalMonoZ 9 R9c u := by
  have hlen : (bern1Z 9 R9c).length = 9+1 := by
    unfold bern1Z
    simp [List.length_map, List.length_range]
  have hchk : check1Z 23 (bern1Z 9 R9c) = true := by decide +kernel
  have h := check1Z_sound 23 (bern1Z 9 R9c) 9 hlen hchk u hu0 hu1
  rw [bernEval_bern1Z 9 (by norm_num) (by norm_num)] at h
  have hfac : (0:ℝ) < (Lbin 9 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac

theorem RL2_9_nonneg (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ evalMonoZ 9 RL9_2c u := by
  have hlen : (bern1Z 9 RL9_2c).length = 9+1 := by
    unfold bern1Z
    simp [List.length_map, List.length_range]
  have hchk : check1Z 23 (bern1Z 9 RL9_2c) = true := by decide +kernel
  have h := check1Z_sound 23 (bern1Z 9 RL9_2c) 9 hlen hchk u hu0 hu1
  rw [bernEval_bern1Z 9 (by norm_num) (by norm_num)] at h
  have hfac : (0:ℝ) < (Lbin 9 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac

theorem RL3_9_nonneg (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ evalMonoZ 9 RL9_3c u := by
  have hlen : (bern1Z 9 RL9_3c).length = 9+1 := by
    unfold bern1Z
    simp [List.length_map, List.length_range]
  have hchk : check1Z 23 (bern1Z 9 RL9_3c) = true := by decide +kernel
  have h := check1Z_sound 23 (bern1Z 9 RL9_3c) 9 hlen hchk u hu0 hu1
  rw [bernEval_bern1Z 9 (by norm_num) (by norm_num)] at h
  have hfac : (0:ℝ) < (Lbin 9 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac

theorem Z1_9_nonneg (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ evalMonoZ 9 Z9_1c u := by
  have hlen : (bern1Z 9 Z9_1c).length = 9+1 := by
    unfold bern1Z
    simp [List.length_map, List.length_range]
  have hchk : check1Z 23 (bern1Z 9 Z9_1c) = true := by decide +kernel
  have h := check1Z_sound 23 (bern1Z 9 Z9_1c) 9 hlen hchk u hu0 hu1
  rw [bernEval_bern1Z 9 (by norm_num) (by norm_num)] at h
  have hfac : (0:ℝ) < (Lbin 9 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac

theorem Z2_9_nonneg (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ evalMonoZ 9 Z9_2c u := by
  have hlen : (bern1Z 9 Z9_2c).length = 9+1 := by
    unfold bern1Z
    simp [List.length_map, List.length_range]
  have hchk : check1Z 23 (bern1Z 9 Z9_2c) = true := by decide +kernel
  have h := check1Z_sound 23 (bern1Z 9 Z9_2c) 9 hlen hchk u hu0 hu1
  rw [bernEval_bern1Z 9 (by norm_num) (by norm_num)] at h
  have hfac : (0:ℝ) < (Lbin 9 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac

theorem Z3_9_nonneg (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ evalMonoZ 9 Z9_3c u := by
  have hlen : (bern1Z 9 Z9_3c).length = 9+1 := by
    unfold bern1Z
    simp [List.length_map, List.length_range]
  have hchk : check1Z 23 (bern1Z 9 Z9_3c) = true := by decide +kernel
  have h := check1Z_sound 23 (bern1Z 9 Z9_3c) 9 hlen hchk u hu0 hu1
  rw [bernEval_bern1Z 9 (by norm_num) (by norm_num)] at h
  have hfac : (0:ℝ) < (Lbin 9 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac


end Sphere.Proofs.M412Cert
end
