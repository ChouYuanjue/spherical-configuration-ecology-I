import SphereWork.M412.Mono
import SphereWork.M412.Mono2

set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
open scoped BigOperators
namespace Sphere.Proofs.M412Cert
open Sphere.Work.M412

def R7c : List Int := [452741138329504403160, -8236456065217327357899, 44657225573737779894708, -61928503170324474059640, 0, 0, 0, 64000000000000000000000]
def RL7_2c : List Int := [42637772038351074388695, -76745499082485461985798, 89314451147475559789416, -123857006340648948119280, 0, 0, 0, 128000000000000000000000]
def RL7_3c : List Int := [36882691863449165460855, -68942053764303957273798, 89314451147475559789416, -123857006340648948119280, 0, 0, 0, 128000000000000000000000]
def Z7_1c : List Int := [44140347975392536884435364938866018889214339217, 8982061856047825769235231698136980735594626744566924, 9990188414188761235120192293678549522142998035178501, 5961222977307825906753164034932006207986514783915358, 1994078557402759494941111974258599015000000000000000, 367536047835018416714636324667271191000000000000000, 37634410126897310643982368756779403000000000000000, 1651556746932001494180365388952971000000000000000]
def Z7_2c : List Int := [4999838381634405405733863645675074497566926934104, 11434109751179355454365976249738066563118906573072263, 40267241779853821472485796980847303080650409359393162, 27525619439152559157447091921355072591162742252600471, 10513439206268764106414780821206355616718750000000000, 2187644925748853945375196817341928542468750000000000, 252892735524278289981644525461524848343750000000000, 12529077325156644477205091930032255593750000000000]
def Z7_3c : List Int := [9867488578580584869388026837988361962892963670836, 11477924486556530512711962609730228386299456162129067, 40096036295197475618296938579764710041296453234189358, 29064384600594197084775880449790471407769430752010739, 11756134138847862561506719696264922841093750000000000, 2575917446122978759210687387372723707843750000000000, 313564467275493432577410182535701293218750000000000, 16358555825683957721005796943598263468750000000000]

theorem R_7_nonneg (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ evalMonoZ 7 R7c u := by
  have hlen : (bern1Z 7 R7c).length = 7+1 := by
    unfold bern1Z
    simp [List.length_map, List.length_range]
  have hchk : check1Z 23 (bern1Z 7 R7c) = true := by decide +kernel
  have h := check1Z_sound 23 (bern1Z 7 R7c) 7 hlen hchk u hu0 hu1
  rw [bernEval_bern1Z 7 (by norm_num) (by norm_num)] at h
  have hfac : (0:ℝ) < (Lbin 7 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac

theorem RL2_7_nonneg (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ evalMonoZ 7 RL7_2c u := by
  have hlen : (bern1Z 7 RL7_2c).length = 7+1 := by
    unfold bern1Z
    simp [List.length_map, List.length_range]
  have hchk : check1Z 23 (bern1Z 7 RL7_2c) = true := by decide +kernel
  have h := check1Z_sound 23 (bern1Z 7 RL7_2c) 7 hlen hchk u hu0 hu1
  rw [bernEval_bern1Z 7 (by norm_num) (by norm_num)] at h
  have hfac : (0:ℝ) < (Lbin 7 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac

theorem RL3_7_nonneg (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ evalMonoZ 7 RL7_3c u := by
  have hlen : (bern1Z 7 RL7_3c).length = 7+1 := by
    unfold bern1Z
    simp [List.length_map, List.length_range]
  have hchk : check1Z 23 (bern1Z 7 RL7_3c) = true := by decide +kernel
  have h := check1Z_sound 23 (bern1Z 7 RL7_3c) 7 hlen hchk u hu0 hu1
  rw [bernEval_bern1Z 7 (by norm_num) (by norm_num)] at h
  have hfac : (0:ℝ) < (Lbin 7 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac

theorem Z1_7_nonneg (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ evalMonoZ 7 Z7_1c u := by
  have hlen : (bern1Z 7 Z7_1c).length = 7+1 := by
    unfold bern1Z
    simp [List.length_map, List.length_range]
  have hchk : check1Z 23 (bern1Z 7 Z7_1c) = true := by decide +kernel
  have h := check1Z_sound 23 (bern1Z 7 Z7_1c) 7 hlen hchk u hu0 hu1
  rw [bernEval_bern1Z 7 (by norm_num) (by norm_num)] at h
  have hfac : (0:ℝ) < (Lbin 7 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac

theorem Z2_7_nonneg (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ evalMonoZ 7 Z7_2c u := by
  have hlen : (bern1Z 7 Z7_2c).length = 7+1 := by
    unfold bern1Z
    simp [List.length_map, List.length_range]
  have hchk : check1Z 23 (bern1Z 7 Z7_2c) = true := by decide +kernel
  have h := check1Z_sound 23 (bern1Z 7 Z7_2c) 7 hlen hchk u hu0 hu1
  rw [bernEval_bern1Z 7 (by norm_num) (by norm_num)] at h
  have hfac : (0:ℝ) < (Lbin 7 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac

theorem Z3_7_nonneg (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ evalMonoZ 7 Z7_3c u := by
  have hlen : (bern1Z 7 Z7_3c).length = 7+1 := by
    unfold bern1Z
    simp [List.length_map, List.length_range]
  have hchk : check1Z 23 (bern1Z 7 Z7_3c) = true := by decide +kernel
  have h := check1Z_sound 23 (bern1Z 7 Z7_3c) 7 hlen hchk u hu0 hu1
  rw [bernEval_bern1Z 7 (by norm_num) (by norm_num)] at h
  have hfac : (0:ℝ) < (Lbin 7 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac


end Sphere.Proofs.M412Cert
end
