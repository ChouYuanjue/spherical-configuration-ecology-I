import SphereWork.M412.Mono
import SphereWork.M412.Mono2

set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
open scoped BigOperators
namespace Sphere.Proofs.M412Cert
open Sphere.Work.M412

def R10c : List Int := [1446658454218258785927172347, -26159196243972941260479822168, 139269508461713991735621569988, -180451773668342704798496930760, 0, 0, 0, 0, 0, 0, 512000000000000000000000000000]
def RL10_2c : List Int := [80521811046688649742731764341, -127721040325674378676703052084, 69634754230856995867810784994, -90225886834171352399248465380, 0, 0, 0, 0, 0, 0, 256000000000000000000000000000]
def RL10_3c : List Int := [271435359668408822253618613899, -442207547756187559368413478336, 278539016923427983471243139976, -360903547336685409596993861520, 0, 0, 0, 0, 0, 0, 1024000000000000000000000000000]
def Z10_1c : List Int := [133234313582873040943863237685926115807699326819431, 1310101180789126749708076315091877398848067753481909835107, 2007749572537353807168619199553921962136120133555078271493, 1748945630514100705879281105766471818771281390553125073969, 959847602813661990107951291580465127702032000000000000000, 353826175154840106157440868268877341192121600000000000000, 90576417387132271184094339916324809564432000000000000000, 15899501838264114829700967230876810642496000000000000000, 1831560260780424992637121225125514951464000000000000000, 125030257453420442489389538970078725808000000000000000, 3840798758373046272549874726531830139200000000000000]
def Z10_2c : List Int := [2590768799950666134574289984130499268360689477317926119, 1609639019252880632681555251877653076867956247416329688443, 14938016124808987480153761781205460789397670039545633244757, 14863644728228841113147847116424740592226591683793039140681, 9254221561406344243096940180174991085669372125000000000000, 3851251801312539220359534701244541744743213450000000000000, 1113016092971917900384489546094803029485272125000000000000, 220568845745276659431654493983193289152444500000000000000, 28685089787580171618005571818521349473108312500000000000, 2210672838100080566146332882385109611470375000000000000, 76666431759026363068374507368911208747962500000000000]
def Z10_3c : List Int := [2961790033666070091037739531517933699983519911846447171, 1607674463066450857475735184533067240318600220719278893287, 14339958297696602406851987317191528168608586804597224471913, 15115507068880264137495524117657542128332244551042370187629, 9935577862640967195577071274536780657663097125000000000000, 4354021152092492108915003247954002172163623450000000000000, 1325029190198795948958775163626502367524197125000000000000, 276505360021981797247369951258967827060144500000000000000, 37866135054204845100855697250054894405420812500000000000, 3072943838301037865598452488248671749245375000000000000, 112220133344099335023561234212494156030462500000000000]

theorem R_10_nonneg (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ evalMonoZ 10 R10c u := by
  have hlen : (bern1Z 10 R10c).length = 10+1 := by
    unfold bern1Z
    simp [List.length_map, List.length_range]
  have hchk : check1Z 23 (bern1Z 10 R10c) = true := by decide +kernel
  have h := check1Z_sound 23 (bern1Z 10 R10c) 10 hlen hchk u hu0 hu1
  rw [bernEval_bern1Z 10 (by norm_num) (by norm_num)] at h
  have hfac : (0:ℝ) < (Lbin 10 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac

theorem RL2_10_nonneg (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ evalMonoZ 10 RL10_2c u := by
  have hlen : (bern1Z 10 RL10_2c).length = 10+1 := by
    unfold bern1Z
    simp [List.length_map, List.length_range]
  have hchk : check1Z 23 (bern1Z 10 RL10_2c) = true := by decide +kernel
  have h := check1Z_sound 23 (bern1Z 10 RL10_2c) 10 hlen hchk u hu0 hu1
  rw [bernEval_bern1Z 10 (by norm_num) (by norm_num)] at h
  have hfac : (0:ℝ) < (Lbin 10 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac

theorem RL3_10_nonneg (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ evalMonoZ 10 RL10_3c u := by
  have hlen : (bern1Z 10 RL10_3c).length = 10+1 := by
    unfold bern1Z
    simp [List.length_map, List.length_range]
  have hchk : check1Z 23 (bern1Z 10 RL10_3c) = true := by decide +kernel
  have h := check1Z_sound 23 (bern1Z 10 RL10_3c) 10 hlen hchk u hu0 hu1
  rw [bernEval_bern1Z 10 (by norm_num) (by norm_num)] at h
  have hfac : (0:ℝ) < (Lbin 10 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac

theorem Z1_10_nonneg (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ evalMonoZ 10 Z10_1c u := by
  have hlen : (bern1Z 10 Z10_1c).length = 10+1 := by
    unfold bern1Z
    simp [List.length_map, List.length_range]
  have hchk : check1Z 23 (bern1Z 10 Z10_1c) = true := by decide +kernel
  have h := check1Z_sound 23 (bern1Z 10 Z10_1c) 10 hlen hchk u hu0 hu1
  rw [bernEval_bern1Z 10 (by norm_num) (by norm_num)] at h
  have hfac : (0:ℝ) < (Lbin 10 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac

theorem Z2_10_nonneg (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ evalMonoZ 10 Z10_2c u := by
  have hlen : (bern1Z 10 Z10_2c).length = 10+1 := by
    unfold bern1Z
    simp [List.length_map, List.length_range]
  have hchk : check1Z 23 (bern1Z 10 Z10_2c) = true := by decide +kernel
  have h := check1Z_sound 23 (bern1Z 10 Z10_2c) 10 hlen hchk u hu0 hu1
  rw [bernEval_bern1Z 10 (by norm_num) (by norm_num)] at h
  have hfac : (0:ℝ) < (Lbin 10 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac

theorem Z3_10_nonneg (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ evalMonoZ 10 Z10_3c u := by
  have hlen : (bern1Z 10 Z10_3c).length = 10+1 := by
    unfold bern1Z
    simp [List.length_map, List.length_range]
  have hchk : check1Z 23 (bern1Z 10 Z10_3c) = true := by decide +kernel
  have h := check1Z_sound 23 (bern1Z 10 Z10_3c) 10 hlen hchk u hu0 hu1
  rw [bernEval_bern1Z 10 (by norm_num) (by norm_num)] at h
  have hfac : (0:ℝ) < (Lbin 10 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac


end Sphere.Proofs.M412Cert
end
