import SphereWork.M438.Leaf

namespace Sphere.Work.M438.C20

open Sphere.Tasks Sphere.Work.M438

def kVal : ℕ := 20
def aQ : ℚ := (-19 : ℚ) / 20
def bQ : ℚ := (-1 : ℚ) / 5
def sQ : ℚ := (5496 : ℚ) / 125
def q0Q : ℚ := (2587 : ℚ) / 10000
def thr : ℤ := 73192935307820
def c0 : ℚ := (2310745106396538712139255531643591 : ℚ) / 7205759403792793600000000000000000000
def c1 : ℚ := (286099313879263361727640110393519 : ℚ) / 144115188075855872000000000000000000
def c2 : ℚ := (179476560658973103403506946103979 : ℚ) / 57646075230342348800000000000000000
def c3 : ℚ := (2092019757159220238001919213269 : ℚ) / 1441151880758558720000000000000000
def A_iv : IV := ivRat 3 80
def B_iv : IV := ivRat 3 5
def s_iv : IV := ivRat 5496 125
def h_rats : List (ℤ × ℕ) := [(1, 1), (51, 40), (1503, 1280), (24327, 25600), (5878737, 8192000), (850403529, 1638400000), (95554432431, 262144000000), (131364151731, 524288000000), (56856186077013, 335544320000000), (1518444909363411, 13421772800000000), (802723849382334339, 10737418240000000000), (10519129707243308217, 214748364800000000000), (437974011720907789401, 13743895347200000000000), (11328322624408143270513, 549755813888000000000000), (1165945820881391975507499, 87960930222080000000000000), (18665590047294032970035157, 2199023255552000000000000000), (15238650456089999084859406929, 2814749767106560000000000000000)]
def h_iv : List IV := mkIVList h_rats

lemma hA : InIV A_iv (3 / 4 * (1 + (aQ : ℝ))) := by
  have heq : ((3 : ℤ) : ℝ) / (80 : ℕ) = 3 / 4 * (1 + (aQ : ℝ)) := by
    unfold aQ; push_cast; norm_num
  exact inIV_eq (inIV_ivRat (by decide : 0 < 80)) heq

lemma hB : InIV B_iv (3 / 4 * (1 + (bQ : ℝ))) := by
  have heq : ((3 : ℤ) : ℝ) / (5 : ℕ) = 3 / 4 * (1 + (bQ : ℝ)) := by
    unfold bQ; push_cast; norm_num
  exact inIV_eq (inIV_ivRat (by decide : 0 < 5)) heq

lemma hh : List.Forall₂ InIV h_iv (h_rats.map fun pq => (pq.1 : ℝ) / pq.2) :=
  inIV_mkIVList h_rats (by decide)

lemma hs : InIV s_iv (sQ : ℝ) := by
  have heq : ((5496 : ℤ) : ℝ) / (125 : ℕ) = (sQ : ℝ) := by
    unfold sQ; push_cast; norm_num
  exact inIV_eq (inIV_ivRat (by decide : 0 < 125)) heq

lemma h_cubic_eq (t : ℝ) :
    cubicAt (fun x => (3 / 4 * (1 + x)) ^ 20) (aQ : ℝ) (bQ : ℝ) t =
      (c0 : ℝ) + (c1 : ℝ) * t + (c2 : ℝ) * t ^ 2 + (c3 : ℝ) * t ^ 3 := by
  simp only [cubicAt, deriv_scaled_pow, aQ, bQ, c0, c1, c2, c3]
  norm_num; ring

lemma hR_eq (u : ℝ) :
    remPower 20 (3 / 4) (aQ : ℝ) (bQ : ℝ) u =
      (3 / 4 * (1 + u) - 3 / 4 * (1 + (aQ : ℝ))) ^ 2 *
      (3 / 4 * (1 + u) - 3 / 4 * (1 + (bQ : ℝ))) ^ 2 *
      evalHR (h_rats.map fun pq => (pq.1 : ℝ) / pq.2) (3 / 4 * (1 + u)) := by
  simp only [remPower, cubicAt, deriv_scaled_pow, evalHR, List.map_cons, List.map_nil, List.foldl, h_rats, aQ, bQ]
  norm_num; ring

theorem cubic_ok : cubicPositive 20 (aQ : ℝ) (bQ : ℝ) := by
  refine ⟨(c0 : ℝ), (c1 : ℝ), (c2 : ℝ), (c3 : ℝ), ?_, ?_, ?_, fun t => ?_⟩
  · unfold c1; norm_num
  · unfold c2; norm_num
  · unfold c3; norm_num
  · simpa only [show ∀ x : ℝ, 3 * (1 + x) / 4 = 3 / 4 * (1 + x) from fun x => by ring] using h_cubic_eq t

theorem remSum8_val_eq : remSum8 20 (aQ : ℝ) (bQ : ℝ) = (remSum8Q 20 c0 c1 c2 c3 : ℝ) :=
  remSum8_eq h_cubic_eq

private theorem powSqrt2_val : powSqrt2 (1 / 2) (1 / 4) 20 = ((22619537 : ℚ) / 1073741824, (3998607 : ℚ) / 268435456) := by
  have hp0 : powSqrt2 (1 / 2) (1 / 4) 0 = (1, 0) := rfl
  have hp1 : powSqrt2 (1 / 2) (1 / 4) 1 = ((1 : ℚ) / 2, (1 : ℚ) / 4) := by rw [powSqrt2, hp0]; unfold mulSqrt2; norm_num
  have hp2 : powSqrt2 (1 / 2) (1 / 4) 2 = ((3 : ℚ) / 8, (1 : ℚ) / 4) := by rw [powSqrt2, hp1]; unfold mulSqrt2; norm_num
  have hp3 : powSqrt2 (1 / 2) (1 / 4) 3 = ((5 : ℚ) / 16, (7 : ℚ) / 32) := by rw [powSqrt2, hp2]; unfold mulSqrt2; norm_num
  have hp4 : powSqrt2 (1 / 2) (1 / 4) 4 = ((17 : ℚ) / 64, (3 : ℚ) / 16) := by rw [powSqrt2, hp3]; unfold mulSqrt2; norm_num
  have hp5 : powSqrt2 (1 / 2) (1 / 4) 5 = ((29 : ℚ) / 128, (41 : ℚ) / 256) := by rw [powSqrt2, hp4]; unfold mulSqrt2; norm_num
  have hp6 : powSqrt2 (1 / 2) (1 / 4) 6 = ((99 : ℚ) / 512, (35 : ℚ) / 256) := by rw [powSqrt2, hp5]; unfold mulSqrt2; norm_num
  have hp7 : powSqrt2 (1 / 2) (1 / 4) 7 = ((169 : ℚ) / 1024, (239 : ℚ) / 2048) := by rw [powSqrt2, hp6]; unfold mulSqrt2; norm_num
  have hp8 : powSqrt2 (1 / 2) (1 / 4) 8 = ((577 : ℚ) / 4096, (51 : ℚ) / 512) := by rw [powSqrt2, hp7]; unfold mulSqrt2; norm_num
  have hp9 : powSqrt2 (1 / 2) (1 / 4) 9 = ((985 : ℚ) / 8192, (1393 : ℚ) / 16384) := by rw [powSqrt2, hp8]; unfold mulSqrt2; norm_num
  have hp10 : powSqrt2 (1 / 2) (1 / 4) 10 = ((3363 : ℚ) / 32768, (1189 : ℚ) / 16384) := by rw [powSqrt2, hp9]; unfold mulSqrt2; norm_num
  have hp11 : powSqrt2 (1 / 2) (1 / 4) 11 = ((5741 : ℚ) / 65536, (8119 : ℚ) / 131072) := by rw [powSqrt2, hp10]; unfold mulSqrt2; norm_num
  have hp12 : powSqrt2 (1 / 2) (1 / 4) 12 = ((19601 : ℚ) / 262144, (3465 : ℚ) / 65536) := by rw [powSqrt2, hp11]; unfold mulSqrt2; norm_num
  have hp13 : powSqrt2 (1 / 2) (1 / 4) 13 = ((33461 : ℚ) / 524288, (47321 : ℚ) / 1048576) := by rw [powSqrt2, hp12]; unfold mulSqrt2; norm_num
  have hp14 : powSqrt2 (1 / 2) (1 / 4) 14 = ((114243 : ℚ) / 2097152, (40391 : ℚ) / 1048576) := by rw [powSqrt2, hp13]; unfold mulSqrt2; norm_num
  have hp15 : powSqrt2 (1 / 2) (1 / 4) 15 = ((195025 : ℚ) / 4194304, (275807 : ℚ) / 8388608) := by rw [powSqrt2, hp14]; unfold mulSqrt2; norm_num
  have hp16 : powSqrt2 (1 / 2) (1 / 4) 16 = ((665857 : ℚ) / 16777216, (29427 : ℚ) / 1048576) := by rw [powSqrt2, hp15]; unfold mulSqrt2; norm_num
  have hp17 : powSqrt2 (1 / 2) (1 / 4) 17 = ((1136689 : ℚ) / 33554432, (1607521 : ℚ) / 67108864) := by rw [powSqrt2, hp16]; unfold mulSqrt2; norm_num
  have hp18 : powSqrt2 (1 / 2) (1 / 4) 18 = ((3880899 : ℚ) / 134217728, (1372105 : ℚ) / 67108864) := by rw [powSqrt2, hp17]; unfold mulSqrt2; norm_num
  have hp19 : powSqrt2 (1 / 2) (1 / 4) 19 = ((6625109 : ℚ) / 268435456, (9369319 : ℚ) / 536870912) := by rw [powSqrt2, hp18]; unfold mulSqrt2; norm_num
  have hp20 : powSqrt2 (1 / 2) (1 / 4) 20 = ((22619537 : ℚ) / 1073741824, (3998607 : ℚ) / 268435456) := by rw [powSqrt2, hp19]; unfold mulSqrt2; norm_num
  exact hp20

theorem tail_le : remSum8 20 (aQ : ℝ) (bQ : ℝ) / 4 ≤ (sQ : ℝ) / 2 := by
  rw [remSum8_val_eq]
  have hq : remSum8Q 20 c0 c1 c2 c3 / 4 ≤ sQ / 2 := by
    unfold remSum8Q cubicSumQ shiftPow8 c0 c1 c2 c3 sQ
    rw [powSqrt2_val]
    norm_num
  exact_mod_cast hq

theorem thr_le : remSum8 20 (aQ : ℝ) (bQ : ℝ) / 4 ≤ (thr : ℝ) / S_nat := by
  rw [remSum8_val_eq]
  have hq : remSum8Q 20 c0 c1 c2 c3 / 4 ≤ (thr : ℚ) / S_nat := by
    unfold remSum8Q cubicSumQ shiftPow8 c0 c1 c2 c3 thr S_nat
    rw [powSqrt2_val]
    norm_num
  exact_mod_cast hq

theorem q0_ok : 0 < (q0Q : ℝ) → normalizedJ 20 < (3 * (1 - (q0Q : ℝ)) / 2) ^ 20 := by
  intro _
  rw [normalizedJ_eq]
  have hq : shiftPow8 20 < (3 * (1 - q0Q) / 2) ^ 20 := by
    unfold shiftPow8 q0Q
    rw [powSqrt2_val]
    norm_num
  exact_mod_cast hq

end Sphere.Work.M438.C20
