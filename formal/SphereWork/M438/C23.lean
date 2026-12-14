import SphereWork.M438.Leaf

namespace Sphere.Work.M438.C23

open Sphere.Tasks Sphere.Work.M438

def kVal : ℕ := 23
def aQ : ℚ := (-19 : ℚ) / 20
def bQ : ℚ := (-2 : ℚ) / 5
def sQ : ℚ := (72257 : ℚ) / 1000
def q0Q : ℚ := (1347 : ℚ) / 5000
def thr : ℤ := 72212263939216
def c0 : ℚ := (10814512231491651800597609996063787 : ℚ) / 23058430092136939520000000000000000000000
def c1 : ℚ := (19194628955840794352481003108524961 : ℚ) / 9223372036854775808000000000000000000000
def c2 : ℚ := (10412135329997795948585830640782017 : ℚ) / 3689348814741910323200000000000000000000
def c3 : ℚ := (8941980088391131716580372801988727 : ℚ) / 7378697629483820646400000000000000000000
def A_iv : IV := ivRat 3 80
def B_iv : IV := ivRat 9 20
def s_iv : IV := ivRat 72257 1000
def h_rats : List (ℤ × ℕ) := [(1, 1), (39, 40), (4347, 6400), (53001, 128000), (9630981, 40960000), (209337453, 1638400000), (17662846959, 262144000000), (45570145023, 1310720000000), (29605757466681, 1677721600000000), (593336005300467, 67108864000000000), (47071323087098211, 10737418240000000000), (462802084133596623, 214748364800000000000), (72282565509603454701, 68719476736000000000000), (1402589356271453082681, 2748779069440000000000000), (108294662402643238358103, 439804651110400000000000000), (520213010191838375132097, 4398046511104000000000000000), (159292811396673267895780641, 2814749767106560000000000000000), (607551393089149501745114739, 22517998136852480000000000000000), (46198703890819817214182378127, 3602879701896396800000000000000000), (437883367312987832725610716881, 72057594037927936000000000000000000)]
def h_iv : List IV := mkIVList h_rats

lemma hA : InIV A_iv (3 / 4 * (1 + (aQ : ℝ))) := by
  have heq : ((3 : ℤ) : ℝ) / (80 : ℕ) = 3 / 4 * (1 + (aQ : ℝ)) := by
    unfold aQ; push_cast; norm_num
  exact inIV_eq (inIV_ivRat (by decide : 0 < 80)) heq

lemma hB : InIV B_iv (3 / 4 * (1 + (bQ : ℝ))) := by
  have heq : ((9 : ℤ) : ℝ) / (20 : ℕ) = 3 / 4 * (1 + (bQ : ℝ)) := by
    unfold bQ; push_cast; norm_num
  exact inIV_eq (inIV_ivRat (by decide : 0 < 20)) heq

lemma hh : List.Forall₂ InIV h_iv (h_rats.map fun pq => (pq.1 : ℝ) / pq.2) :=
  inIV_mkIVList h_rats (by decide)

lemma hs : InIV s_iv (sQ : ℝ) := by
  have heq : ((72257 : ℤ) : ℝ) / (1000 : ℕ) = (sQ : ℝ) := by
    unfold sQ; push_cast; norm_num
  exact inIV_eq (inIV_ivRat (by decide : 0 < 1000)) heq

lemma h_cubic_eq (t : ℝ) :
    cubicAt (fun x => (3 / 4 * (1 + x)) ^ 23) (aQ : ℝ) (bQ : ℝ) t =
      (c0 : ℝ) + (c1 : ℝ) * t + (c2 : ℝ) * t ^ 2 + (c3 : ℝ) * t ^ 3 := by
  simp only [cubicAt, deriv_scaled_pow, aQ, bQ, c0, c1, c2, c3]
  norm_num; ring

lemma hR_eq (u : ℝ) :
    remPower 23 (3 / 4) (aQ : ℝ) (bQ : ℝ) u =
      (3 / 4 * (1 + u) - 3 / 4 * (1 + (aQ : ℝ))) ^ 2 *
      (3 / 4 * (1 + u) - 3 / 4 * (1 + (bQ : ℝ))) ^ 2 *
      evalHR (h_rats.map fun pq => (pq.1 : ℝ) / pq.2) (3 / 4 * (1 + u)) := by
  simp only [remPower, cubicAt, deriv_scaled_pow, evalHR, List.map_cons, List.map_nil, List.foldl, h_rats, aQ, bQ]
  norm_num; ring

theorem cubic_ok : cubicPositive 23 (aQ : ℝ) (bQ : ℝ) := by
  refine ⟨(c0 : ℝ), (c1 : ℝ), (c2 : ℝ), (c3 : ℝ), ?_, ?_, ?_, fun t => ?_⟩
  · unfold c1; norm_num
  · unfold c2; norm_num
  · unfold c3; norm_num
  · simpa only [show ∀ x : ℝ, 3 * (1 + x) / 4 = 3 / 4 * (1 + x) from fun x => by ring] using h_cubic_eq t

theorem remSum8_val_eq : remSum8 23 (aQ : ℝ) (bQ : ℝ) = (remSum8Q 23 c0 c1 c2 c3 : ℝ) :=
  remSum8_eq h_cubic_eq

private theorem powSqrt2_val : powSqrt2 (1 / 2) (1 / 4) 23 = ((225058681 : ℚ) / 17179869184, (318281039 : ℚ) / 34359738368) := by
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
  have hp21 : powSqrt2 (1 / 2) (1 / 4) 21 = ((38613965 : ℚ) / 2147483648, (54608393 : ℚ) / 4294967296) := by rw [powSqrt2, hp20]; unfold mulSqrt2; norm_num
  have hp22 : powSqrt2 (1 / 2) (1 / 4) 22 = ((131836323 : ℚ) / 8589934592, (46611179 : ℚ) / 4294967296) := by rw [powSqrt2, hp21]; unfold mulSqrt2; norm_num
  have hp23 : powSqrt2 (1 / 2) (1 / 4) 23 = ((225058681 : ℚ) / 17179869184, (318281039 : ℚ) / 34359738368) := by rw [powSqrt2, hp22]; unfold mulSqrt2; norm_num
  exact hp23

theorem tail_le : remSum8 23 (aQ : ℝ) (bQ : ℝ) / 4 ≤ (sQ : ℝ) / 2 := by
  rw [remSum8_val_eq]
  have hq : remSum8Q 23 c0 c1 c2 c3 / 4 ≤ sQ / 2 := by
    unfold remSum8Q cubicSumQ shiftPow8 c0 c1 c2 c3 sQ
    rw [powSqrt2_val]
    norm_num
  exact_mod_cast hq

theorem thr_le : remSum8 23 (aQ : ℝ) (bQ : ℝ) / 4 ≤ (thr : ℝ) / S_nat := by
  rw [remSum8_val_eq]
  have hq : remSum8Q 23 c0 c1 c2 c3 / 4 ≤ (thr : ℚ) / S_nat := by
    unfold remSum8Q cubicSumQ shiftPow8 c0 c1 c2 c3 thr S_nat
    rw [powSqrt2_val]
    norm_num
  exact_mod_cast hq

theorem q0_ok : 0 < (q0Q : ℝ) → normalizedJ 23 < (3 * (1 - (q0Q : ℝ)) / 2) ^ 23 := by
  intro _
  rw [normalizedJ_eq]
  have hq : shiftPow8 23 < (3 * (1 - q0Q) / 2) ^ 23 := by
    unfold shiftPow8 q0Q
    rw [powSqrt2_val]
    norm_num
  exact_mod_cast hq

end Sphere.Work.M438.C23
