import SphereTasks.Part1B
import SphereTasks.Part5
import SphereWork.M559.Cert
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace Sphere.Work.M559
open Sphere.Tasks Filter
open scoped RealInnerProductSpace BigOperators Topology

noncomputable section

@[simp] private lemma xyz_0 (a b c : ℝ) : xyz a b c 0 = a := rfl
@[simp] private lemma xyz_1 (a b c : ℝ) : xyz a b c 1 = b := rfl
@[simp] private lemma xyz_2 (a b c : ℝ) : xyz a b c 2 = c := rfl

def S_real : ℝ := (S_val : ℝ)
def K_real : ℝ := (K_val : ℝ)

lemma S_real_pos : 0 < S_real := by unfold S_real S_val; norm_num
lemma K_real_pos : 0 < K_real := by unfold K_real K_val; norm_num
lemma S_eq_K_sq : S_real = K_real * K_real := by unfold S_real K_real S_val K_val; norm_num
lemma S_val_pos_int : (0 : ℤ) < (S_val : ℤ) := by unfold S_val; decide

def IV.Mem (a : IV) (x : ℝ) : Prop :=
  (a.lo : ℝ) / S_real ≤ x ∧ x ≤ (a.hi : ℝ) / S_real

lemma mem_ivZero : ivZero.Mem 0 := by
  simp [IV.Mem, ivZero]

lemma mem_ivOne : ivOne.Mem 1 := by
  unfold IV.Mem ivOne S_real
  have hne : (S_val : ℝ) ≠ 0 := by unfold S_val; norm_num
  simp only [Int.cast_natCast, div_self hne]
  exact ⟨le_rfl, le_rfl⟩

lemma mem_ivAdd {a b : IV} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (ivAdd a b).Mem (x + y) := by
  rcases hx with ⟨hx1, hx2⟩
  rcases hy with ⟨hy1, hy2⟩
  simp only [IV.Mem, ivAdd, Int.cast_add, add_div]
  exact ⟨by linarith, by linarith⟩

lemma mem_ivNeg {a : IV} {x : ℝ} (hx : a.Mem x) : (ivNeg a).Mem (-x) := by
  rcases hx with ⟨hx1, hx2⟩
  simp only [IV.Mem, ivNeg, Int.cast_neg, neg_div]
  exact ⟨by linarith, by linarith⟩

lemma mem_ivSub {a b : IV} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (ivSub a b).Mem (x - y) := by
  rw [sub_eq_add_neg]
  exact mem_ivAdd hx (mem_ivNeg hy)

private lemma ediv_mul_le_real (z : ℤ) :
    ((z / (S_val : ℤ) : ℤ) : ℝ) * S_real ≤ (z : ℝ) := by
  have h : (z / (S_val : ℤ)) * (S_val : ℤ) ≤ z := Int.ediv_mul_le z S_val_pos_int.ne'
  have hR : ((z / (S_val : ℤ) : ℤ) : ℝ) * ((S_val : ℤ) : ℝ) ≤ (z : ℝ) := by exact_mod_cast h
  simpa [S_real] using hR

private lemma cdiv_mul_ge_real (z : ℤ) :
    (z : ℝ) ≤ ((-((-z) / (S_val : ℤ)) : ℤ) : ℝ) * S_real := by
  have h := ediv_mul_le_real (-z)
  simp only [Int.cast_neg] at h ⊢
  linarith

lemma mem_ivMul {a b : IV} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (ivMul a b).Mem (x * y) := by
  unfold ivMul
  split_ifs with hz
  · simp only [Bool.or_eq_true, beq_iff_eq] at hz
    rcases hz with rfl | rfl
    · have hx0 : x = 0 := by
        rcases hx with ⟨h1, h2⟩; simp only [ivZero, Int.cast_zero, zero_div] at h1 h2; linarith
      rw [hx0, zero_mul]; exact mem_ivZero
    · have hy0 : y = 0 := by
        rcases hy with ⟨h1, h2⟩; simp only [ivZero, Int.cast_zero, zero_div] at h1 h2; linarith
      rw [hy0, mul_zero]; exact mem_ivZero
  · rcases hx with ⟨hx1, hx2⟩
    rcases hy with ⟨hy1, hy2⟩
    have hS := S_real_pos
    have hX1 : (a.lo : ℝ) ≤ x * S_real := (div_le_iff₀ hS).mp hx1
    have hX2 : x * S_real ≤ (a.hi : ℝ) := (le_div_iff₀ hS).mp hx2
    have hY1 : (b.lo : ℝ) ≤ y * S_real := (div_le_iff₀ hS).mp hy1
    have hY2 : y * S_real ≤ (b.hi : ℝ) := (le_div_iff₀ hS).mp hy2
    let X := x * S_real
    let Y := y * S_real
    let p1 := a.lo * b.lo
    let p2 := a.lo * b.hi
    let p3 := a.hi * b.lo
    let p4 := a.hi * b.hi
    have hlo_int : ((min (min p1 p2) (min p3 p4) : ℤ) : ℝ) ≤ X * Y := by
      dsimp only [p1, p2, p3, p4]
      simp only [Int.cast_min, Int.cast_mul]
      rcases le_total 0 Y with hY | hY
      · rcases le_total 0 (a.lo : ℝ) with ha | ha
        · exact min_le_of_left_le (min_le_of_left_le (by nlinarith))
        · exact min_le_of_left_le (min_le_of_right_le (by nlinarith))
      · rcases le_total 0 (a.hi : ℝ) with ha | ha
        · exact min_le_of_right_le (min_le_of_left_le (by nlinarith))
        · exact min_le_of_right_le (min_le_of_right_le (by nlinarith))
    have hhi_int : X * Y ≤ ((max (max p1 p2) (max p3 p4) : ℤ) : ℝ) := by
      dsimp only [p1, p2, p3, p4]
      simp only [Int.cast_max, Int.cast_mul]
      rcases le_total 0 Y with hY | hY
      · rcases le_total 0 (a.hi : ℝ) with ha | ha
        · exact le_max_of_le_right (le_max_of_le_right (by nlinarith))
        · exact le_max_of_le_right (le_max_of_le_left (by nlinarith))
      · rcases le_total 0 (a.lo : ℝ) with ha | ha
        · exact le_max_of_le_left (le_max_of_le_right (by nlinarith))
        · exact le_max_of_le_left (le_max_of_le_left (by nlinarith))
    have hXY : X * Y = (x * y) * (S_real * S_real) := by dsimp only [X, Y]; ring
    constructor
    · rw [div_le_iff₀ hS]
      have hd := ediv_mul_le_real (min (min p1 p2) (min p3 p4))
      have hmul : (((min (min p1 p2) (min p3 p4) / (S_val : ℤ) : ℤ) : ℝ)) * S_real ≤
          ((x * y) * S_real) * S_real := by linarith
      exact le_of_mul_le_mul_right hmul hS
    · rw [le_div_iff₀ hS]
      have hd := cdiv_mul_ge_real (max (max p1 p2) (max p3 p4))
      have hmul : ((x * y) * S_real) * S_real ≤
          (((-((-max (max p1 p2) (max p3 p4)) / (S_val : ℤ)) : ℤ) : ℝ)) * S_real := by linarith
      exact le_of_mul_le_mul_right hmul hS

lemma mem_ivInv {a : IV} {x : ℝ} (hpos : 0 < a.lo) (hx : a.Mem x) :
    (ivInv a).Mem x⁻¹ := by
  rcases hx with ⟨hx1, hx2⟩
  have hS := S_real_pos
  have halo : (0 : ℝ) < (a.lo : ℝ) := by exact_mod_cast hpos
  have hahi : (0 : ℝ) < (a.hi : ℝ) := by
    have : (a.lo : ℝ) / S_real ≤ (a.hi : ℝ) / S_real := le_trans hx1 hx2
    have hle : (a.lo : ℝ) ≤ (a.hi : ℝ) := (div_le_div_iff_of_pos_right hS).mp this
    linarith
  have hxpos : 0 < x := lt_of_lt_of_le (div_pos halo hS) hx1
  have hahi_int : (a.hi : ℤ) ≠ 0 := by exact_mod_cast hahi.ne'
  have halo_int : (a.lo : ℤ) ≠ 0 := hpos.ne'
  have hs2_lo : ((((S_val : ℤ) * (S_val : ℤ)) / a.hi : ℤ) : ℝ) * (a.hi : ℝ) ≤ S_real * S_real := by
    have h : (((S_val : ℤ) * (S_val : ℤ)) / a.hi) * a.hi ≤ (S_val : ℤ) * (S_val : ℤ) :=
      Int.ediv_mul_le _ hahi_int
    have hR : ((((S_val : ℤ) * (S_val : ℤ)) / a.hi : ℤ) : ℝ) * (a.hi : ℝ) ≤
        ((S_val : ℤ) : ℝ) * ((S_val : ℤ) : ℝ) := by exact_mod_cast h
    simpa [S_real] using hR
  have hs2_hi : S_real * S_real ≤ ((-(-((S_val : ℤ) * (S_val : ℤ)) / a.lo) : ℤ) : ℝ) * (a.lo : ℝ) := by
    have h : (-((S_val : ℤ) * (S_val : ℤ)) / a.lo) * a.lo ≤ -((S_val : ℤ) * (S_val : ℤ)) :=
      Int.ediv_mul_le _ halo_int
    have hR : ((-((S_val : ℤ) * (S_val : ℤ)) / a.lo : ℤ) : ℝ) * (a.lo : ℝ) ≤
        -(((S_val : ℤ) : ℝ) * ((S_val : ℤ) : ℝ)) := by exact_mod_cast h
    simp only [Int.cast_neg]
    have hs : S_real * S_real = ((S_val : ℤ) : ℝ) * ((S_val : ℤ) : ℝ) := by simp [S_real]
    linarith
  simp only [IV.Mem, ivInv]
  have hX1 : (a.lo : ℝ) ≤ x * S_real := (div_le_iff₀ hS).mp hx1
  have hX2 : x * S_real ≤ (a.hi : ℝ) := (le_div_iff₀ hS).mp hx2
  constructor
  · rw [div_le_iff₀ hS]
    have hnn : (0 : ℝ) ≤ (((S_val : ℤ) * (S_val : ℤ)) / a.hi : ℤ) := by
      exact_mod_cast Int.ediv_nonneg (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) (by exact_mod_cast hahi.le)
    have hmul : (((((S_val : ℤ) * (S_val : ℤ)) / a.hi : ℤ) : ℝ) * x) * S_real ≤ S_real * S_real := by
      have h0 := le_trans (mul_le_mul_of_nonneg_left hX2 hnn) hs2_lo
      rwa [← mul_assoc] at h0
    have h1 : ((((S_val : ℤ) * (S_val : ℤ)) / a.hi : ℤ) : ℝ) * x ≤ S_real :=
      le_of_mul_le_mul_right hmul hS
    rw [mul_comm x⁻¹ S_real]
    exact (le_mul_inv_iff₀ hxpos).mpr h1
  · rw [le_div_iff₀ hS]
    have hge0 : (0 : ℝ) ≤ -((-((S_val : ℤ) * (S_val : ℤ)) / a.lo) : ℤ) := by
      have hm : ((-((S_val : ℤ) * (S_val : ℤ)) / a.lo : ℤ) : ℝ) * (a.lo : ℝ) ≤ 0 := by
        have h := Int.ediv_mul_le (-((S_val : ℤ) * (S_val : ℤ))) halo_int
        have hR : ((-((S_val : ℤ) * (S_val : ℤ)) / a.lo : ℤ) : ℝ) * (a.lo : ℝ) ≤
            -(((S_val : ℤ) : ℝ) * ((S_val : ℤ) : ℝ)) := by exact_mod_cast h
        nlinarith [mul_nonneg (Nat.cast_nonneg S_val : (0 : ℝ) ≤ S_val) (Nat.cast_nonneg S_val : (0 : ℝ) ≤ S_val)]
      nlinarith
    have hmul : S_real * S_real ≤ ((-(-((S_val : ℤ) * (S_val : ℤ)) / a.lo) : ℤ) : ℝ) * x * S_real := by
      have h0 := le_trans hs2_hi (mul_le_mul_of_nonneg_left hX1 hge0)
      rwa [← mul_assoc] at h0
    have h1 : S_real ≤ ((-(-((S_val : ℤ) * (S_val : ℤ)) / a.lo) : ℤ) : ℝ) * x :=
      le_of_mul_le_mul_right hmul hS
    rw [mul_comm x⁻¹ S_real]
    exact (mul_inv_le_iff₀ hxpos).mpr h1

lemma logHeight_bounds : 0 < logHeight ∧ logHeight < 1 := by
  have hs_lo : (7 : ℝ) < Real.sqrt 58 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs_hi : Real.sqrt 58 < (8 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  unfold logHeight
  constructor <;> linarith

noncomputable def z0 : ℝ := Real.sqrt logHeight
noncomputable def r0 : ℝ := Real.sqrt (1 - logHeight)
noncomputable def s2 : ℝ := Real.sqrt 2 / 2

lemma z0_pos : 0 < z0 := Real.sqrt_pos.mpr logHeight_bounds.1
lemma r0_pos : 0 < r0 := Real.sqrt_pos.mpr (by linarith [logHeight_bounds.2])
lemma s2_pos : 0 < s2 := by unfold s2; positivity
lemma z0_sq : z0 ^ 2 = logHeight := Real.sq_sqrt logHeight_bounds.1.le
lemma r0_sq : r0 ^ 2 = 1 - logHeight := Real.sq_sqrt (by linarith [logHeight_bounds.2])
lemma s2_sq_val : s2 ^ 2 = (1 / 2 : ℝ) := by
  unfold s2; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma logHeight_iv_bounds :
    (5348447 : ℝ) / S_real ≤ logHeight ∧ logHeight ≤ (5348448 : ℝ) / S_real := by
  have h58_lo : (127771470 : ℝ) ≤ Real.sqrt 58 * S_real := by
    rw [show (127771470 : ℝ) = Real.sqrt (127771470 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    have : Real.sqrt (127771470 ^ 2) ≤ Real.sqrt (58 * S_real ^ 2) :=
      Real.sqrt_le_sqrt (by unfold S_real S_val; norm_num)
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq S_real_pos.le] at this
    exact this
  have h58_hi : Real.sqrt 58 * S_real ≤ (127771471 : ℝ) := by
    have : Real.sqrt (58 * S_real ^ 2) ≤ (127771471 : ℝ) :=
      (Real.sqrt_le_iff).mpr ⟨by norm_num, by unfold S_real S_val; norm_num⟩
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq S_real_pos.le] at this
    exact this
  constructor
  · have hq0 : (5348447 : ℝ) ≤ (2 * (127771470 : ℝ) - 13 * S_real) / 7 := by
      unfold S_real S_val; norm_num
    have hlog : (2 * (127771470 : ℝ) - 13 * S_real) / (7 * S_real) ≤ logHeight := by
      rw [div_le_iff₀ (mul_pos (by norm_num) S_real_pos)]
      unfold logHeight; linarith
    rw [div_le_iff₀ S_real_pos]
    have hm := mul_le_mul_of_nonneg_right hlog S_real_pos.le
    calc (5348447 : ℝ) ≤ (2 * (127771470 : ℝ) - 13 * S_real) / 7 := hq0
      _ = (2 * (127771470 : ℝ) - 13 * S_real) / (7 * S_real) * S_real := by
        field_simp [S_real_pos.ne']
      _ ≤ logHeight * S_real := hm
  · have hq0 : (2 * (127771471 : ℝ) - 13 * S_real) / 7 ≤ (5348448 : ℝ) := by
      unfold S_real S_val; norm_num
    have hlog : logHeight ≤ (2 * (127771471 : ℝ) - 13 * S_real) / (7 * S_real) := by
      rw [le_div_iff₀ (mul_pos (by norm_num) S_real_pos)]
      unfold logHeight; linarith
    rw [le_div_iff₀ S_real_pos]
    have hm := mul_le_mul_of_nonneg_right hlog S_real_pos.le
    calc logHeight * S_real ≤ (2 * (127771471 : ℝ) - 13 * S_real) / (7 * S_real) * S_real := hm
      _ = (2 * (127771471 : ℝ) - 13 * S_real) / 7 := by
        field_simp [S_real_pos.ne']
      _ ≤ (5348448 : ℝ) := hq0

lemma z0IV_mem : z0IV.Mem z0 := by
  have ⟨hl1, hl2⟩ := logHeight_iv_bounds
  have hq1 : (9472700 : ℝ) ^ 2 ≤ logHeight * S_real ^ 2 := by
    have hnum : (9472700 : ℝ) ^ 2 ≤ ((5348447 : ℝ) / S_real) * S_real ^ 2 := by
      unfold S_real S_val; norm_num
    exact le_trans hnum (mul_le_mul_of_nonneg_right hl1 (sq_nonneg S_real))
  have hq2 : logHeight * S_real ^ 2 ≤ (9472702 : ℝ) ^ 2 := by
    have hnum : ((5348448 : ℝ) / S_real) * S_real ^ 2 ≤ (9472702 : ℝ) ^ 2 := by
      unfold S_real S_val; norm_num
    exact le_trans (mul_le_mul_of_nonneg_right hl2 (sq_nonneg S_real)) hnum
  simp only [IV.Mem, z0IV]
  constructor
  · rw [div_le_iff₀ S_real_pos]
    exact (sq_le_sq₀ (by norm_num) (mul_nonneg z0_pos.le S_real_pos.le)).mp (by rw [mul_pow, z0_sq]; exact hq1)
  · rw [le_div_iff₀ S_real_pos]
    exact (sq_le_sq₀ (mul_nonneg z0_pos.le S_real_pos.le) (by norm_num)).mp (by rw [mul_pow, z0_sq]; exact hq2)

lemma r0IV_mem : r0IV.Mem r0 := by
  have ⟨hl1, hl2⟩ := logHeight_iv_bounds
  have hr1 : (13847126 : ℝ) ^ 2 ≤ (1 - logHeight) * S_real ^ 2 := by
    have hlo_sq : (13847126 : ℝ) ^ 2 ≤ (1 - (5348448 : ℝ) / S_real) * S_real ^ 2 := by
      unfold S_real S_val; norm_num
    have h1m : 1 - (5348448 : ℝ) / S_real ≤ 1 - logHeight := sub_le_sub_left hl2 1
    exact le_trans hlo_sq (mul_le_mul_of_nonneg_right h1m (sq_nonneg S_real))
  have hr2 : (1 - logHeight) * S_real ^ 2 ≤ (13847127 : ℝ) ^ 2 := by
    have hhi_sq : (1 - (5348447 : ℝ) / S_real) * S_real ^ 2 ≤ (13847127 : ℝ) ^ 2 := by
      unfold S_real S_val; norm_num
    have h2m : 1 - logHeight ≤ 1 - (5348447 : ℝ) / S_real := sub_le_sub_left hl1 1
    exact le_trans (mul_le_mul_of_nonneg_right h2m (sq_nonneg S_real)) hhi_sq
  simp only [IV.Mem, r0IV]
  constructor
  · rw [div_le_iff₀ S_real_pos]
    exact (sq_le_sq₀ (by norm_num) (mul_nonneg r0_pos.le S_real_pos.le)).mp (by rw [mul_pow, r0_sq]; exact hr1)
  · rw [le_div_iff₀ S_real_pos]
    exact (sq_le_sq₀ (mul_nonneg r0_pos.le S_real_pos.le) (by norm_num)).mp (by rw [mul_pow, r0_sq]; exact hr2)

lemma s2IV_mem : s2IV.Mem s2 := by
  have h1 : (11863283 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) * S_real ^ 2 := by unfold S_real S_val; norm_num
  have h2 : (1 / 2 : ℝ) * S_real ^ 2 ≤ (11863284 : ℝ) ^ 2 := by unfold S_real S_val; norm_num
  simp only [IV.Mem, s2IV]
  constructor
  · rw [div_le_iff₀ S_real_pos]
    exact (sq_le_sq₀ (by norm_num) (mul_nonneg s2_pos.le S_real_pos.le)).mp (by rw [mul_pow, s2_sq_val]; exact h1)
  · rw [le_div_iff₀ S_real_pos]
    exact (sq_le_sq₀ (mul_nonneg s2_pos.le S_real_pos.le) (by norm_num)).mp (by rw [mul_pow, s2_sq_val]; exact h2)

/-! ## Calculus for rieszNormal 0 -/

lemma rieszNormal0_eq : rieszNormal 0 = fun t => -Real.log (1 - t) := by
  ext t; simp [rieszNormal]

lemma rieszNormal0_contDiffOn : ContDiffOn ℝ 2 (rieszNormal 0) (Set.Iio 1) := by
  rw [rieszNormal0_eq]
  intro t ht
  have hne : (1 : ℝ) - t ≠ 0 := by linarith [Set.mem_Iio.mp ht]
  have hsub : ContDiffAt ℝ 2 (fun s : ℝ => 1 - s) t := contDiffAt_const.sub contDiffAt_id
  exact ((hsub.log hne).neg).contDiffWithinAt

lemma rieszNormal0_deriv {t : ℝ} (ht : t < 1) :
    deriv (rieszNormal 0) t = (1 - t)⁻¹ := by
  rw [rieszNormal0_eq]
  have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id' t).const_sub 1
  have hlog : HasDerivAt (fun s : ℝ => Real.log (1 - s)) ((-1) / (1 - t)) t :=
    hsub.log (by linarith)
  have hneg : HasDerivAt (fun s : ℝ => -Real.log (1 - s)) (-((-1) / (1 - t))) t := hlog.neg
  rw [hneg.deriv, neg_div, neg_neg, one_div]

lemma rieszNormal0_iteratedDeriv2 {t : ℝ} (ht : t < 1) :
    iteratedDeriv 2 (rieszNormal 0) t = (1 - t)⁻¹ ^ 2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have heq : deriv (rieszNormal 0) =ᶠ[𝓝 t] fun s => (1 - s)⁻¹ :=
    Filter.eventually_of_mem (isOpen_Iio.mem_nhds (Set.mem_Iio.mpr ht)) fun _ hs => rieszNormal0_deriv hs
  rw [heq.deriv_eq]
  have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id' t).const_sub 1
  have hinv : HasDerivAt (fun s : ℝ => (1 - s)⁻¹) (-(-1) / (1 - t) ^ 2) t :=
    hsub.fun_inv (by linarith : (1 : ℝ) - t ≠ 0)
  rw [hinv.deriv, neg_neg, one_div, inv_pow]

/-! ## Geometry of antiprism logHeight and orthonormal tangent frame -/

lemma inner_xyz (x y z u v w : ℝ) :
    ⟪xyz x y z, xyz u v w⟫ = x * u + y * v + z * w := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  change u * x + v * y + w * z = _
  ring

def zRingR (i : Fin 8) : ℝ := if i.1 < 4 then z0 else -z0

def cosRingR (i : Fin 8) : ℝ :=
  match i.1 with
  | 0 => 1 | 1 => 0 | 2 => -1 | 3 => 0
  | 4 => s2 | 5 => -s2 | 6 => -s2 | _ => s2

def sinRingR (i : Fin 8) : ℝ :=
  match i.1 with
  | 0 => 0 | 1 => 1 | 2 => 0 | 3 => -1
  | 4 => s2 | 5 => s2 | 6 => -s2 | _ => -s2

def xReal (i : Fin 8) : E :=
  xyz (r0 * cosRingR i) (r0 * sinRingR i) (zRingR i)

def ehVec (i : Fin 8) : E :=
  xyz (-zRingR i * cosRingR i) (-zRingR i * sinRingR i) r0

def epVec (i : Fin 8) : E :=
  xyz (-sinRingR i) (cosRingR i) 0

lemma ring_sq (i : Fin 8) : cosRingR i ^ 2 + sinRingR i ^ 2 = 1 := by
  fin_cases i <;> simp [cosRingR, sinRingR] <;> nlinarith [s2_sq_val]

lemma zRing_sq (i : Fin 8) : zRingR i ^ 2 = logHeight := by
  fin_cases i <;> simp [zRingR, z0_sq]

private lemma antiprism_0 : antiprism logHeight 0 = xReal 0 := by
  have hls : Real.sqrt logHeight ^ 2 = logHeight := Real.sq_sqrt logHeight_bounds.1.le
  dsimp [antiprism, polar, xReal, cosRingR, sinRingR, zRingR]
  simp [Real.cos_zero, Real.sin_zero, z0, r0, hls]

private lemma antiprism_1 : antiprism logHeight 1 = xReal 1 := by
  have hls : Real.sqrt logHeight ^ 2 = logHeight := Real.sq_sqrt logHeight_bounds.1.le
  dsimp [antiprism, polar, xReal, cosRingR, sinRingR, zRingR]
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two, z0, r0, hls]

private lemma antiprism_2 : antiprism logHeight 2 = xReal 2 := by
  have hls : Real.sqrt logHeight ^ 2 = logHeight := Real.sq_sqrt logHeight_bounds.1.le
  dsimp [antiprism, polar, xReal, cosRingR, sinRingR, zRingR]
  rw [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, Real.cos_pi, Real.sin_pi]
  ext k; fin_cases k <;> simp [z0, r0, hls]

private lemma antiprism_3 : antiprism logHeight 3 = xReal 3 := by
  have hls : Real.sqrt logHeight ^ 2 = logHeight := Real.sq_sqrt logHeight_bounds.1.le
  dsimp [antiprism, polar, xReal, cosRingR, sinRingR, zRingR]
  rw [show (3 : ℝ) * (Real.pi / 2) = 2 * Real.pi - Real.pi / 2 by ring,
    Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ext k; fin_cases k <;> simp [z0, r0, hls]

private lemma antiprism_4 : antiprism logHeight 4 = xReal 4 := by
  have hls : Real.sqrt logHeight ^ 2 = logHeight := Real.sq_sqrt logHeight_bounds.1.le
  dsimp [antiprism, polar, xReal, cosRingR, sinRingR, zRingR, s2]
  ext k; fin_cases k <;> simp [Real.cos_pi_div_four, Real.sin_pi_div_four, z0, r0, hls]

private lemma antiprism_5 : antiprism logHeight 5 = xReal 5 := by
  have hls : Real.sqrt logHeight ^ 2 = logHeight := Real.sq_sqrt logHeight_bounds.1.le
  dsimp [antiprism, polar, xReal, cosRingR, sinRingR, zRingR, s2]
  rw [show ((1 : ℕ) : ℝ) * (Real.pi / 2) + Real.pi / 4 = Real.pi - Real.pi / 4 by norm_num; ring,
    Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
  ext k; fin_cases k <;> simp [z0, r0, hls]

private lemma antiprism_6 : antiprism logHeight 6 = xReal 6 := by
  have hls : Real.sqrt logHeight ^ 2 = logHeight := Real.sq_sqrt logHeight_bounds.1.le
  dsimp [antiprism, polar, xReal, cosRingR, sinRingR, zRingR, s2]
  rw [show (2 : ℝ) * (Real.pi / 2) + Real.pi / 4 = Real.pi + Real.pi / 4 by ring,
    Real.cos_add, Real.sin_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_four, Real.sin_pi_div_four]
  ext k; fin_cases k <;> simp [z0, r0, hls]

private lemma antiprism_7 : antiprism logHeight 7 = xReal 7 := by
  have hls : Real.sqrt logHeight ^ 2 = logHeight := Real.sq_sqrt logHeight_bounds.1.le
  dsimp [antiprism, polar, xReal, cosRingR, sinRingR, zRingR, s2]
  rw [show (3 : ℝ) * (Real.pi / 2) + Real.pi / 4 = 2 * Real.pi - Real.pi / 4 by ring,
    Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
  ext k; fin_cases k <;> simp [z0, r0, hls]

lemma antiprism_eq_explicit (i : Fin 8) :
    antiprism logHeight i = xReal i := by
  fin_cases i
  · exact antiprism_0
  · exact antiprism_1
  · exact antiprism_2
  · exact antiprism_3
  · exact antiprism_4
  · exact antiprism_5
  · exact antiprism_6
  · exact antiprism_7

lemma tan_decomp (i : Fin 8) (w : E) (hw : ⟪antiprism logHeight i, w⟫ = 0) :
    w = ⟪w, ehVec i⟫ • ehVec i + ⟪w, epVec i⟫ • epVec i := by
  have hx := antiprism_eq_explicit i
  have hw' : w = xyz (w 0) (w 1) (w 2) := by ext k; fin_cases k <;> rfl
  have h1 : ⟪w, ehVec i⟫ = -zRingR i * cosRingR i * w 0 - zRingR i * sinRingR i * w 1 + r0 * w 2 := by
    conv_lhs => rw [hw', ehVec, inner_xyz]
    ring
  have h2 : ⟪w, epVec i⟫ = -sinRingR i * w 0 + cosRingR i * w 1 := by
    conv_lhs => rw [hw', epVec, inner_xyz]
    ring
  rw [hx, hw', xReal, inner_xyz] at hw
  have hcs : cosRingR i ^ 2 + sinRingR i ^ 2 - 1 = 0 := sub_eq_zero.mpr (ring_sq i)
  have hz2 : zRingR i ^ 2 + r0 ^ 2 - 1 = 0 := by rw [zRing_sq, r0_sq]; ring
  ext k
  fin_cases k
  · rw [h1, h2]; simp [ehVec, epVec, xyz]
    linear_combination -(w 0 * cosRingR i ^ 2 + w 1 * cosRingR i * sinRingR i) * hz2 -
      w 0 * hcs + (r0 * cosRingR i) * hw
  · rw [h1, h2]; simp [ehVec, epVec, xyz]
    linear_combination -(w 1 * sinRingR i ^ 2 + w 0 * cosRingR i * sinRingR i) * hz2 -
      w 1 * hcs + (r0 * sinRingR i) * hw
  · rw [h1, h2]; simp [ehVec, epVec, xyz]
    linear_combination -w 2 * hz2 + zRingR i * hw

/-! ## Interval soundness for xIV, ehIV, epIV, hessianIV -/

def E.IVMem (iv : IV3) (v : E) : Prop :=
  iv.1.Mem (v 0) ∧ iv.2.1.Mem (v 1) ∧ iv.2.2.Mem (v 2)

lemma e_mem_zero : E.IVMem iv3Zero 0 := by
  simp [E.IVMem, iv3Zero, mem_ivZero]

lemma dotIV_mem {uIV vIV : IV3} {u v : E} (hu : E.IVMem uIV u) (hv : E.IVMem vIV v) :
    (dotIV uIV vIV).Mem ⟪u, v⟫ := by
  have hu' : u = xyz (u 0) (u 1) (u 2) := by ext k; fin_cases k <;> rfl
  have hv' : v = xyz (v 0) (v 1) (v 2) := by ext k; fin_cases k <;> rfl
  rw [hu', hv', inner_xyz]
  exact mem_ivAdd (mem_ivAdd (mem_ivMul hu.1 hv.1) (mem_ivMul hu.2.1 hv.2.1)) (mem_ivMul hu.2.2 hv.2.2)

lemma zRingIV_mem (i : Fin 8) : (zRingIV i).Mem (zRingR i) := by
  fin_cases i <;> simp [zRingIV, zRingR, z0IV_mem, mem_ivNeg]

lemma cosRingIV_mem (i : Fin 8) : (cosRingIV i).Mem (cosRingR i) := by
  fin_cases i <;> simp [cosRingIV, cosRingR, mem_ivOne, mem_ivZero, s2IV_mem, mem_ivNeg]

lemma sinRingIV_mem (i : Fin 8) : (sinRingIV i).Mem (sinRingR i) := by
  fin_cases i <;> simp [sinRingIV, sinRingR, mem_ivOne, mem_ivZero, s2IV_mem, mem_ivNeg]

lemma xIV_mem (i : Fin 8) : E.IVMem (xIV i) (xReal i) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [xIV, xReal, xyz, mem_ivMul, r0IV_mem, cosRingIV_mem, sinRingIV_mem, zRingIV_mem]

lemma ehIV_mem (i : Fin 8) : E.IVMem (ehIV i) (ehVec i) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [ehIV, ehVec, xyz, mem_ivNeg, mem_ivMul, r0IV_mem, cosRingIV_mem, sinRingIV_mem, zRingIV_mem]

lemma epIV_mem (i : Fin 8) : E.IVMem (epIV i) (epVec i) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [epIV, epVec, xyz, mem_ivNeg, cosRingIV_mem, sinRingIV_mem, mem_ivZero]

def bvecReal (a : Fin 13) (i : Fin 8) : E :=
  let info := basisCoordIdx a
  if i.1 = info.2 then (if info.1 then ehVec i else epVec i)
  else 0

lemma bvecIV_mem (a : Fin 13) (i : Fin 8) : E.IVMem (bvecIV a i) (bvecReal a i) := by
  dsimp only [bvecIV, bvecReal]
  split_ifs with h1 h2
  · exact ehIV_mem i
  · exact epIV_mem i
  · exact e_mem_zero

/-! ## Rotational invariance of secondVar at a minimum & gauge fixing -/

lemma firstVar_eq_zero_of_min (hM125 : M125) (hM558 : M558) (u : Points 8)
    (hu : Tangent (antiprism logHeight) u) :
    firstVar (rieszNormal 0) (antiprism logHeight) u = 0 := by
  obtain ⟨hfn, hfn0, _, _, hmin0⟩ := hM558
  obtain ⟨_, ⟨hMin, _⟩⟩ := hmin0 0 le_rfl
  rw [hfn0] at hMin
  obtain ⟨hev, hd1, _⟩ := hM125 8 (rieszNormal 0) (antiprism logHeight) u rieszNormal0_contDiffOn hMin.1 hu
  have hsp0 : sphericalPath (antiprism logHeight) u 0 = antiprism logHeight := by
    ext i k; simp [sphericalPath]
  have hloc : IsLocalMin (fun s => Energy (dot (rieszNormal 0)) (sphericalPath (antiprism logHeight) u s)) 0 :=
    hev.mono fun s hs => by dsimp only; rw [hsp0]; exact hMin.2 _ hs
  exact hloc.hasDerivAt_eq_zero hd1

lemma rotational_tangent (X w : Points 8) (hw : Rotational X w) : Tangent X w := by
  rcases hw with ⟨A, hA, hwi⟩
  intro i
  rw [hwi i]
  have h0 := hA (X i) (X i)
  have hc := real_inner_comm (X i) (A (X i))
  linarith

lemma secondVar_sub_rotational (hM125 : M125) (hM558 : M558)
    (v : Points 8) (_hv : Tangent (antiprism logHeight) v)
    (w : Points 8) (hw : Rotational (antiprism logHeight) w) :
    secondVar (rieszNormal 0) (antiprism logHeight) (fun i => v i - w i) =
      secondVar (rieszNormal 0) (antiprism logHeight) v := by
  let X := antiprism logHeight
  rcases hw with ⟨A, hA, hwi⟩
  obtain ⟨hfn, hfn0, _, _, hmin0⟩ := id hM558
  obtain ⟨_, ⟨hMin, _⟩⟩ := hmin0 0 le_rfl
  rw [hfn0] at hMin
  have hUnit := hMin.1.2
  have hcomm : ∀ x y : E, ⟪x, y⟫ = ⟪y, x⟫ := fun x y => real_inner_comm y x
  let u1 : Points 8 := fun i => A (v i) + ⟪v i, A (X i)⟫ • X i
  have hu1 : Tangent X u1 := fun i => by
    dsimp [u1]
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hUnit i, one_pow, mul_one]
    have h0 := hA (X i) (v i)
    have h1 := hcomm (A (X i)) (v i)
    have h2 := hcomm (X i) (A (v i))
    linarith
  let u2 : Points 8 := fun i => A (A (X i)) + ‖A (X i)‖ ^ 2 • X i
  have hu2 : Tangent X u2 := fun i => by
    dsimp [u2]
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hUnit i, one_pow, mul_one]
    have h0 := hA (X i) (A (X i))
    rw [real_inner_self_eq_norm_sq] at h0
    linarith
  have hf1 : firstVar (rieszNormal 0) X u1 = 0 := firstVar_eq_zero_of_min hM125 hM558 u1 hu1
  have hf2 : firstVar (rieszNormal 0) X u2 = 0 := firstVar_eq_zero_of_min hM125 hM558 u2 hu2
  have heq_sum :
      secondVar (rieszNormal 0) X (fun i => v i - w i) - secondVar (rieszNormal 0) X v =
        2 * firstVar (rieszNormal 0) X u1 - firstVar (rieszNormal 0) X u2 := by
    simp only [secondVar, firstVar, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hwi' := hwi i
    have hwj' := hwi j
    have hed_w : edgeD X (fun k => v k - w k) i j = edgeD X v i j := by
      simp only [edgeD, hwi', hwj', inner_sub_left, inner_sub_right]
      have h0 := hA (X i) (X j)
      have hc := hcomm (A (X i)) (X j)
      linarith
    have hed1 : edgeD X u1 i j = -(⟪v i, w j⟫ + ⟪w i, v j⟫ - ⟪X i, X j⟫ * (⟪v i, w i⟫ + ⟪v j, w j⟫)) := by
      simp only [edgeD, u1, hwi', hwj', inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      have hi := hA (v i) (X j); have hj := hA (v j) (X i)
      have hc1 := hcomm (A (v i)) (X j)
      have hc2 := hcomm (A (v j)) (X i)
      have hc3 := hcomm (v i) (A (X j))
      have hc4 := hcomm (A (X i)) (v j)
      have hc5 := hcomm (v j) (A (X j))
      linarith
    have hed2 : edgeD X u2 i j = -(2 * ⟪w i, w j⟫ - ⟪X i, X j⟫ * (‖w i‖ ^ 2 + ‖w j‖ ^ 2)) := by
      simp only [edgeD, u2, hwi', hwj', inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      have hi := hA (A (X i)) (X j); have hj := hA (X i) (A (X j))
      have hc1 := hcomm (A (A (X i))) (X j)
      have hc2 := hcomm (A (X i)) (A (X j))
      have hc3 := hcomm (A (X i)) (X j)
      linarith
    have hvw_norm : ∀ k, ‖v k - w k‖ ^ 2 = ‖v k‖ ^ 2 - 2 * ⟪v k, w k⟫ + ‖w k‖ ^ 2 := fun k =>
      norm_sub_sq_real (v k) (w k)
    have hinner_vw : ⟪v i - w i, v j - w j⟫ = ⟪v i, v j⟫ - ⟪v i, w j⟫ - ⟪w i, v j⟫ + ⟪w i, w j⟫ := by
      simp only [inner_sub_left, inner_sub_right]; ring
    rw [hed_w, hed1, hed2, hvw_norm i, hvw_norm j, hinner_vw]
    ring
  linarith

def crossVec (c x : E) : E :=
  xyz (c 1 * x 2 - c 2 * x 1) (c 2 * x 0 - c 0 * x 2) (c 0 * x 1 - c 1 * x 0)

def crossLin (c : E) : E →ₗ[ℝ] E where
  toFun := crossVec c
  map_add' x y := by ext k; fin_cases k <;> simp [crossVec, xyz] <;> ring
  map_smul' r x := by ext k; fin_cases k <;> simp [crossVec, xyz] <;> ring

lemma crossLin_skew (c x y : E) : ⟪crossLin c x, y⟫ + ⟪x, crossLin c y⟫ = 0 := by
  have hx : x = xyz (x 0) (x 1) (x 2) := by ext k; fin_cases k <;> rfl
  have hy : y = xyz (y 0) (y 1) (y 2) := by ext k; fin_cases k <;> rfl
  dsimp [crossLin, crossVec]
  conv_lhs => arg 1; rw [hy, inner_xyz]
  conv_lhs => arg 2; rw [hx, inner_xyz]
  ring

lemma gauge_fix (v : Points 8) (hv : Tangent (antiprism logHeight) v) (hnr : ¬ Rotational (antiprism logHeight) v) :
    ∃ (w : Points 8), Rotational (antiprism logHeight) w ∧
      let v' := fun i => v i - w i
      Tangent (antiprism logHeight) v' ∧ v' ≠ 0 ∧
      v' 0 2 = 0 ∧ v' 1 2 = 0 ∧ v' 0 1 = 0 := by
  let X := antiprism logHeight
  let c : E := xyz (v 1 2 / r0) (-(v 0 2 / r0)) ((v 0 1 + (v 1 2 / r0) * z0) / r0)
  let w : Points 8 := fun i => crossLin c (X i)
  have hw_rot : Rotational X w := ⟨crossLin c, crossLin_skew c, fun i => rfl⟩
  have hr0_ne : r0 ≠ 0 := r0_pos.ne'
  refine ⟨w, hw_rot, fun i => ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := hv i
    have h2 := rotational_tangent X w hw_rot i
    dsimp only [X] at h2
    rw [inner_sub_right, h1, h2, sub_zero]
  · intro heq
    apply hnr
    refine ⟨crossLin c, crossLin_skew c, fun i => ?_⟩
    have h0 : v i - w i = 0 := congrFun heq i
    exact sub_eq_zero.mp h0
  · have hX0 := antiprism_eq_explicit 0
    have hc1 : c 1 = -(v 0 2 / r0) := rfl
    have hc0 : c 0 = v 1 2 / r0 := rfl
    dsimp [w, crossLin, crossVec, X]
    rw [hX0]
    simp [xReal, cosRingR, sinRingR, zRingR, xyz, hc0, hc1]
    field_simp [hr0_ne]; ring
  · have hX1 := antiprism_eq_explicit 1
    have hc0 : c 0 = v 1 2 / r0 := rfl
    dsimp [w, crossLin, crossVec, X]
    rw [hX1]
    simp [xReal, cosRingR, sinRingR, zRingR, xyz, hc0]
    field_simp [hr0_ne]; ring
  · have hX0 := antiprism_eq_explicit 0
    have hc0 : c 0 = v 1 2 / r0 := rfl
    have hc2 : c 2 = (v 0 1 + (v 1 2 / r0) * z0) / r0 := rfl
    dsimp [w, crossLin, crossVec, X]
    rw [hX0]
    simp [xReal, cosRingR, sinRingR, zRingR, xyz, hc0, hc2]
    field_simp [hr0_ne]; ring

/-! ## Bilinear expansion in 13 orthonormal coordinates -/

def coordsOfTan (v' : Points 8) : Fin 13 → ℝ := fun a =>
  let info := basisCoordIdx a
  if h : info.2 < 8 then
    let i : Fin 8 := ⟨info.2, h⟩
    if info.1 then ⟪v' i, ehVec i⟫ else ⟪v' i, epVec i⟫
  else 0

lemma sum_univ_13 (f : Fin 13 → E) :
    (∑ a : Fin 13, f a) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 := by
  have h : (Finset.univ : Finset (Fin 13)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} := by decide
  rw [h]; simp [Finset.sum_insert, Finset.sum_singleton, add_assoc]

lemma v_eq_sum_bvec (v' : Points 8) (hv' : Tangent (antiprism logHeight) v')
    (h02 : v' 0 2 = 0) (h12 : v' 1 2 = 0) (h01 : v' 0 1 = 0) (i : Fin 8) :
    v' i = ∑ a : Fin 13, coordsOfTan v' a • bvecReal a i := by
  have hd := tan_decomp i (v' i) (hv' i)
  have ha0 : ⟪v' 0, ehVec 0⟫ = 0 := by
    have h0 : v' 0 = xyz (v' 0 0) (v' 0 1) (v' 0 2) := by ext k; fin_cases k <;> rfl
    conv_lhs => rw [h0, ehVec, inner_xyz]
    have hx := antiprism_eq_explicit 0
    have ht0 := hv' 0
    rw [hx, h0, xReal, inner_xyz] at ht0
    simp [cosRingR, sinRingR, zRingR] at ht0 ⊢
    rw [h02] at ht0 ⊢
    have hzero : v' 0 0 = 0 := (mul_eq_zero.mp (by linarith : r0 * v' 0 0 = 0)).resolve_left r0_pos.ne'
    rw [hzero]; ring
  have hb0 : ⟪v' 0, epVec 0⟫ = 0 := by
    have h0 : v' 0 = xyz (v' 0 0) (v' 0 1) (v' 0 2) := by ext k; fin_cases k <;> rfl
    conv_lhs => rw [h0, epVec, inner_xyz]
    simp [cosRingR, sinRingR, h01]
  have ha1 : ⟪v' 1, ehVec 1⟫ = 0 := by
    have h1 : v' 1 = xyz (v' 1 0) (v' 1 1) (v' 1 2) := by ext k; fin_cases k <;> rfl
    conv_lhs => rw [h1, ehVec, inner_xyz]
    have hx := antiprism_eq_explicit 1
    have ht1 := hv' 1
    rw [hx, h1, xReal, inner_xyz] at ht1
    simp [cosRingR, sinRingR, zRingR] at ht1 ⊢
    rw [h12] at ht1 ⊢
    have hzero : v' 1 1 = 0 := (mul_eq_zero.mp (by linarith : r0 * v' 1 1 = 0)).resolve_left r0_pos.ne'
    rw [hzero]; ring
  rw [hd, sum_univ_13]
  fin_cases i <;>
    simp [coordsOfTan, bvecReal, basisCoordIdx, ha0, hb0, ha1, add_comm]

lemma coordsOfTan_ne_zero (v' : Points 8) (hv' : Tangent (antiprism logHeight) v')
    (h02 : v' 0 2 = 0) (h12 : v' 1 2 = 0) (h01 : v' 0 1 = 0) (hne : v' ≠ 0) :
    0 < ∑ a : Fin 13, coordsOfTan v' a ^ 2 := by
  have hge : 0 ≤ ∑ a : Fin 13, coordsOfTan v' a ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine lt_of_le_of_ne hge ?_
  intro heq
  apply hne
  ext i k
  have hzero : ∀ a : Fin 13, coordsOfTan v' a = 0 := fun a => by
    have h1 := Finset.single_le_sum (f := fun b : Fin 13 => coordsOfTan v' b ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    exact sq_eq_zero_iff.mp (by linarith [sq_nonneg (coordsOfTan v' a)])
  have hvi := v_eq_sum_bvec v' hv' h02 h12 h01 i
  simp [hzero] at hvi
  rw [hvi]; rfl

lemma edge_omt_pos (i j : Fin 8) (hij : i < j) :
    0 < 1 - ⟪antiprism logHeight i, antiprism logHeight j⟫ := by
  have hchk := (List.all_eq_true.mp (List.all_eq_true.mp omtPos_ok i (List.mem_finRange i)) j
    (List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hij⟩))
  simp only [decide_eq_true_eq] at hchk
  have hmem : (ivSub ivOne (dotIV (xIV i) (xIV j))).Mem (1 - ⟪antiprism logHeight i, antiprism logHeight j⟫) := by
    rw [antiprism_eq_explicit i, antiprism_eq_explicit j]
    exact mem_ivSub mem_ivOne (dotIV_mem (xIV_mem i) (xIV_mem j))
  have hlo : (0 : ℝ) < ((ivSub ivOne (dotIV (xIV i) (xIV j))).lo : ℝ) / S_real :=
    div_pos (by exact_mod_cast hchk) S_real_pos
  linarith [hmem.1]

def edgeBilinReal (u w : Points 8) (i j : Fin 8) : ℝ :=
  let X := antiprism logHeight
  let t := ⟪X i, X j⟫
  let omt := 1 - t
  let inv1 := omt⁻¹
  let inv2 := inv1 * inv1
  (edgeD X u i j * edgeD X w i j) * inv2 +
    ((⟪u i, w j⟫ + ⟪w i, u j⟫) - t * (⟪u i, w i⟫ + ⟪u j, w j⟫)) * inv1

def secondVarBilin (u w : Points 8) : ℝ :=
  ∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j => i < j), edgeBilinReal u w i j

def hessianReal (a b : Fin 13) : ℝ :=
  secondVarBilin (bvecReal a) (bvecReal b)

lemma secondVar_eq_bilin (v' : Points 8) :
    secondVar (rieszNormal 0) (antiprism logHeight) v' = secondVarBilin v' v' := by
  simp only [secondVar, secondVarBilin, edgeBilinReal]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  have hij : i < j := (Finset.mem_filter.mp hj).2
  have homt : 0 < 1 - ⟪antiprism logHeight i, antiprism logHeight j⟫ := edge_omt_pos i j hij
  have ht : ⟪antiprism logHeight i, antiprism logHeight j⟫ < 1 := by linarith
  rw [rieszNormal0_deriv ht, rieszNormal0_iteratedDeriv2 ht]
  simp only [real_inner_self_eq_norm_sq]
  ring

lemma edgeD_sum (x : Fin 13 → ℝ) (i j : Fin 8) :
    edgeD (antiprism logHeight) (fun k => ∑ a : Fin 13, x a • bvecReal a k) i j =
      ∑ a : Fin 13, x a * edgeD (antiprism logHeight) (bvecReal a) i j := by
  dsimp only [edgeD]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => by ring

lemma pair_dot_sum (x : Fin 13 → ℝ) (i j : Fin 8) :
    ⟪∑ a : Fin 13, x a • bvecReal a i, ∑ b : Fin 13, x b • bvecReal b j⟫ =
      ∑ a : Fin 13, ∑ b : Fin 13, ⟪bvecReal a i, bvecReal b j⟫ * (x a * x b) := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [real_inner_smul_left, real_inner_smul_right]
  ring

private lemma sum_swap2 {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    ∑ a : α, ∑ b : β, f a b = ∑ b : β, ∑ a : α, f a b := Finset.sum_comm

private lemma sum_filter_comm {β : Type*} (s : Finset (Fin 8)) (f : Fin 8 → β → ℝ) [Fintype β] :
    (∑ j ∈ s, ∑ b : β, f j b) = ∑ b : β, ∑ j ∈ s, f j b := Finset.sum_comm

lemma secondVarBilin_eq_sum (x : Fin 13 → ℝ) :
    secondVarBilin (fun i => ∑ a : Fin 13, x a • bvecReal a i) (fun i => ∑ b : Fin 13, x b • bvecReal b i) =
      ∑ a : Fin 13, ∑ b : Fin 13, hessianReal a b * (x a * x b) := by
  have hedge : ∀ i j : Fin 8,
      edgeBilinReal (fun k => ∑ a : Fin 13, x a • bvecReal a k) (fun k => ∑ b : Fin 13, x b • bvecReal b k) i j =
        ∑ a : Fin 13, ∑ b : Fin 13, edgeBilinReal (bvecReal a) (bvecReal b) i j * (x a * x b) := by
    intro i j
    dsimp only [edgeBilinReal]
    rw [edgeD_sum x i j]
    have hp1 : (∑ a : Fin 13, x a * edgeD (antiprism logHeight) (bvecReal a) i j) *
        (∑ b : Fin 13, x b * edgeD (antiprism logHeight) (bvecReal b) i j) =
        ∑ a : Fin 13, ∑ b : Fin 13,
          (edgeD (antiprism logHeight) (bvecReal a) i j * edgeD (antiprism logHeight) (bvecReal b) i j) * (x a * x b) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    have hswap_dot :
        (∑ a : Fin 13, ∑ b : Fin 13, ⟪bvecReal b i, bvecReal a j⟫ * (x a * x b)) =
          ∑ a : Fin 13, ∑ b : Fin 13, ⟪bvecReal a i, bvecReal b j⟫ * (x a * x b) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hp1, pair_dot_sum x i j, pair_dot_sum x i i, pair_dot_sum x j j]
    set t1 := ∑ a : Fin 13, ∑ b : Fin 13, ⟪bvecReal a i, bvecReal b j⟫ * (x a * x b)
    have hsplit_t1 :
        (t1 + t1) =
          (∑ a : Fin 13, ∑ b : Fin 13, ⟪bvecReal a i, bvecReal b j⟫ * (x a * x b)) +
            (∑ a : Fin 13, ∑ b : Fin 13, ⟪bvecReal b i, bvecReal a j⟫ * (x a * x b)) := by
      rw [hswap_dot]
    rw [hsplit_t1]
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  simp only [secondVarBilin, hessianReal]
  simp_rw [hedge]
  have h1 : ∀ i : Fin 8,
      (∑ j ∈ Finset.univ.filter (fun j => i < j),
        ∑ a : Fin 13, ∑ b : Fin 13, edgeBilinReal (bvecReal a) (bvecReal b) i j * (x a * x b)) =
      ∑ a : Fin 13, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        ∑ b : Fin 13, edgeBilinReal (bvecReal a) (bvecReal b) i j * (x a * x b) :=
    fun i => sum_filter_comm _ (fun j a => ∑ b : Fin 13, edgeBilinReal (bvecReal a) (bvecReal b) i j * (x a * x b))
  simp_rw [h1]
  rw [sum_swap2 (fun i a => ∑ j ∈ Finset.univ.filter (fun j => i < j),
    ∑ b : Fin 13, edgeBilinReal (bvecReal a) (bvecReal b) i j * (x a * x b))]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h2 : ∀ i : Fin 8,
      (∑ j ∈ Finset.univ.filter (fun j => i < j),
        ∑ b : Fin 13, edgeBilinReal (bvecReal a) (bvecReal b) i j * (x a * x b)) =
      ∑ b : Fin 13, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        edgeBilinReal (bvecReal a) (bvecReal b) i j * (x a * x b) :=
    fun i => sum_filter_comm _ (fun j b => edgeBilinReal (bvecReal a) (bvecReal b) i j * (x a * x b))
  simp_rw [h2]
  rw [sum_swap2 (fun i b => ∑ j ∈ Finset.univ.filter (fun j => i < j),
    edgeBilinReal (bvecReal a) (bvecReal b) i j * (x a * x b))]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [← Finset.sum_mul]

/-! ## Interval enclosure and positive definite margin check -/

lemma edgeBilinIV_mem (a b : Fin 13) {i j : Fin 8} (hij : i < j) :
    (edgeBilinIV a b i j).Mem (edgeBilinReal (bvecReal a) (bvecReal b) i j) := by
  have hchk := (List.all_eq_true.mp (List.all_eq_true.mp omtPos_ok i (List.mem_finRange i)) j
    (List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hij⟩))
  simp only [decide_eq_true_eq] at hchk
  have hx_fn : antiprism logHeight = xReal := funext antiprism_eq_explicit
  dsimp only [edgeBilinIV, edgeBilinReal]
  rw [hx_fn]
  have ht := dotIV_mem (xIV_mem i) (xIV_mem j)
  have homt := mem_ivSub mem_ivOne ht
  have hinv1 := mem_ivInv hchk homt
  have hinv2 := mem_ivMul hinv1 hinv1
  have hua_i := bvecIV_mem a i
  have hua_j := bvecIV_mem a j
  have hvb_i := bvecIV_mem b i
  have hvb_j := bvecIV_mem b j
  have heda : (ivAdd (dotIV (bvecIV a i) (xIV j)) (dotIV (xIV i) (bvecIV a j))).Mem
      (edgeD xReal (bvecReal a) i j) :=
    mem_ivAdd (dotIV_mem hua_i (xIV_mem j)) (dotIV_mem (xIV_mem i) hua_j)
  have hedb : (ivAdd (dotIV (bvecIV b i) (xIV j)) (dotIV (xIV i) (bvecIV b j))).Mem
      (edgeD xReal (bvecReal b) i j) :=
    mem_ivAdd (dotIV_mem hvb_i (xIV_mem j)) (dotIV_mem (xIV_mem i) hvb_j)
  have hterm1 := mem_ivMul (mem_ivMul heda hedb) hinv2
  have huv := mem_ivAdd (dotIV_mem hua_i hvb_j) (dotIV_mem hvb_i hua_j)
  have hdiag := mem_ivAdd (dotIV_mem hua_i hvb_i) (dotIV_mem hua_j hvb_j)
  have hterm2 := mem_ivMul (mem_ivSub huv (mem_ivMul ht hdiag)) hinv1
  exact mem_ivAdd hterm1 hterm2

private lemma foldl_ivAdd_mem {α : Type*} (l : List α) (fIV : α → IV) (fR : α → ℝ)
    (hf : ∀ x ∈ l, (fIV x).Mem (fR x)) (accIV : IV) (accR : ℝ) (hacc : accIV.Mem accR) :
    (l.foldl (fun s x => ivAdd s (fIV x)) accIV).Mem (accR + (l.map fR).sum) := by
  induction l generalizing accIV accR with
  | nil => simpa using hacc
  | cons x xs ih =>
    rw [List.foldl_cons, List.map_cons, List.sum_cons, ← add_assoc]
    exact ih (fun y hy => hf y (by simp [hy])) (ivAdd accIV (fIV x)) (accR + fR x)
      (mem_ivAdd hacc (hf x (by simp)))

lemma sum_filter_finRange_8 (i : Fin 8) (f : Fin 8 → ℝ) :
    (((List.finRange 8).filter (fun j => decide (i < j))).map f).sum =
      ∑ j ∈ Finset.univ.filter (fun j => i < j), f j := by
  rw [Finset.sum_filter, Fin.sum_univ_eight]
  fin_cases i <;>
    simp [List.finRange, Fin.reduceLT] <;>
    ring

lemma sum_finRange_8 (f : Fin 8 → ℝ) :
    ((List.finRange 8).map f).sum = ∑ i : Fin 8, f i := by
  simp [List.finRange, Fin.sum_univ_eight, add_assoc]

private lemma foldl_ivAdd_shift {α : Type*} (l : List α) (f : α → IV) (acc : IV) :
    l.foldl (fun s x => ivAdd s (f x)) acc = ivAdd acc (l.foldl (fun s x => ivAdd s (f x)) ivZero) := by
  induction l generalizing acc with
  | nil => cases acc; simp [ivAdd, ivZero]
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons, ih (ivAdd acc (f x)), ih (ivAdd ivZero (f x))]
    rcases acc with ⟨al, ah⟩; rcases f x with ⟨fl, fh⟩
    rcases xs.foldl (fun s x => ivAdd s (f x)) ivZero with ⟨rl, rh⟩
    simp [ivAdd, ivZero, add_assoc]

lemma hessianIV_mem (a b : Fin 13) : (hessianIV a b).Mem (hessianReal a b) := by
  unfold hessianIV hessianReal secondVarBilin
  let rowIV : Fin 8 → IV := fun i =>
    ((List.finRange 8).filter (fun j => i < j)).foldl (fun s j => ivAdd s (edgeBilinIV a b i j)) ivZero
  let rowR : Fin 8 → ℝ := fun i => ∑ j ∈ Finset.univ.filter (fun j => i < j), edgeBilinReal (bvecReal a) (bvecReal b) i j
  have hrow : ∀ i ∈ List.finRange 8, (rowIV i).Mem (rowR i) := by
    intro i _
    have h := foldl_ivAdd_mem ((List.finRange 8).filter (fun j => decide (i < j)))
      (edgeBilinIV a b i) (edgeBilinReal (bvecReal a) (bvecReal b) i)
      (fun j hj => by
        have hij : i < j := decide_eq_true_eq.mp (List.mem_filter.mp hj).2
        exact edgeBilinIV_mem a b hij)
      ivZero 0 mem_ivZero
    rwa [zero_add, sum_filter_finRange_8] at h
  have htot := foldl_ivAdd_mem (List.finRange 8) rowIV rowR hrow ivZero 0 mem_ivZero
  rw [zero_add, sum_finRange_8] at htot
  have hfold_eq : ∀ (l : List (Fin 8)) (acc : IV),
      l.foldl (fun a_1 i => ((List.finRange 8).filter fun j => decide (i < j)).foldl (fun s j => ivAdd s (edgeBilinIV a b i j)) a_1) acc =
        l.foldl (fun s i => ivAdd s (rowIV i)) acc := by
    intro l acc
    induction l generalizing acc with
    | nil => rfl
    | cons i is ih =>
      simp only [List.foldl_cons]
      rw [foldl_ivAdd_shift, ih]
  rw [← hfold_eq (List.finRange 8) ivZero] at htot
  exact htot

private lemma foldl_int_sum_13 (f : Fin 13 → ℤ) (acc : ℤ) :
    (((List.finRange 13).foldl (fun s k => s + f k) acc : ℤ) : ℝ) =
      (acc : ℝ) + ∑ k : Fin 13, (f k : ℝ) := by
  have hs : ∀ (l : List (Fin 13)) (a : ℤ),
      ((l.foldl (fun s k => s + f k) a : ℤ) : ℝ) = (a : ℝ) + (l.map fun k => (f k : ℝ)).sum := by
    intro l a
    induction l generalizing a with
    | nil => simp
    | cons x xs ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Int.cast_add]; ring
  rw [hs, Fin.sum_univ_def]

private lemma sum_gram_sq_13 (f : Fin 13 → Fin 13 → ℝ) (x : Fin 13 → ℝ) :
    ∑ k : Fin 13, (∑ a : Fin 13, f k a * x a) ^ 2 =
      ∑ a : Fin 13, ∑ b : Fin 13, (∑ k : Fin 13, f k a * f k b) * (x a * x b) := by
  have h1 : ∑ k : Fin 13, (∑ a : Fin 13, f k a * x a) ^ 2 =
      ∑ k : Fin 13, ∑ a : Fin 13, ∑ b : Fin 13, f k a * f k b * (x a * x b) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_mul]

def modelEntryReal (a b : Fin 13) : ℝ := (modelEntryInt a b : ℝ) / S_real

lemma modelEntryReal_quad (x : Fin 13 → ℝ) :
    (cShiftInt : ℝ) / S_real * ∑ a : Fin 13, x a ^ 2 ≤
      ∑ a : Fin 13, ∑ b : Fin 13, modelEntryReal a b * (x a * x b) := by
  have hm_eq : ∀ a b : Fin 13, modelEntryReal a b =
      (if a = b then (cShiftInt : ℝ) / S_real else 0) +
        ∑ k : Fin 13, ((rMat k a : ℝ) / K_real) * ((rMat k b : ℝ) / K_real) := by
    intro a b
    dsimp only [modelEntryReal, modelEntryInt]
    rw [Int.cast_add, foldl_int_sum_13, Int.cast_zero, zero_add]
    have hsplit : ((if a = b then cShiftInt else (0 : ℤ) : ℤ) : ℝ) / S_real =
        if a = b then (cShiftInt : ℝ) / S_real else 0 := by
      split_ifs <;> simp
    rw [add_div, hsplit, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Int.cast_mul, S_eq_K_sq]
    ring
  have hdecomp : ∑ a : Fin 13, ∑ b : Fin 13, modelEntryReal a b * (x a * x b) =
      (cShiftInt : ℝ) / S_real * ∑ a : Fin 13, x a ^ 2 +
        ∑ k : Fin 13, (∑ a : Fin 13, ((rMat k a : ℝ) / K_real) * x a) ^ 2 := by
    simp_rw [hm_eq, add_mul, Finset.sum_add_distrib]
    congr 1
    · have hdiag : ∀ a : Fin 13, ∑ b : Fin 13, (if a = b then (cShiftInt : ℝ) / S_real else 0) * (x a * x b) =
          ((cShiftInt : ℝ) / S_real) * x a ^ 2 := fun a => by
        have hif : (fun b : Fin 13 => (if a = b then (cShiftInt : ℝ) / S_real else 0) * (x a * x b)) =
            (fun b : Fin 13 => if a = b then ((cShiftInt : ℝ) / S_real) * (x a * x b) else 0) := by
          ext b; split_ifs <;> simp
        rw [Finset.sum_congr rfl fun b _ => congrFun hif b, Finset.sum_ite_eq Finset.univ a]
        simp only [Finset.mem_univ, ↓reduceIte]; ring
      simp_rw [hdiag, ← Finset.mul_sum]
    · exact (sum_gram_sq_13 (fun k a => (rMat k a : ℝ) / K_real) x).symm
  have hsq_nn : 0 ≤ ∑ k : Fin 13, (∑ a : Fin 13, ((rMat k a : ℝ) / K_real) * x a) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

lemma hessianReal_sub_model_abs_le (a b : Fin 13) :
    |hessianReal a b - modelEntryReal a b| ≤ (entryErrInt a b : ℝ) / S_real := by
  have hm := hessianIV_mem a b
  dsimp only [IV.Mem] at hm
  have hlo : (modelEntryInt a b : ℝ) - (entryErrInt a b : ℝ) ≤ ((hessianIV a b).lo : ℝ) := by
    have h1 : |modelEntryInt a b - (hessianIV a b).lo| ≤ entryErrInt a b := le_max_left _ _
    have h2 : modelEntryInt a b - (hessianIV a b).lo ≤ entryErrInt a b := (abs_le.mp h1).2
    exact_mod_cast (by omega : modelEntryInt a b - entryErrInt a b ≤ (hessianIV a b).lo)
  have hhi : ((hessianIV a b).hi : ℝ) ≤ (modelEntryInt a b : ℝ) + (entryErrInt a b : ℝ) := by
    have h1 : |(hessianIV a b).hi - modelEntryInt a b| ≤ entryErrInt a b := le_max_right _ _
    have h2 : (hessianIV a b).hi - modelEntryInt a b ≤ entryErrInt a b := (abs_le.mp h1).2
    exact_mod_cast (by omega : (hessianIV a b).hi ≤ modelEntryInt a b + entryErrInt a b)
  dsimp only [modelEntryReal]
  rw [abs_le]
  have hS := S_real_pos
  constructor
  · have := div_le_div_of_nonneg_right hlo hS.le
    rw [sub_div] at this
    linarith [hm.1]
  · have := div_le_div_of_nonneg_right hhi hS.le
    rw [add_div] at this
    linarith [hm.2]

lemma hessian_quad_pos (x : Fin 13 → ℝ) (hx : 0 < ∑ a : Fin 13, x a ^ 2) :
    0 < ∑ a : Fin 13, ∑ b : Fin 13, hessianReal a b * (x a * x b) := by
  have hquad := modelEntryReal_quad x
  have herr_term : ∀ a b : Fin 13,
      -((entryErrInt a b : ℝ) / S_real) * ((x a ^ 2 + x b ^ 2) / 2) ≤
        (hessianReal a b - modelEntryReal a b) * (x a * x b) := by
    intro a b
    have hab := hessianReal_sub_model_abs_le a b
    have hmul : |hessianReal a b - modelEntryReal a b| * |x a * x b| ≤
        ((entryErrInt a b : ℝ) / S_real) * ((x a ^ 2 + x b ^ 2) / 2) := by
      have h2 := two_mul_le_add_sq |x a| |x b|
      have hxa : |x a| ^ 2 = x a ^ 2 := sq_abs _
      have hxb : |x b| ^ 2 = x b ^ 2 := sq_abs _
      have hxy : |x a * x b| ≤ (x a ^ 2 + x b ^ 2) / 2 := by
        rw [abs_mul]; linarith
      exact mul_le_mul hab hxy (abs_nonneg _)
        (div_nonneg (by exact_mod_cast (le_trans (abs_nonneg _) (le_max_left _ _))) S_real_pos.le)
    have hneg := neg_abs_le ((hessianReal a b - modelEntryReal a b) * (x a * x b))
    rw [abs_mul] at hneg
    linarith
  have herr_sum :
      -∑ a : Fin 13, (((rowErrInt a : ℝ) + (colErrInt a : ℝ)) / (2 * S_real)) * x a ^ 2 ≤
        ∑ a : Fin 13, ∑ b : Fin 13, (hessianReal a b - modelEntryReal a b) * (x a * x b) := by
    have hs1 : ∑ a : Fin 13, ∑ b : Fin 13, ((entryErrInt a b : ℝ) / S_real) * ((x a ^ 2 + x b ^ 2) / 2) =
        ∑ a : Fin 13, (((rowErrInt a : ℝ) + (colErrInt a : ℝ)) / (2 * S_real)) * x a ^ 2 := by
      have hsep : ∀ a b : Fin 13, ((entryErrInt a b : ℝ) / S_real) * ((x a ^ 2 + x b ^ 2) / 2) =
          ((entryErrInt a b : ℝ) / (2 * S_real)) * x a ^ 2 + ((entryErrInt a b : ℝ) / (2 * S_real)) * x b ^ 2 := fun a b => by ring
      simp_rw [hsep, Finset.sum_add_distrib]
      have hrow : ∀ a : Fin 13, (∑ b : Fin 13, ((entryErrInt a b : ℝ) / (2 * S_real)) * x a ^ 2) =
          ((rowErrInt a : ℝ) / (2 * S_real)) * x a ^ 2 := fun a => by
        rw [← Finset.sum_mul, ← Finset.sum_div, rowErrInt, foldl_int_sum_13 (entryErrInt a) 0, Int.cast_zero, zero_add]
      have hcol : (∑ a : Fin 13, ∑ b : Fin 13, ((entryErrInt a b : ℝ) / (2 * S_real)) * x b ^ 2) =
          ∑ a : Fin 13, ((colErrInt a : ℝ) / (2 * S_real)) * x a ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_mul, ← Finset.sum_div, colErrInt, foldl_int_sum_13 (fun a => entryErrInt a b) 0, Int.cast_zero, zero_add]
      simp_rw [hrow]; rw [hcol, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    have hlow : -∑ a : Fin 13, ∑ b : Fin 13, ((entryErrInt a b : ℝ) / S_real) * ((x a ^ 2 + x b ^ 2) / 2) ≤
        ∑ a : Fin 13, ∑ b : Fin 13, (hessianReal a b - modelEntryReal a b) * (x a * x b) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun b _ => by simpa [neg_mul] using herr_term a b
    linarith
  have hmargin : ∀ a : Fin 13, (1 : ℝ) / (2 * S_real) * x a ^ 2 ≤
      ((cShiftInt : ℝ) / S_real - ((rowErrInt a : ℝ) + (colErrInt a : ℝ)) / (2 * S_real)) * x a ^ 2 := by
    intro a
    have hchk := List.all_eq_true.mp symMargin_ok a (List.mem_finRange a)
    simp only [decide_eq_true_eq] at hchk
    have h1 : (1 : ℤ) ≤ 2 * cShiftInt - (rowErrInt a + colErrInt a) := by omega
    have h1R : (1 : ℝ) ≤ 2 * (cShiftInt : ℝ) - ((rowErrInt a : ℝ) + (colErrInt a : ℝ)) := by exact_mod_cast h1
    have hcoeff : (1 : ℝ) / (2 * S_real) ≤ (cShiftInt : ℝ) / S_real - ((rowErrInt a : ℝ) + (colErrInt a : ℝ)) / (2 * S_real) := by
      have hdiv := div_le_div_of_nonneg_right h1R (mul_pos (by norm_num : (0 : ℝ) < 2) S_real_pos).le
      have heq : (2 * (cShiftInt : ℝ) - ((rowErrInt a : ℝ) + (colErrInt a : ℝ))) / (2 * S_real) =
          (cShiftInt : ℝ) / S_real - ((rowErrInt a : ℝ) + (colErrInt a : ℝ)) / (2 * S_real) := by
        field_simp [S_real_pos.ne']
      exact hdiv.trans_eq heq
    exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
  have hsplit : ∑ a : Fin 13, ∑ b : Fin 13, hessianReal a b * (x a * x b) =
      ∑ a : Fin 13, ∑ b : Fin 13, modelEntryReal a b * (x a * x b) +
        ∑ a : Fin 13, ∑ b : Fin 13, (hessianReal a b - modelEntryReal a b) * (x a * x b) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hlow_tot : (1 / (2 * S_real)) * ∑ a : Fin 13, x a ^ 2 ≤
      ∑ a : Fin 13, ∑ b : Fin 13, hessianReal a b * (x a * x b) := by
    have hsum_m : ∑ a : Fin 13, (1 : ℝ) / (2 * S_real) * x a ^ 2 ≤
        ∑ a : Fin 13, ((cShiftInt : ℝ) / S_real - ((rowErrInt a : ℝ) + (colErrInt a : ℝ)) / (2 * S_real)) * x a ^ 2 :=
      Finset.sum_le_sum fun a _ => hmargin a
    rw [← Finset.mul_sum] at hsum_m
    have h_alg : ∑ a : Fin 13, ((cShiftInt : ℝ) / S_real - ((rowErrInt a : ℝ) + (colErrInt a : ℝ)) / (2 * S_real)) * x a ^ 2 =
        (cShiftInt : ℝ) / S_real * ∑ a : Fin 13, x a ^ 2 -
          ∑ a : Fin 13, (((rowErrInt a : ℝ) + (colErrInt a : ℝ)) / (2 * S_real)) * x a ^ 2 := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  exact lt_of_lt_of_le (mul_pos (div_pos one_pos (mul_pos (by norm_num) S_real_pos)) hx) hlow_tot

theorem verified_M559_core (hM125 : M125) (hM558 : M558) : M559 := by
  intro v hv hnr
  obtain ⟨w, hw_rot, hv', hne, h02, h12, h01⟩ := gauge_fix v hv hnr
  set v' := fun i => v i - w i
  have hsub := secondVar_sub_rotational hM125 hM558 v hv w hw_rot
  rw [← hsub, secondVar_eq_bilin]
  let x := coordsOfTan v'
  change 0 < secondVarBilin v' v'
  have hv_sum : v' = fun i => ∑ a : Fin 13, x a • bvecReal a i :=
    funext fun i => v_eq_sum_bvec v' hv' h02 h12 h01 i
  rw [hv_sum, secondVarBilin_eq_sum]
  exact hessian_quad_pos x (coordsOfTan_ne_zero v' hv' h02 h12 h01 hne)

end
end Sphere.Work.M559
