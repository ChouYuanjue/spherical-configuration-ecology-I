import SphereTasks.Part1B
import SphereTasks.Part4
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Sphere Sphere.Tasks

namespace Sphere.Proofs.M412Aux

/-! ### Edge selection from `missesFront` -/

/-- The set of unordered edges of an 8-point configuration. -/
def edgeSet : Finset (Fin 8 × Fin 8) :=
  (Finset.univ : Finset (Fin 8 × Fin 8)).filter (fun e => e.1 < e.2)

lemma sum_edges_eq_shiftSum (X : Points 8) (n : ℕ) :
    (∑ e ∈ edgeSet, (1 + dGram X e.1 e.2) ^ n) = shiftSum X n := by
  unfold edgeSet shiftSum Energy dot
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_filter]
  rfl

lemma card_edgeSet : edgeSet.card = 28 := by
  unfold edgeSet
  decide

/-- A configuration satisfies `UnitPoints`. -/
lemma unitPoints_of_configuration {X : Points 8} (hX : Configuration X) : UnitPoints X := hX.2

/-- From a failure of a mean bound one gets a set of edges of the required
cardinality whose inner-product sum is at least the threshold. -/
lemma exists_edge_witness {X : Points 8} {k : Fin 3} (hmiss : missesFront X k) :
    ∃ A : Finset (Fin 8 × Fin 8), A.card = k.val + 1 ∧
      (∀ e ∈ A, e.1 < e.2) ∧
      ((k.val + 1 : ℕ) : ℝ) * frontLimit k ≤ ∑ e ∈ A, dGram X e.1 e.2 := by
  unfold missesFront meanBelow at hmiss
  push_neg at hmiss
  obtain ⟨A, hcard, hord, hsum⟩ := hmiss
  exact ⟨A, hcard, hord, hsum⟩

/-- Pick an edge of maximal inner product inside a nonempty edge set. -/
lemma exists_max_edge {X : Points 8} {A : Finset (Fin 8 × Fin 8)} (hA : A.Nonempty) :
    ∃ a ∈ A, ∀ e ∈ A, dGram X e.1 e.2 ≤ dGram X a.1 a.2 := by
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image A (fun e => dGram X e.1 e.2) hA
  exact ⟨a, ha, hmax⟩

lemma card_pos_of_card_eq {A : Finset (Fin 8 × Fin 8)} {m : ℕ} (hm : 0 < m) (h : A.card = m) :
    A.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hA
  rw [hA] at h
  simp at h
  omega

/-- The maximal edge inner product in a witnessing edge set is at least the mean threshold. -/
lemma max_edge_ge_threshold {X : Points 8} {k : Fin 3} {A : Finset (Fin 8 × Fin 8)}
    (hcard : A.card = k.val + 1) (hA : A.Nonempty)
    (hsum : ((k.val + 1 : ℕ) : ℝ) * frontLimit k ≤ ∑ e ∈ A, dGram X e.1 e.2)
    {a : Fin 8 × Fin 8} (ha : a ∈ A)
    (hmax : ∀ e ∈ A, dGram X e.1 e.2 ≤ dGram X a.1 a.2) :
    frontLimit k ≤ dGram X a.1 a.2 := by
  have hm : (0 : ℝ) < (k.val + 1 : ℕ) := by positivity
  have hle : (∑ e ∈ A, dGram X e.1 e.2) ≤ ∑ e ∈ A, dGram X a.1 a.2 :=
    Finset.sum_le_sum fun e he => hmax e he
  rw [Finset.sum_const, hcard, nsmul_eq_mul] at hle
  have := le_trans hsum hle
  exact le_of_mul_le_mul_left this hm

/-- For two distinct unit vectors, the inner product is strictly less than one. -/
lemma inner_lt_one_of_ne {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hne : x ≠ y) :
    ⟪x, y⟫ < 1 := by
  have hpos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  rw [norm_sub_sq_real, hx, hy] at hpos
  linarith

/-- Any two distinct unit vectors have inner product in `[-1,1)`. -/
lemma inner_mem_Icc_of_unit {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    -1 ≤ ⟪x, y⟫ ∧ ⟪x, y⟫ ≤ 1 := by
  have h := abs_real_inner_le_norm x y
  rw [hx, hy, one_mul] at h
  exact abs_le.mp h

/-- The midpoint/chord direction `e` of a pair with inner product `r`. -/
def capDir (x y : E) (r : ℝ) : E :=
  ((2 : ℝ) * Real.sqrt ((1 + r) / 2))⁻¹ • (x + y)

lemma norm_capDir {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {r : ℝ}
    (hr : r = ⟪x, y⟫) (hr1 : -1 < r) (hr2 : r < 1) :
    ‖capDir x y r‖ = 1 := by
  have hhpos : 0 < (1 + r) / 2 := by linarith
  have hsq : Real.sqrt ((1 + r) / 2) ^ 2 = (1 + r) / 2 := Real.sq_sqrt hhpos.le
  unfold capDir
  have hplus : ‖x + y‖ ^ 2 = 2 + 2 * r := by
    rw [norm_add_sq_real, hx, hy, ← hr]
    ring
  have hnorm : ‖((2 : ℝ) * Real.sqrt ((1 + r) / 2))⁻¹ • (x + y)‖ ^ 2 = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow, hplus]
    have h1r : 1 + r ≠ 0 := by linarith
    have hinv : ((2 : ℝ) * Real.sqrt ((1 + r) / 2))⁻¹ ^ 2 = 1 / (2 * (1 + r)) := by
      rw [inv_pow, mul_pow, hsq]
      field_simp [h1r]
    rw [hinv]
    field_simp [h1r]
  have hnonneg : 0 ≤ ‖((2 : ℝ) * Real.sqrt ((1 + r) / 2))⁻¹ • (x + y)‖ := norm_nonneg _
  nlinarith

lemma inner_capDir_left {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {r : ℝ}
    (hr : r = ⟪x, y⟫) (hr1 : -1 < r) (hr2 : r < 1) :
    ⟪x, capDir x y r⟫ = Real.sqrt ((1 + r) / 2) := by
  have hhpos : 0 < (1 + r) / 2 := by linarith
  have hsqrt_ne : Real.sqrt ((1 + r) / 2) ≠ 0 := (Real.sqrt_pos.mpr hhpos).ne'
  have hsq : Real.sqrt ((1 + r) / 2) ^ 2 = (1 + r) / 2 := Real.sq_sqrt hhpos.le
  unfold capDir
  rw [real_inner_smul_right]
  have hxpy : ⟪x, x + y⟫ = 1 + r := by
    rw [inner_add_right, real_inner_self_eq_norm_sq, hx]
    rw [← hr]
    ring
  rw [hxpy]
  have h2 : (2 : ℝ) * Real.sqrt ((1 + r) / 2) ≠ 0 := by positivity
  apply mul_left_cancel₀ h2
  rw [← mul_assoc, mul_inv_cancel₀ h2, one_mul]
  have hprod : Real.sqrt ((1 + r) / 2) * Real.sqrt ((1 + r) / 2) = (1 + r) / 2 := by
    rw [← sq, hsq]
  calc 1 + r = 2 * ((1 + r) / 2) := by ring
    _ = 2 * (Real.sqrt ((1 + r) / 2) * Real.sqrt ((1 + r) / 2)) := by rw [hprod]
    _ = 2 * Real.sqrt ((1 + r) / 2) * Real.sqrt ((1 + r) / 2) := by ring

lemma inner_capDir_right {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {r : ℝ}
    (hr : r = ⟪x, y⟫) (hr1 : -1 < r) (hr2 : r < 1) :
    ⟪y, capDir x y r⟫ = Real.sqrt ((1 + r) / 2) := by
  have hhpos : 0 < (1 + r) / 2 := by linarith
  have hsq : Real.sqrt ((1 + r) / 2) ^ 2 = (1 + r) / 2 := Real.sq_sqrt hhpos.le
  unfold capDir
  rw [real_inner_smul_right]
  have hxpy : ⟪y, x + y⟫ = 1 + r := by
    rw [inner_add_right, real_inner_self_eq_norm_sq, hy, real_inner_comm]
    rw [← hr]
    ring
  rw [hxpy]
  have h2 : (2 : ℝ) * Real.sqrt ((1 + r) / 2) ≠ 0 := by positivity
  apply mul_left_cancel₀ h2
  rw [← mul_assoc, mul_inv_cancel₀ h2, one_mul]
  have hprod : Real.sqrt ((1 + r) / 2) * Real.sqrt ((1 + r) / 2) = (1 + r) / 2 := by
    rw [← sq, hsq]
  calc 1 + r = 2 * ((1 + r) / 2) := by ring
    _ = 2 * (Real.sqrt ((1 + r) / 2) * Real.sqrt ((1 + r) / 2)) := by rw [hprod]
    _ = 2 * Real.sqrt ((1 + r) / 2) * Real.sqrt ((1 + r) / 2) := by ring

def capH : Fin 3 → ℝ := ![87464 / 100000, 215421 / 250000, 427931 / 500000]

def capC (k : Fin 3) : ℝ :=
  let h := capH k
  let c := (-1 / 10 : ℝ)
  2 * (1 + h) * (h - c) ^ 2 + 8 * (2 * c - 1) / 3 - 8 * c ^ 2

def capDen (k : Fin 3) : ℝ :=
  let c := (-1 / 10 : ℝ)
  4 / 5 + 4 * (1 - 2 * c) ^ 2 / 9 + 5 * (3 / 5 - 2 * c + c ^ 2) ^ 2 / 9

lemma capH_props (k : Fin 3) :
    0 < capH k ∧ capH k ^ 2 ≤ (1 + frontLimit k) / 2 ∧ capH k ≤ 1 ∧
    0 < capC k ∧ 0 < capDen k ∧
    frontData k 0 / 100000 ≤ capC k ^ 2 / (capDen k * (153 / 100 : ℝ) ^ 3) := by
  fin_cases k <;> norm_num [capH, capC, capDen, frontLimit, frontData]


/-- `qEight` has third shift power equal to 32. -/
lemma qEight_shiftSum_three (hM405 : M405) : shiftSum qEight 3 = 32 := by
  have h405 := (hM405.2.2.2.2 (1/3) (by norm_num) (by norm_num)).2.1 (fun x => (1+x)^3)
  have hsq : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  unfold qEight shiftSum
  rw [h405]
  unfold squareEnergy
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hu : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, hsq]; norm_num
  norm_num
  ring_nf
  rw [hu]
  norm_num

/-- The third-order bound `p = 3` from `M408` (the cap estimate). -/
theorem M412_three (hM408 : M408) (hM405 : M405) (X : Points 8)
    (hX : Configuration X) (k : Fin 3) (hmiss : missesFront X k) :
    frontData k 0 / 100000 ≤
      (shiftSum X 3 - shiftSum qEight 3) / (1.53 : ℝ) ^ 3 := by
  obtain ⟨A, hcard, hord, hsum⟩ := exists_edge_witness (X := X) (k := k) hmiss
  have hmpos : 0 < k.val + 1 := by omega
  have hAne : A.Nonempty := card_pos_of_card_eq hmpos hcard
  obtain ⟨a, ha, hmax⟩ := exists_max_edge (X := X) hAne
  set r : ℝ := dGram X a.1 a.2 with hrdef
  have hr_ge : frontLimit k ≤ r :=
    max_edge_ge_threshold hcard hAne hsum ha hmax
  have hab : a.1 < a.2 := hord a ha
  have hab_ne : a.1 ≠ a.2 := ne_of_lt hab
  have hx1 : ‖X a.1‖ = 1 := hX.2 a.1
  have hx2 : ‖X a.2‖ = 1 := hX.2 a.2
  have hne : X a.1 ≠ X a.2 := fun h => hab_ne (hX.1 h)
  have hr_lt : r < 1 := inner_lt_one_of_ne hx1 hx2 hne
  have hflpos : 0 < frontLimit k := by fin_cases k <;> norm_num [frontLimit]
  have hr_gt : -1 < r := by linarith
  have hr_eq : r = ⟪X a.1, X a.2⟫ := rfl
  obtain ⟨hcap_pos, hcap_sq, hcap_le1, hcapC_pos, hcapDen_pos, hcap_front⟩ := capH_props k
  let e : E := capDir (X a.1) (X a.2) r
  have he_norm : ‖e‖ = 1 := norm_capDir hx1 hx2 hr_eq hr_gt hr_lt
  have hcap_le_sqrt : capH k ≤ Real.sqrt ((1 + r) / 2) := by
    rw [Real.le_sqrt hcap_pos.le (by linarith)]
    have h1 : (1 + frontLimit k) / 2 ≤ (1 + r) / 2 := by linarith
    exact le_trans hcap_sq h1
  have hmem_cap : ∀ i ∈ ({a.1, a.2} : Finset (Fin 8)), capH k ≤ ⟪X i, e⟫ := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · rw [show e = capDir (X a.1) (X a.2) r from rfl]
      rw [inner_capDir_left hx1 hx2 hr_eq hr_gt hr_lt]
      exact hcap_le_sqrt
    · rw [show e = capDir (X a.1) (X a.2) r from rfl]
      rw [inner_capDir_right hx1 hx2 hr_eq hr_gt hr_lt]
      exact hcap_le_sqrt
  have hcap : inCap X 2 (capH k) := by
    refine ⟨e, ({a.1, a.2} : Finset (Fin 8)), he_norm, ?_, hmem_cap⟩
    rw [Finset.card_pair hab_ne]
  have h408 := hM408 8 X 2 (capH k) (-1/10) hX.2 hcap (by norm_num) (by linarith) hcap_le1
  dsimp only at h408
  norm_num only [Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at h408
  have hCeq : 2 * (1 + capH k) * (capH k - -(1 / 10)) ^ 2 + (-(16 / 5)) - 2 / 25 = capC k := by
    simp [capC]; norm_num
  have hDeq : (3609 / 2000 : ℝ) = capDen k := by
    simp [capDen]; norm_num
  rw [hCeq, hDeq, max_eq_left hcapC_pos.le] at h408
  norm_num at h408
  have hq8 : shiftSum qEight 3 = 32 := qEight_shiftSum_three hM405
  have hmain : capC k ^ 2 / (capDen k * (153 / 100 : ℝ) ^ 3) ≤
      (shiftSum X 3 - shiftSum qEight 3) / (1.53 : ℝ) ^ 3 := by
    rw [hq8]
    have h53 : (153 / 100 : ℝ) = 1.53 := by norm_num
    rw [h53]
    rw [div_le_div_iff₀ (by positivity : (0:ℝ) < capDen k * (1.53 : ℝ) ^ 3)
      (by positivity : (0:ℝ) < (1.53 : ℝ) ^ 3)]
    have h408' : 32 + capC k ^ 2 / capDen k ≤ shiftSum X 3 := by simpa using h408
    have hD : capC k ^ 2 / capDen k ≤ shiftSum X 3 - 32 := by linarith
    have h1 : capC k ^ 2 / capDen k * (1.53 : ℝ) ^ 3 ≤
        (shiftSum X 3 - 32) * (1.53 : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right hD (by positivity)
    have h2 : capC k ^ 2 / capDen k * (1.53 : ℝ) ^ 3 =
        capC k ^ 2 * (1.53 : ℝ) ^ 3 / capDen k := by ring
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_right h1 hcapDen_pos.le
    have h4 : capC k ^ 2 * (1.53 : ℝ) ^ 3 / capDen k * capDen k =
        capC k ^ 2 * (1.53 : ℝ) ^ 3 := by field_simp [hcapDen_pos.ne']
    rw [h4] at h3
    calc capC k ^ 2 * (1.53 : ℝ) ^ 3
        ≤ (shiftSum X 3 - 32) * (1.53 : ℝ) ^ 3 * capDen k := h3
      _ = (shiftSum X 3 - 32) * (capDen k * (1.53 : ℝ) ^ 3) := by ring

  exact le_trans hcap_front hmain


end Sphere.Proofs.M412Aux
