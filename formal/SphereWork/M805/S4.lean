import SphereWork.M805.Frame

/-!
# M805：四重旋转反射情形

`HasS4 X` 给出正交变换 `Q`，使 `Y = Q ∘ X` 在 `rho : (x, y, z) ↦ (-y, x, -z)` 下不变。
取两个不在轴上、彼此不在同一轨道的点 `P, K`，八个点就是它们的两个四点轨道。
记高度平方 `A ≥ B`，`p` 为两高度之积，`g, h` 为水平分量的点积与叉积。
`P` 与 `rho² P` 的内积给出 `A ≤ (1 + q)/2`；四个交叉内积给出 `|g| ≤ q - p`、`|h| ≤ q + p`，
再由 `g² + h² = (1 - A)(1 - B)` 得 `A + B + AB ≥ 1 - 2q²`。
`A ≤ q` 时这不可能；否则 `(A - (1 + q)/2)(A - (4q - 1)) ≥ 0` 迫使 `A = (1 + q)/2`，
随后 `B = 4q - 1`、`p = q`、`g = 0`、`h = ±2q`，八点坐标与代表一致。
-/

noncomputable section
open scoped RealInnerProductSpace

namespace Sphere.Work.M805
open Sphere Sphere.Tasks

/-! ## 旋转反射 -/

/-- 四重旋转反射 `(x, y, z) ↦ (-y, x, -z)`。 -/
def rho (p : E) : E := xyz (-p 1) (p 0) (-p 2)

theorem turn_rho : turn (Real.pi / 2) 1 (-1) = rho := by
  funext p; ext k; fin_cases k <;> simp [turn, rho, xyz]

theorem rho_0 (p : E) : rho p 0 = -p 1 := rfl
theorem rho_1 (p : E) : rho p 1 = p 0 := rfl
theorem rho_2 (p : E) : rho p 2 = -p 2 := rfl

theorem rho_rho (p : E) : rho (rho p) = xyz (-p 0) (-p 1) (p 2) := by
  simp only [rho, xyz_apply0, xyz_apply1, xyz_apply2, neg_neg]

theorem rho_four (p : E) : rho (rho (rho (rho p))) = p := by
  conv_rhs => rw [xyz_eta p]
  simp only [rho, xyz_apply0, xyz_apply1, xyz_apply2, neg_neg]

theorem ip_rho (P K : E) : ⟪P, rho K⟫ = -(P 0 * K 1 - P 1 * K 0) - P 2 * K 2 := by
  rw [ip]; simp only [rho_0, rho_1, rho_2]; ring

theorem ip_rho2 (P K : E) : ⟪P, rho (rho K)⟫ = -(P 0 * K 0 + P 1 * K 1) + P 2 * K 2 := by
  rw [ip]; simp only [rho_0, rho_1, rho_2]; ring

theorem ip_rho3 (P K : E) : ⟪P, rho (rho (rho K))⟫ = P 0 * K 1 - P 1 * K 0 - P 2 * K 2 := by
  rw [ip]; simp only [rho_0, rho_1, rho_2]; ring

theorem ip_rho_left (P K : E) : ⟪rho P, K⟫ = -(P 1 * K 0) + P 0 * K 1 - P 2 * K 2 := by
  rw [ip]; simp only [rho_0, rho_1, rho_2]; ring

/-! ## 内积约束的记号 -/

/-- 一点与它的 `rho²` 像的内积不超过 `q`。 -/
def SelfLe (P : E) : Prop := ⟪P, rho (rho P)⟫ ≤ jointQ

/-- `P` 与 `K` 的整个轨道的内积都不超过 `q`。 -/
def CrossLe (P K : E) : Prop :=
  ⟪P, K⟫ ≤ jointQ ∧ ⟪P, rho K⟫ ≤ jointQ ∧ ⟪P, rho (rho K)⟫ ≤ jointQ ∧
    ⟪P, rho (rho (rho K))⟫ ≤ jointQ

theorem selfLe_rho {P : E} (h : SelfLe P) : SelfLe (rho P) := by
  unfold SelfLe at h ⊢
  rw [ip_rho2] at h
  rw [ip_rho2]; simp only [rho_0, rho_1, rho_2]; linarith

theorem crossLe_rho_left {P K : E} (h : CrossLe P K) : CrossLe (rho P) K := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  rw [ip] at h0; rw [ip_rho] at h1; rw [ip_rho2] at h2; rw [ip_rho3] at h3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ip_rho_left]; linarith
  · rw [ip_rho]; simp only [rho_0, rho_1, rho_2]; linarith
  · rw [ip_rho2]; simp only [rho_0, rho_1, rho_2]; linarith
  · rw [ip_rho3]; simp only [rho_0, rho_1, rho_2]; linarith

theorem crossLe_rho_right {P K : E} (h : CrossLe P K) : CrossLe P (rho K) := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨h1, h2, h3, ?_⟩
  rw [rho_four]; exact h0

theorem crossLe_symm {P K : E} (h : CrossLe P K) : CrossLe K P := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  rw [ip] at h0; rw [ip_rho] at h1; rw [ip_rho2] at h2; rw [ip_rho3] at h3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ip]; linarith
  · rw [ip_rho]; linarith
  · rw [ip_rho2]; linarith
  · rw [ip_rho3]; linarith

/-! ## 代数核心 -/

/-- 两点高度、水平点积与叉积由内积约束唯一确定。 -/
theorem s4_alg {m W a1 b1 z1 a2 b2 z2 : ℝ} (hq : 2 * m ^ 2 + 3 * m - 1 = 0)
    (hm0 : 1 / 5 < m) (hm1 : m < 1 / 3) (hW : W = 4 * m - 1)
    (n1 : a1 ^ 2 + b1 ^ 2 + z1 ^ 2 = 1) (n2 : a2 ^ 2 + b2 ^ 2 + z2 ^ 2 = 1)
    (h11 : -(a1 * a1 + b1 * b1) + z1 * z1 ≤ m)
    (c0 : a1 * a2 + b1 * b2 + z1 * z2 ≤ m)
    (c1 : -(a1 * b2 - b1 * a2) - z1 * z2 ≤ m)
    (c2 : -(a1 * a2 + b1 * b2) + z1 * z2 ≤ m)
    (c3 : a1 * b2 - b1 * a2 - z1 * z2 ≤ m)
    (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2) (hzz : z2 ^ 2 ≤ z1 ^ 2) :
    z1 ^ 2 = (1 + m) / 2 ∧ z2 ^ 2 = W ∧ a1 * a2 + b1 * b2 = 0 ∧
      (a1 * b2 - b1 * a2 = 2 * m ∨ a1 * b2 - b1 * a2 = -(2 * m)) := by
  have hgh : (a1 * a2 + b1 * b2) ^ 2 + (a1 * b2 - b1 * a2) ^ 2 =
      (1 - z1 ^ 2) * (1 - z2 ^ 2) := by
    linear_combination (a1 ^ 2 + b1 ^ 2) * n2 + (1 - z2 ^ 2) * n1
  have hAL : z1 ^ 2 ≤ (1 + m) / 2 := by linarith
  have hp0 : 0 ≤ z1 * z2 := mul_nonneg hz1 hz2
  have hpAB : (z1 * z2) ^ 2 = z1 ^ 2 * z2 ^ 2 := by ring
  have hA0 : 0 ≤ z1 ^ 2 := sq_nonneg z1
  have hB0 : 0 ≤ z2 ^ 2 := sq_nonneg z2
  generalize a1 * a2 + b1 * b2 = g at hgh c0 c2 ⊢
  generalize a1 * b2 - b1 * a2 = h at hgh c1 c3 ⊢
  generalize z1 * z2 = p at hp0 hpAB c0 c1 c2 c3
  generalize z1 ^ 2 = A at hAL hpAB hA0 hgh hzz ⊢
  generalize z2 ^ 2 = B at hpAB hB0 hgh hzz ⊢
  have hpm : p ≤ m := by linarith
  have hg2 : g ^ 2 ≤ (m - p) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ m - p - g by linarith) (show 0 ≤ m - p + g by linarith)]
  have hh2 : h ^ 2 ≤ (m + p) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ m + p - h by linarith) (show 0 ≤ m + p + h by linarith)]
  have hmain : 1 - 2 * m ^ 2 ≤ A + B + A * B := by linarith
  have hABm : A * B ≤ m ^ 2 := by rw [← hpAB]; exact pow_le_pow_left₀ hp0 hpm 2
  have hAm : m < A := by
    by_contra hcon
    push Not at hcon
    have hBm : B ≤ m := le_trans hzz hcon
    have : A * B ≤ m * m := mul_le_mul hcon hBm hB0 (by linarith)
    linarith
  have hqA : A * (2 * m ^ 2 + 3 * m - 1) = 0 := by rw [hq, mul_zero]
  have hquad : 0 ≤ (A - (1 + m) / 2) * (A - W) := by
    have e1 := mul_le_mul_of_nonneg_left hmain hA0
    have e2 := mul_le_mul_of_nonneg_left hABm hA0
    rw [hW]
    linarith
  have hWm : W < m := by rw [hW]; linarith
  have hAeq : A = (1 + m) / 2 := by
    by_contra hne
    have hlt : A < (1 + m) / 2 := lt_of_le_of_ne hAL hne
    have := mul_neg_of_neg_of_pos (sub_neg.2 hlt) (sub_pos.2 (hWm.trans hAm))
    linarith
  rw [hAeq] at hmain hABm hpAB hgh
  have hLW : (1 + m) / 2 * W = m ^ 2 := by rw [hW]; linear_combination (1 / 2) * hq
  have hBW1 : W ≤ B := by
    have hpos : 0 ≤ (B - W) * (1 + (1 + m) / 2) := by rw [hW]; linarith
    by_contra hc
    push Not at hc
    have := mul_neg_of_neg_of_pos (sub_neg.2 hc) (show (0 : ℝ) < 1 + (1 + m) / 2 by linarith)
    linarith
  have hBW2 : B ≤ W := by
    have h1 : (1 + m) / 2 * B ≤ (1 + m) / 2 * W := by rw [hLW]; exact hABm
    exact le_of_mul_le_mul_left h1 (by linarith)
  have hBeq : B = W := le_antisymm hBW2 hBW1
  rw [hBeq] at hpAB hgh
  have hpeq : p = m := by
    have hpm2 : p ^ 2 = m ^ 2 := by rw [hpAB, hLW]
    exact (sq_eq_sq₀ hp0 (by linarith)).mp hpm2
  rw [hpeq, sub_self] at hg2
  have hg0 : g = 0 := by
    have : g ^ 2 = 0 := le_antisymm (by simpa using hg2) (sq_nonneg g)
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  refine ⟨hAeq, hBeq, hg0, ?_⟩
  have hh4 : (h - 2 * m) * (h + 2 * m) = 0 := by
    rw [hg0, hW] at hgh
    linear_combination hgh + (-1) * hq
  rcases mul_eq_zero.mp hh4 with h1 | h1
  · left; linarith
  · right; linarith

/-! ## 由坐标得到全等 -/

/-- 两个轨道代表的坐标已经确定时，用标架 `(P 的水平方向, 其旋转, e₃)` 读出八点坐标。 -/
theorem s4_final (hM101 : M101) {Y : Points 8}
    (hR : ∀ x ∈ Set.range Y, rho x ∈ Set.range Y) {P K : E}
    (hP : P ∈ Set.range Y) (hK : K ∈ Set.range Y)
    (hP2 : P 2 = qq) (hPh : P 0 ^ 2 + P 1 ^ 2 = pp ^ 2) (hK2 : K 2 = ww)
    (hg : P 0 * K 0 + P 1 * K 1 = 0) (hh : P 0 * K 1 - P 1 * K 0 = 2 * jointQ) :
    shape Y = shape ref8 := by
  have hpp : pp ≠ 0 := ne_of_gt pp_pos
  have hrr : pp * rr = 2 * jointQ := pp_rr
  obtain ⟨g0, e0⟩ := hP
  obtain ⟨g1, e1⟩ := hR P ⟨g0, e0⟩
  obtain ⟨g2, e2⟩ := hR _ ⟨g1, e1⟩
  obtain ⟨g3, e3⟩ := hR _ ⟨g2, e2⟩
  obtain ⟨g4, e4⟩ := hK
  obtain ⟨g5, e5⟩ := hR K ⟨g4, e4⟩
  obtain ⟨g6, e6⟩ := hR _ ⟨g5, e5⟩
  obtain ⟨g7, e7⟩ := hR _ ⟨g6, e6⟩
  set F0 : E := pp⁻¹ • xyz (P 0) (P 1) 0 with hF0
  set F1 : E := pp⁻¹ • xyz (-P 1) (P 0) 0 with hF1
  set F2 : E := xyz 0 0 1 with hF2
  have cF0 (x : E) : ⟪x, F0⟫ = (x 0 * P 0 + x 1 * P 1) / pp := by
    rw [hF0, real_inner_smul_right, ip]
    simp only [xyz_apply0, xyz_apply1, xyz_apply2]
    field_simp
    ring
  have cF1 (x : E) : ⟪x, F1⟫ = (-(x 0 * P 1) + x 1 * P 0) / pp := by
    rw [hF1, real_inner_smul_right, ip]
    simp only [xyz_apply0, xyz_apply1, xyz_apply2]
    field_simp
    ring
  have cF2 (x : E) : ⟪x, F2⟫ = x 2 := by
    rw [hF2, ip]; simp only [xyz_apply0, xyz_apply1, xyz_apply2]; ring
  have hPP : P 0 * P 0 + P 1 * P 1 = pp * pp := by linear_combination hPh
  refine congr_of_coords' hM101 Y ![g0, g1, g2, g3, g4, g5, g6, g7] F0 F1 F2 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [cF0, hF0]
    simp only [PiLp.smul_apply, xyz_apply0, xyz_apply1, smul_eq_mul]
    field_simp
    linear_combination hPh
  · rw [cF1, hF1]
    simp only [PiLp.smul_apply, xyz_apply0, xyz_apply1, smul_eq_mul]
    field_simp
    linear_combination hPh
  · rw [cF2, hF2]; rfl
  · rw [cF1, hF0]
    simp only [PiLp.smul_apply, xyz_apply0, xyz_apply1, smul_eq_mul]
    field_simp
    ring
  · rw [cF2, hF0]
    simp only [PiLp.smul_apply, xyz_apply2, smul_eq_mul, mul_zero]
  · rw [cF2, hF1]
    simp only [PiLp.smul_apply, xyz_apply2, smul_eq_mul, mul_zero]
  · intro j
    rw [cF0, cF1, cF2]
    rcases fin8_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show (Y g0 0 * P 0 + Y g0 1 * P 1) / pp = pp ∧
        (-(Y g0 0 * P 1) + Y g0 1 * P 0) / pp = 0 ∧ Y g0 2 = qq
      rw [e0]
      refine ⟨?_, ?_, hP2⟩
      · rw [div_eq_iff hpp]; linear_combination hPh
      · rw [div_eq_iff hpp]; ring
    · show (Y g1 0 * P 0 + Y g1 1 * P 1) / pp = 0 ∧
        (-(Y g1 0 * P 1) + Y g1 1 * P 0) / pp = pp ∧ Y g1 2 = -qq
      rw [e1]
      simp only [rho_0, rho_1, rho_2]
      refine ⟨?_, ?_, by rw [hP2]⟩
      · rw [div_eq_iff hpp]; ring
      · rw [div_eq_iff hpp]; linear_combination hPh
    · show (Y g2 0 * P 0 + Y g2 1 * P 1) / pp = -pp ∧
        (-(Y g2 0 * P 1) + Y g2 1 * P 0) / pp = 0 ∧ Y g2 2 = qq
      rw [e2]
      simp only [rho_0, rho_1, rho_2, neg_neg]
      refine ⟨?_, ?_, hP2⟩
      · rw [div_eq_iff hpp]; linear_combination -hPh
      · rw [div_eq_iff hpp]; ring
    · show (Y g3 0 * P 0 + Y g3 1 * P 1) / pp = 0 ∧
        (-(Y g3 0 * P 1) + Y g3 1 * P 0) / pp = -pp ∧ Y g3 2 = -qq
      rw [e3]
      simp only [rho_0, rho_1, rho_2, neg_neg]
      refine ⟨?_, ?_, by rw [hP2]⟩
      · rw [div_eq_iff hpp]; ring
      · rw [div_eq_iff hpp]; linear_combination -hPh
    · show (Y g4 0 * P 0 + Y g4 1 * P 1) / pp = 0 ∧
        (-(Y g4 0 * P 1) + Y g4 1 * P 0) / pp = rr ∧ Y g4 2 = ww
      rw [e4]
      refine ⟨?_, ?_, hK2⟩
      · rw [div_eq_iff hpp]; linear_combination hg
      · rw [div_eq_iff hpp]; linear_combination hh - hrr
    · show (Y g5 0 * P 0 + Y g5 1 * P 1) / pp = -rr ∧
        (-(Y g5 0 * P 1) + Y g5 1 * P 0) / pp = 0 ∧ Y g5 2 = -ww
      rw [e5]
      simp only [rho_0, rho_1, rho_2]
      refine ⟨?_, ?_, by rw [hK2]⟩
      · rw [div_eq_iff hpp]; linear_combination -hh + hrr
      · rw [div_eq_iff hpp]; linear_combination hg
    · show (Y g6 0 * P 0 + Y g6 1 * P 1) / pp = 0 ∧
        (-(Y g6 0 * P 1) + Y g6 1 * P 0) / pp = -rr ∧ Y g6 2 = ww
      rw [e6]
      simp only [rho_0, rho_1, rho_2, neg_neg]
      refine ⟨?_, ?_, hK2⟩
      · rw [div_eq_iff hpp]; linear_combination -hg
      · rw [div_eq_iff hpp]; linear_combination -hh + hrr
    · show (Y g7 0 * P 0 + Y g7 1 * P 1) / pp = rr ∧
        (-(Y g7 0 * P 1) + Y g7 1 * P 0) / pp = 0 ∧ Y g7 2 = -ww
      rw [e7]
      simp only [rho_0, rho_1, rho_2, neg_neg]
      refine ⟨?_, ?_, by rw [hK2]⟩
      · rw [div_eq_iff hpp]; linear_combination hh - hrr
      · rw [div_eq_iff hpp]; linear_combination -hg

/-! ## 选取两个轨道 -/

theorem s4_ordered (hM101 : M101) {Y : Points 8}
    (hR : ∀ x ∈ Set.range Y, rho x ∈ Set.range Y) {P K : E}
    (hP : P ∈ Set.range Y) (hK : K ∈ Set.range Y) (hPn : ⟪P, P⟫ = 1) (hKn : ⟪K, K⟫ = 1)
    (hs : SelfLe P) (hc : CrossLe P K) (hP2 : 0 ≤ P 2) (hK2 : 0 ≤ K 2)
    (hPK : K 2 ^ 2 ≤ P 2 ^ 2) : shape Y = shape ref8 := by
  obtain ⟨c0, c1, c2, c3⟩ := hc
  unfold SelfLe at hs
  rw [ip] at hPn hKn c0
  rw [ip_rho] at c1
  rw [ip_rho2] at c2 hs
  rw [ip_rho3] at c3
  obtain ⟨hA, hB, hg, hh⟩ := s4_alg (m := jointQ) (W := ww ^ 2) (a1 := P 0) (b1 := P 1)
    (z1 := P 2) (a2 := K 0) (b2 := K 1) (z2 := K 2) jq_quad
    (by linarith [jq_bounds.1]) (by linarith [jq_bounds.2]) ww_sq_lin
    (by linarith) (by linarith) hs c0 c1 c2 c3 hP2 hK2 hPK
  have hPz : P 2 = qq := (sq_eq_sq₀ hP2 qq_pos.le).mp (by rw [hA, qq_sq])
  have hKz : K 2 = ww := (sq_eq_sq₀ hK2 ww_pos.le).mp hB
  have hPh : P 0 ^ 2 + P 1 ^ 2 = pp ^ 2 := by rw [pp_sq]; linarith
  rcases hh with hh | hh
  · exact s4_final hM101 hR hP hK hPz hPh hKz hg hh
  · have hK' : rho (rho K) ∈ Set.range Y := hR _ (hR _ hK)
    refine s4_final hM101 hR hP hK' hPz hPh ?_ ?_ ?_
    · rw [rho_2, rho_2, neg_neg]; exact hKz
    · simp only [rho_0, rho_1]; linarith
    · simp only [rho_0, rho_1]; linarith

theorem s4_main (hM101 : M101) {Y : Points 8} (hY : Configuration Y)
    (hmax : MaxLe Y jointQ) (hp : Preserves Y rho) : shape Y = shape ref8 := by
  classical
  have hR : ∀ x ∈ Set.range Y, rho x ∈ Set.range Y := by
    intro x hx; rw [← hp]; exact ⟨x, hx, rfl⟩
  have hRn : ∀ x ∈ Set.range Y, ⟪x, x⟫ = 1 := by
    rintro x ⟨i, rfl⟩; rw [real_inner_self_eq_norm_sq, hY.2 i]; norm_num
  have hRmax : ∀ x ∈ Set.range Y, ∀ y ∈ Set.range Y, x ≠ y → ⟪x, y⟫ ≤ jointQ := by
    rintro x ⟨i, rfl⟩ y ⟨j, rfl⟩ hxy
    exact maxLe_of_ne hmax (fun h => hxy (by rw [h]))
  -- 不在轴上的点不被 `rho²` 固定
  have offaxis : ∀ x ∈ Set.range Y, x ≠ xyz 0 0 1 → x ≠ xyz 0 0 (-1) →
      x ≠ rho (rho x) := by
    intro x hx h1 h2 heq
    have hn := hRn x hx
    rw [ip] at hn
    rw [rho_rho] at heq
    have a0 : x 0 = -x 0 := congrArg (fun v : E => v 0) heq
    have a1 : x 1 = -x 1 := congrArg (fun v : E => v 1) heq
    have b0 : x 0 = 0 := by linarith
    have b1 : x 1 = 0 := by linarith
    have hz : (x 2 - 1) * (x 2 + 1) = 0 := by rw [b0, b1] at hn; linear_combination hn
    rcases mul_eq_zero.mp hz with hz | hz
    · exact h1 (by rw [xyz_eta x, b0, b1, show x 2 = 1 by linarith])
    · exact h2 (by rw [xyz_eta x, b0, b1, show x 2 = -1 by linarith])
  have selfle : ∀ x ∈ Set.range Y, x ≠ xyz 0 0 1 → x ≠ xyz 0 0 (-1) → SelfLe x :=
    fun x hx h1 h2 => hRmax x hx _ (hR _ (hR _ hx)) (offaxis x hx h1 h2)
  obtain ⟨i1, hi1⟩ := exists_avoid hY.1 {xyz 0 0 1, xyz 0 0 (-1)}
    (lt_of_le_of_lt Finset.card_le_two (by norm_num))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi1
  obtain ⟨i2, hi2⟩ := exists_avoid hY.1 {Y i1, rho (Y i1), rho (rho (Y i1)),
    rho (rho (rho (Y i1))), xyz 0 0 1, xyz 0 0 (-1)}
    (lt_of_le_of_lt Finset.card_le_six (by norm_num))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi2
  obtain ⟨n0, n1, n2, n3, n4, n5⟩ := hi2
  have m1 : Y i1 ∈ Set.range Y := ⟨i1, rfl⟩
  have m2 : Y i2 ∈ Set.range Y := ⟨i2, rfl⟩
  have hs1 := selfle _ m1 hi1.1 hi1.2
  have hs2 := selfle _ m2 n4 n5
  have hc12 : CrossLe (Y i1) (Y i2) := by
    refine ⟨hRmax _ m1 _ m2 (Ne.symm n0), hRmax _ m1 _ (hR _ m2) ?_,
      hRmax _ m1 _ (hR _ (hR _ m2)) ?_, hRmax _ m1 _ (hR _ (hR _ (hR _ m2))) ?_⟩
    · intro h; apply n3; rw [h, rho_four]
    · intro h; apply n2; rw [h, rho_four]
    · intro h; apply n1; rw [h, rho_four]
  obtain ⟨P1, hP1R, hsP1, hcP1, hzP1⟩ : ∃ P ∈ Set.range Y, SelfLe P ∧
      CrossLe P (Y i2) ∧ 0 ≤ P 2 := by
    rcases le_or_gt 0 (Y i1 2) with h | h
    · exact ⟨Y i1, m1, hs1, hc12, h⟩
    · exact ⟨rho (Y i1), hR _ m1, selfLe_rho hs1, crossLe_rho_left hc12,
        by rw [rho_2]; linarith⟩
  obtain ⟨K1, hK1R, hsK1, hcK1, hzK1⟩ : ∃ K ∈ Set.range Y, SelfLe K ∧
      CrossLe P1 K ∧ 0 ≤ K 2 := by
    rcases le_or_gt 0 (Y i2 2) with h | h
    · exact ⟨Y i2, m2, hs2, hcP1, h⟩
    · exact ⟨rho (Y i2), hR _ m2, selfLe_rho hs2, crossLe_rho_right hcP1,
        by rw [rho_2]; linarith⟩
  rcases le_total (K1 2 ^ 2) (P1 2 ^ 2) with h | h
  · exact s4_ordered hM101 hR hP1R hK1R (hRn _ hP1R) (hRn _ hK1R) hsP1 hcK1 hzP1 hzK1 h
  · exact s4_ordered hM101 hR hK1R hP1R (hRn _ hK1R) (hRn _ hP1R) hsK1 (crossLe_symm hcK1)
      hzK1 hzP1 h

/-- 四重旋转反射情形：最大内积不超过 `q` 的构型与代表全等。 -/
theorem s4_case (hM101 : M101) {X : Points 8} (hX : Configuration X) (hS : HasS4 X)
    (hmax : MaxLe X jointQ) : shape X = shape ref8 := by
  obtain ⟨Q, hQ⟩ := hS
  rw [turn_rho] at hQ
  have hY : Configuration (fun i => Q (X i)) :=
    ⟨fun i j h => hX.1 (Q.injective h), fun i => by
      simp only [LinearIsometryEquiv.norm_map]; exact hX.2 i⟩
  have hYmax : MaxLe (fun i => Q (X i)) jointQ := fun i j hij => by
    simp only [LinearIsometryEquiv.inner_map_map]; exact hmax i j hij
  have hXY : shape X = shape (fun i => Q (X i)) :=
    (hM101 8 X _).1.mpr ⟨Equiv.refl _, fun i j => by
      simp only [Equiv.refl_apply, LinearIsometryEquiv.inner_map_map]⟩
  rw [hXY]
  exact s4_main hM101 hY hYmax hQ

end Sphere.Work.M805
