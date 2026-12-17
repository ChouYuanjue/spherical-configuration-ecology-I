import SphereWork.M804.Frame
import SphereWork.M804.Opt

/-!
# M804：有二重轴的情形

半转 `g = halfTurn u` 保持点集。七是奇数，故恰有一点在轴上，取它为北极 `u`；
其余六点组成三对 `x, g x`，高度为 `z`，水平部分为 `±v`。内积上界给出
`-R ≤ z ≤ m`、两两乘积不超过 `m` 及 `|⟪vᵢ, vⱼ⟫| ≤ m - zᵢzⱼ`；三个水平向量共面，
其 Gram 行列式为零，从而 `P(z) ≥ 0`。结合 `Opt.lean` 的 `P ≤ 0`，高度只能是
`(-R, m, m)` 的排列，且所有不等式取等，水平内积表随之确定，再在标架下与代表比较。
-/

noncomputable section
open scoped RealInnerProductSpace

namespace Sphere.Work.M804
open Sphere Sphere.Tasks

theorem tau7_param : Param tau7 := ⟨tau7_quad, tau7_bounds.1, tau7_bounds.2⟩

theorem one_sub_R_sq : 1 - (1 - tau7) ^ 2 = hh ^ 2 := by
  rw [hh_sq]; linear_combination (-1 / 2 : ℝ) * tau7_quad

theorem hh_sq_eq : tau7 + tau7 * (1 - tau7) = hh ^ 2 := by
  rw [hh_sq]; linear_combination (-1 / 2 : ℝ) * tau7_quad

theorem ss_sq_eq1 : 1 - tau7 ^ 2 - hh ^ 2 = ss ^ 2 := by
  rw [hh_sq, ss_sq]; linear_combination (-1 / 2 : ℝ) * tau7_quad

theorem ss_sq_eq2 : tau7 - tau7 ^ 2 + hh ^ 2 = ss ^ 2 := by
  rw [hh_sq, ss_sq]; linear_combination (-1 / 2 : ℝ) * tau7_quad

/-- 由北极 `u` 与三个水平向量的内积表得到全等。 -/
theorem half_frame (hM101 : M101) (X : Points 7) (G : Fin 7 → Fin 7)
    (hG : Function.Injective G) (u a b c : E) (huu : ⟪u, u⟫ = 1) (hua : ⟪u, a⟫ = 0)
    (hub : ⟪u, b⟫ = 0) (huc : ⟪u, c⟫ = 0) (haa : ⟪a, a⟫ = hh ^ 2)
    (hbb : ⟪b, b⟫ = 1 - tau7 ^ 2) (hab : ⟪a, b⟫ = hh ^ 2) (hac : ⟪a, c⟫ = -hh ^ 2)
    (hbc : ⟪b, c⟫ = tau7 - tau7 ^ 2)
    (h0 : X (G 0) = u) (h1 : X (G 1) = (-(1 - tau7)) • u + a)
    (h2 : X (G 2) = (-(1 - tau7)) • u - a) (h3 : X (G 3) = tau7 • u + b)
    (h4 : X (G 4) = tau7 • u - b) (h5 : X (G 5) = tau7 • u + c)
    (h6 : X (G 6) = tau7 • u - c) :
    shape X = shape ref := by
  have hs := ss_pos
  have hh0 := hh_pos
  have e1 := ss_sq_eq1
  have e2 := ss_sq_eq2
  have hau : ⟪a, u⟫ = 0 := by rw [real_inner_comm]; exact hua
  have hbu : ⟪b, u⟫ = 0 := by rw [real_inner_comm]; exact hub
  have hcu : ⟪c, u⟫ = 0 := by rw [real_inner_comm]; exact huc
  have hba : ⟪b, a⟫ = hh ^ 2 := by rw [real_inner_comm]; exact hab
  have hca : ⟪c, a⟫ = -hh ^ 2 := by rw [real_inner_comm]; exact hac
  have hcb : ⟪c, b⟫ = tau7 - tau7 ^ 2 := by rw [real_inner_comm]; exact hbc
  have hss : ss ≠ 0 := hs.ne'
  have hhh : hh ≠ 0 := hh0.ne'
  refine congr_of_coords hM101 X G hG (ss⁻¹ • (b - a)) (hh⁻¹ • a) u ?_ ?_ huu ?_ ?_ ?_ ?_
  · simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
      haa, hab, hba, hbb]
    field_simp; linarith
  · simp only [real_inner_smul_left, real_inner_smul_right, haa]
    field_simp
  · simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, haa, hba]
    ring
  · simp only [real_inner_smul_left, inner_sub_left, hau, hbu]; ring
  · simp only [real_inner_smul_left, hau]; ring
  · intro j
    fin_cases j
    · rw [show (⟨0, by norm_num⟩ : Fin 7) = 0 from rfl, h0]
      refine ⟨?_, ?_, huu⟩
      · simp only [real_inner_smul_right, inner_sub_right, hub, hua]; simp [ref0, xyz]
      · simp only [real_inner_smul_right, hua]; simp [ref0, xyz]
    · rw [show (⟨1, by norm_num⟩ : Fin 7) = 1 from rfl, h1]
      refine ⟨?_, ?_, ?_⟩
      · simp only [real_inner_smul_right, inner_sub_right, inner_add_left, real_inner_smul_left,
          hub, hua, hab, haa]
        simp [ref1, xyz]
      · simp only [real_inner_smul_right, inner_add_left, real_inner_smul_left, hua, haa]
        simp [ref1, xyz]; field_simp
      · simp only [inner_add_left, real_inner_smul_left, huu, hau]
        simp [ref1, xyz]
    · rw [show (⟨2, by norm_num⟩ : Fin 7) = 2 from rfl, h2]
      refine ⟨?_, ?_, ?_⟩
      · simp only [real_inner_smul_right, inner_sub_right, inner_sub_left, real_inner_smul_left,
          hub, hua, hab, haa]
        simp [ref2, xyz]
      · simp only [real_inner_smul_right, inner_sub_left, real_inner_smul_left, hua, haa]
        simp [ref2, xyz]; field_simp
      · simp only [inner_sub_left, real_inner_smul_left, huu, hau]
        simp [ref2, xyz]
    · rw [show (⟨3, by norm_num⟩ : Fin 7) = 3 from rfl, h3]
      refine ⟨?_, ?_, ?_⟩
      · simp only [real_inner_smul_right, inner_sub_right, inner_add_left, real_inner_smul_left,
          hub, hua, hbb, hba]
        simp [ref3, xyz]; field_simp; linarith
      · simp only [real_inner_smul_right, inner_add_left, real_inner_smul_left, hua, hba]
        simp [ref3, xyz]; field_simp
      · simp only [inner_add_left, real_inner_smul_left, huu, hbu]
        simp [ref3, xyz]
    · rw [show (⟨4, by norm_num⟩ : Fin 7) = 4 from rfl, h4]
      refine ⟨?_, ?_, ?_⟩
      · simp only [real_inner_smul_right, inner_sub_right, inner_sub_left, real_inner_smul_left,
          hub, hua, hbb, hba]
        simp [ref4, xyz]; field_simp; linarith
      · simp only [real_inner_smul_right, inner_sub_left, real_inner_smul_left, hua, hba]
        simp [ref4, xyz]; field_simp
      · simp only [inner_sub_left, real_inner_smul_left, huu, hbu]
        simp [ref4, xyz]
    · rw [show (⟨5, by norm_num⟩ : Fin 7) = 5 from rfl, h5]
      refine ⟨?_, ?_, ?_⟩
      · simp only [real_inner_smul_right, inner_sub_right, inner_add_left, real_inner_smul_left,
          hub, hua, hcb, hca]
        simp [ref5, xyz]; field_simp; linarith
      · simp only [real_inner_smul_right, inner_add_left, real_inner_smul_left, hua, hca]
        simp [ref5, xyz]; field_simp
      · simp only [inner_add_left, real_inner_smul_left, huu, hcu]
        simp [ref5, xyz]
    · rw [show (⟨6, by norm_num⟩ : Fin 7) = 6 from rfl, h6]
      refine ⟨?_, ?_, ?_⟩
      · simp only [real_inner_smul_right, inner_sub_right, inner_sub_left, real_inner_smul_left,
          hub, hua, hcb, hca]
        simp [ref6, xyz]; field_simp; linarith
      · simp only [real_inner_smul_right, inner_sub_left, real_inner_smul_left, hua, hca]
        simp [ref6, xyz]; field_simp
      · simp only [inner_sub_left, real_inner_smul_left, huu, hcu]
        simp [ref6, xyz]

/-! ## 半转 -/

theorem halfTurn_inner (u x : E) (hu : ⟪u, u⟫ = 1) : ⟪halfTurn u x, u⟫ = ⟪x, u⟫ := by
  rw [halfTurn, inner_sub_left, real_inner_smul_left, hu]; ring

theorem halfTurn_invol (u : E) (hu : ⟪u, u⟫ = 1) (x : E) : halfTurn u (halfTurn u x) = x := by
  have h := halfTurn_inner u x hu
  conv_lhs => rw [halfTurn, h]
  rw [halfTurn]; abel

theorem halfTurn_neg (u : E) : halfTurn (-u) = halfTurn u := by
  funext x; simp [halfTurn, inner_neg_right]

theorem halfTurn_fixed (u x : E) (hu : ⟪u, u⟫ = 1) (hx : ⟪x, x⟫ = 1)
    (h : halfTurn u x = x) : x = u ∨ x = -u := by
  have hx' : x = ⟪x, u⟫ • u := by
    have h2 : (2 * ⟪x, u⟫) • u - x = x := h
    have : (2 : ℝ) • x = (2 : ℝ) • (⟪x, u⟫ • u) := by
      rw [smul_smul, two_smul]; nth_rewrite 1 [← h2]; abel
    exact smul_right_injective E (by norm_num : (2 : ℝ) ≠ 0) this
  have hc : ⟪x, u⟫ ^ 2 = 1 := by
    have := hx
    rw [hx', real_inner_smul_left, real_inner_smul_right, hu] at this
    rw [← this]; ring
  have h1 : (⟪x, u⟫ - 1) * (⟪x, u⟫ + 1) = 0 := by linear_combination hc
  rcases mul_eq_zero.mp h1 with h1 | h1
  · left; rw [hx', show ⟪x, u⟫ = 1 by linarith, one_smul]
  · right; rw [hx', show ⟪x, u⟫ = -1 by linarith, neg_one_smul]

/-! ## 水平部分 -/

/-- `x` 在与 `u` 正交平面上的投影。 -/
def hv (u x : E) : E := x - ⟪x, u⟫ • u

theorem hv_perp (u x : E) (hu : ⟪u, u⟫ = 1) : ⟪u, hv u x⟫ = 0 := by
  rw [hv, inner_sub_right, real_inner_smul_right, hu, real_inner_comm]; ring

theorem hv_perp' (u x : E) (hu : ⟪u, u⟫ = 1) : ⟪hv u x, u⟫ = 0 := by
  rw [real_inner_comm]; exact hv_perp u x hu

theorem x_eq_hv (u x : E) : x = ⟪x, u⟫ • u + hv u x := by rw [hv]; abel

theorem hv_inner (u x y : E) (hu : ⟪u, u⟫ = 1) :
    ⟪x, y⟫ = ⟪x, u⟫ * ⟪y, u⟫ + ⟪hv u x, hv u y⟫ := by
  conv_lhs => rw [x_eq_hv u x, x_eq_hv u y]
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, hu, hv_perp u y hu,
    hv_perp' u x hu]
  ring

theorem hv_halfTurn (u x : E) (hu : ⟪u, u⟫ = 1) : hv u (halfTurn u x) = -hv u x := by
  rw [hv, halfTurn_inner u x hu, hv, halfTurn, two_mul, add_smul]; abel

/-! ## 三个水平向量的 Gram 行列式 -/

theorem gram_det (u v1 v2 v3 : E) (hu : ⟪u, u⟫ = 1) (h1 : ⟪u, v1⟫ = 0) (h2 : ⟪u, v2⟫ = 0)
    (h3 : ⟪u, v3⟫ = 0) :
    ⟪v1, v1⟫ * ⟪v2, v3⟫ ^ 2 + ⟪v2, v2⟫ * ⟪v3, v1⟫ ^ 2 + ⟪v3, v3⟫ * ⟪v1, v2⟫ ^ 2 =
      ⟪v1, v1⟫ * ⟪v2, v2⟫ * ⟪v3, v3⟫ + 2 * (⟪v1, v2⟫ * ⟪v2, v3⟫ * ⟪v3, v1⟫) := by
  obtain ⟨p, q, hpp, hqq, hpq, hpu, hqu⟩ := frame_of u hu
  have P (x y : E) (hx : ⟪u, x⟫ = 0) :
      ⟪x, y⟫ = ⟪x, p⟫ * ⟪y, p⟫ + ⟪x, q⟫ * ⟪y, q⟫ := by
    have hx' : ⟪x, u⟫ = 0 := by rw [real_inner_comm]; exact hx
    rw [parseval p q u hpp hqq hu hpq hpu hqu x y, hx']; ring
  rw [P v1 v1 h1, P v2 v3 h2, P v2 v2 h2, P v3 v1 h3, P v3 v3 h3, P v1 v2 h1]
  ring

theorem prod_bound (g1 g2 g3 M1 M2 M3 : ℝ) (h1 : |g1| ≤ M1) (h2 : |g2| ≤ M2) (h3 : |g3| ≤ M3) :
    0 ≤ M1 * M2 * M3 + g1 * g2 * g3 := by
  have a : |g1 * g2 * g3| ≤ M1 * M2 * M3 := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)) h3
      (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans h1) ((abs_nonneg _).trans h2))
  linarith [neg_abs_le (g1 * g2 * g3)]

theorem Pz_decomp (m x y w gab gbc gca : ℝ)
    (hdet : (1 - x ^ 2) * gbc ^ 2 + (1 - y ^ 2) * gca ^ 2 + (1 - w ^ 2) * gab ^ 2 =
      (1 - x ^ 2) * (1 - y ^ 2) * (1 - w ^ 2) + 2 * (gab * gbc * gca)) :
    Pz m x y w = (1 - x ^ 2) * ((m - y * w) ^ 2 - gbc ^ 2) +
      (1 - y ^ 2) * ((m - w * x) ^ 2 - gca ^ 2) + (1 - w ^ 2) * ((m - x * y) ^ 2 - gab ^ 2) +
        2 * ((m - x * y) * (m - y * w) * (m - w * x) + gab * gbc * gca) := by
  unfold Pz; linear_combination hdet

/-! ## 取等后的配置 -/

theorem tau_z {X : Points 7} {u : E} (hu : ⟪u, u⟫ = 1) {τ : Fin 7 → Fin 7}
    (hτX : ∀ i, X (τ i) = halfTurn u (X i)) (k : Fin 7) : ⟪X (τ k), u⟫ = ⟪X k, u⟫ := by
  rw [hτX, halfTurn_inner _ _ hu]

theorem tau_hv {X : Points 7} {u : E} (hu : ⟪u, u⟫ = 1) {τ : Fin 7 → Fin 7}
    (hτX : ∀ i, X (τ i) = halfTurn u (X i)) (k : Fin 7) : hv u (X (τ k)) = -hv u (X k) := by
  rw [hτX, hv_halfTurn _ _ hu]

theorem hv_self {X : Points 7} {u : E} (hu : ⟪u, u⟫ = 1) (hunit : ∀ i, ⟪X i, X i⟫ = 1)
    (k : Fin 7) : ⟪hv u (X k), hv u (X k)⟫ = 1 - ⟪X k, u⟫ ^ 2 := by
  have := hv_inner u (X k) (X k) hu
  rw [hunit] at this; linarith

theorem pt_plus {X : Points 7} {u : E} (k : Fin 7) (z : ℝ) (hz : ⟪X k, u⟫ = z) :
    X k = z • u + hv u (X k) := by
  rw [← hz]; exact x_eq_hv u (X k)

theorem pt_minus {X : Points 7} {u : E} (hu : ⟪u, u⟫ = 1) {τ : Fin 7 → Fin 7}
    (hτX : ∀ i, X (τ i) = halfTurn u (X i)) (k : Fin 7) (z : ℝ) (hz : ⟪X k, u⟫ = z) :
    X (τ k) = z • u - hv u (X k) := by
  rw [x_eq_hv u (X (τ k)), tau_z hu hτX k, hz, tau_hv hu hτX k, sub_eq_add_neg]

/-- 高度为 `(-R, m, m)`、水平内积已规范化时的全等。 -/
theorem half_core (hM101 : M101) {X : Points 7} {u : E} (hu : ⟪u, u⟫ = 1)
    (hunit : ∀ i, ⟪X i, X i⟫ = 1) {τ : Fin 7 → Fin 7} (hτ : Function.Involutive τ)
    (hτX : ∀ i, X (τ i) = halfTurn u (X i)) {i0 : Fin 7} (hfix : ∀ i, τ i = i ↔ i = i0)
    (hX0 : X i0 = u) {A B C : Fin 7} (hA : A ≠ i0) (hB : B ≠ i0) (hC : C ≠ i0)
    (hAB : Sep τ A B) (hAC : Sep τ A C) (hBC : Sep τ B C)
    (zA : ⟪X A, u⟫ = -(1 - tau7)) (zB : ⟪X B, u⟫ = tau7) (zC : ⟪X C, u⟫ = tau7)
    (gAB : ⟪hv u (X A), hv u (X B)⟫ = hh ^ 2) (gAC : ⟪hv u (X A), hv u (X C)⟫ = -hh ^ 2)
    (gBC : ⟪hv u (X B), hv u (X C)⟫ = tau7 - tau7 ^ 2) : shape X = shape ref := by
  have haa : ⟪hv u (X A), hv u (X A)⟫ = hh ^ 2 := by
    rw [hv_self hu hunit, zA, neg_sq, one_sub_R_sq]
  have hbb : ⟪hv u (X B), hv u (X B)⟫ = 1 - tau7 ^ 2 := by
    rw [hv_self hu hunit, zB]
  exact half_frame hM101 X ![i0, A, τ A, B, τ B, C, τ C]
    (G_inj τ hτ i0 hfix hA hB hC hAB hAC hBC) u (hv u (X A)) (hv u (X B)) (hv u (X C)) hu
    (hv_perp _ _ hu) (hv_perp _ _ hu) (hv_perp _ _ hu) haa hbb gAB gAC gBC hX0
    (pt_plus A _ zA) (pt_minus hu hτX A _ zA) (pt_plus B _ zB)
    (pt_minus hu hτX B _ zB) (pt_plus C _ zC) (pt_minus hu hτX C _ zC)

/-- 选取各对的代表使水平内积的符号与代表一致。 -/
theorem half_signs (hM101 : M101) {X : Points 7} {u : E} (hu : ⟪u, u⟫ = 1)
    (hunit : ∀ i, ⟪X i, X i⟫ = 1) {τ : Fin 7 → Fin 7} (hτ : Function.Involutive τ)
    (hτX : ∀ i, X (τ i) = halfTurn u (X i)) {i0 : Fin 7} (hfix : ∀ i, τ i = i ↔ i = i0)
    (hX0 : X i0 = u) {A B C : Fin 7} (hA : A ≠ i0) (hB : B ≠ i0) (hC : C ≠ i0)
    (hAB : Sep τ A B) (hAC : Sep τ A C) (hBC : Sep τ B C)
    (zA : ⟪X A, u⟫ = -(1 - tau7)) (zB : ⟪X B, u⟫ = tau7) (zC : ⟪X C, u⟫ = tau7)
    (gAB : ⟪hv u (X A), hv u (X B)⟫ ^ 2 = (hh ^ 2) ^ 2)
    (gAC : ⟪hv u (X A), hv u (X C)⟫ ^ 2 = (hh ^ 2) ^ 2)
    (gprod : ⟪hv u (X A), hv u (X B)⟫ * ⟪hv u (X B), hv u (X C)⟫ *
      ⟪hv u (X C), hv u (X A)⟫ = -(hh ^ 2 * (tau7 - tau7 ^ 2) * hh ^ 2)) :
    shape X = shape ref := by
  have hh4 : hh ^ 2 * hh ^ 2 ≠ 0 := by have := hh_pos; positivity
  have hτB : τ B ≠ i0 := fun e => hB (by rw [← hτ B, e, (hfix i0).mpr rfl])
  have hτC : τ C ≠ i0 := fun e => hC (by rw [← hτ C, e, (hfix i0).mpr rfl])
  rw [real_inner_comm (hv u (X A)) (hv u (X C))] at gprod
  have eAB : ⟪hv u (X A), hv u (X B)⟫ = hh ^ 2 ∨ ⟪hv u (X A), hv u (X B)⟫ = -hh ^ 2 := by
    have h := gAB
    have : (⟪hv u (X A), hv u (X B)⟫ - hh ^ 2) * (⟪hv u (X A), hv u (X B)⟫ + hh ^ 2) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  have eAC : ⟪hv u (X A), hv u (X C)⟫ = hh ^ 2 ∨ ⟪hv u (X A), hv u (X C)⟫ = -hh ^ 2 := by
    have h := gAC
    have : (⟪hv u (X A), hv u (X C)⟫ - hh ^ 2) * (⟪hv u (X A), hv u (X C)⟫ + hh ^ 2) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  have tB := tau_hv hu hτX B
  have tC := tau_hv hu hτX C
  have zτB : ⟪X (τ B), u⟫ = tau7 := by rw [tau_z hu hτX, zB]
  have zτC : ⟪X (τ C), u⟫ = tau7 := by rw [tau_z hu hτX, zC]
  rcases eAB with e1 | e1 <;> rcases eAC with e2 | e2
  · -- 交换 C 的代表
    have g3 : ⟪hv u (X B), hv u (X C)⟫ = -(tau7 - tau7 ^ 2) := by
      rw [e1, e2] at gprod
      have : hh ^ 2 * hh ^ 2 * (⟪hv u (X B), hv u (X C)⟫ + (tau7 - tau7 ^ 2)) = 0 := by
        linear_combination gprod
      have := (mul_eq_zero.mp this).resolve_left hh4
      linarith
    refine half_core hM101 hu hunit hτ hτX hfix hX0 hA hB hτC hAB
      (hAC.swap_right hτ) (hBC.swap_right hτ) zA zB zτC e1 ?_ ?_
    · rw [tC, inner_neg_right, e2]
    · rw [tC, inner_neg_right, g3, neg_neg]
  · have g3 : ⟪hv u (X B), hv u (X C)⟫ = tau7 - tau7 ^ 2 := by
      rw [e1, e2] at gprod
      have : hh ^ 2 * hh ^ 2 * (⟪hv u (X B), hv u (X C)⟫ - (tau7 - tau7 ^ 2)) = 0 := by
        linear_combination -gprod
      have := (mul_eq_zero.mp this).resolve_left hh4
      linarith
    exact half_core hM101 hu hunit hτ hτX hfix hX0 hA hB hC hAB hAC hBC zA zB zC
      e1 e2 g3
  · have g3 : ⟪hv u (X B), hv u (X C)⟫ = tau7 - tau7 ^ 2 := by
      rw [e1, e2] at gprod
      have : hh ^ 2 * hh ^ 2 * (⟪hv u (X B), hv u (X C)⟫ - (tau7 - tau7 ^ 2)) = 0 := by
        linear_combination -gprod
      have := (mul_eq_zero.mp this).resolve_left hh4
      linarith
    refine half_core hM101 hu hunit hτ hτX hfix hX0 hA hτB hτC
      ((hAB.swap_right hτ)) (hAC.swap_right hτ) ((hBC.swap_left hτ).swap_right hτ) zA zτB zτC
      ?_ ?_ ?_
    · rw [tB, inner_neg_right, e1, neg_neg]
    · rw [tC, inner_neg_right, e2]
    · rw [tB, tC, inner_neg_left, inner_neg_right, neg_neg, g3]
  · have g3 : ⟪hv u (X B), hv u (X C)⟫ = -(tau7 - tau7 ^ 2) := by
      rw [e1, e2] at gprod
      have : hh ^ 2 * hh ^ 2 * (⟪hv u (X B), hv u (X C)⟫ + (tau7 - tau7 ^ 2)) = 0 := by
        linear_combination gprod
      have := (mul_eq_zero.mp this).resolve_left hh4
      linarith
    refine half_core hM101 hu hunit hτ hτX hfix hX0 hA hτB hC
      (hAB.swap_right hτ) hAC (hBC.swap_left hτ) zA zτB zC ?_ e2 ?_
    · rw [tB, inner_neg_right, e1, neg_neg]
    · rw [tB, inner_neg_left, g3, neg_neg]


/-! ## 有二重轴的情形 -/

theorem low_of_pair {z : ℝ} (h : 2 * z ^ 2 - 1 ≤ tau7) : -(1 - tau7) ≤ z := by
  have hR := tau7_param.R_sq
  have hb := tau7_bounds
  nlinarith

/-- 高度与水平内积的代数部分：只剩 `(-R, m, m)` 的排列，且相应不等式取等。 -/
theorem half_alg {x y w gab gbc gca : ℝ}
    (xa : -(1 - tau7) ≤ x) (xb : x ≤ tau7) (ya : -(1 - tau7) ≤ y) (yb : y ≤ tau7)
    (wa : -(1 - tau7) ≤ w) (wb : w ≤ tau7)
    (zxy : x * y ≤ tau7) (zyw : y * w ≤ tau7) (zwx : w * x ≤ tau7)
    (bab : |gab| ≤ tau7 - x * y) (bbc : |gbc| ≤ tau7 - y * w) (bca : |gca| ≤ tau7 - w * x)
    (hdet : (1 - x ^ 2) * gbc ^ 2 + (1 - y ^ 2) * gca ^ 2 + (1 - w ^ 2) * gab ^ 2 =
      (1 - x ^ 2) * (1 - y ^ 2) * (1 - w ^ 2) + 2 * (gab * gbc * gca)) :
    (x = -(1 - tau7) ∧ y = tau7 ∧ w = tau7 ∧ gab ^ 2 = (hh ^ 2) ^ 2 ∧
      gca ^ 2 = (hh ^ 2) ^ 2 ∧ gab * gbc * gca = -(hh ^ 2 * (tau7 - tau7 ^ 2) * hh ^ 2)) ∨
    (x = tau7 ∧ y = -(1 - tau7) ∧ w = tau7 ∧ gbc ^ 2 = (hh ^ 2) ^ 2 ∧
      gab ^ 2 = (hh ^ 2) ^ 2 ∧ gab * gbc * gca = -(hh ^ 2 * (tau7 - tau7 ^ 2) * hh ^ 2)) ∨
    (x = tau7 ∧ y = tau7 ∧ w = -(1 - tau7) ∧ gca ^ 2 = (hh ^ 2) ^ 2 ∧
      gbc ^ 2 = (hh ^ 2) ^ 2 ∧ gab * gbc * gca = -(hh ^ 2 * (tau7 - tau7 ^ 2) * hh ^ 2)) := by
  have hb7 := tau7_bounds
  have hR := tau7_param.R_sq
  have nn (t : ℝ) (h0 : -(1 - tau7) ≤ t) (h1 : t ≤ tau7) : 0 < 1 - t ^ 2 := by
    have p1 := mul_nonneg (by linarith only [h0] : (0 : ℝ) ≤ t + (1 - tau7))
      (by linarith only [h1] : (0 : ℝ) ≤ tau7 - t)
    have p2 := mul_nonneg (by linarith only [h0] : (0 : ℝ) ≤ t + (1 - tau7))
      (by linarith only [hb7.2] : (0 : ℝ) ≤ 1 - 2 * tau7)
    have p3 := mul_pos (by linarith only [hb7.1] : (0 : ℝ) < tau7)
      (by linarith only [hb7.2] : (0 : ℝ) < 2 - tau7)
    nlinarith only [p1, p2, p3]
  have qq (g M : ℝ) (h : |g| ≤ M) : 0 ≤ M ^ 2 - g ^ 2 := by
    have h' := abs_le.mp h
    nlinarith only [mul_nonneg (by linarith only [h'.1] : (0 : ℝ) ≤ M + g)
      (by linarith only [h'.2] : (0 : ℝ) ≤ M - g)]
  have n1 := nn x xa xb
  have n2 := nn y ya yb
  have n3 := nn w wa wb
  have q1 := qq gbc _ bbc
  have q2 := qq gca _ bca
  have q3 := qq gab _ bab
  have q4 := prod_bound gab gbc gca _ _ _ bab bbc bca
  have hP := Pz_decomp tau7 x y w gab gbc gca hdet
  have hle := Pz_le tau7_param xa xb ya yb wa wb
  have s1 := mul_nonneg n1.le q1
  have s2 := mul_nonneg n2.le q2
  have s3 := mul_nonneg n3.le q3
  generalize hT1 : (1 - x ^ 2) * ((tau7 - y * w) ^ 2 - gbc ^ 2) = T1 at hP s1
  generalize hT2 : (1 - y ^ 2) * ((tau7 - w * x) ^ 2 - gca ^ 2) = T2 at hP s2
  generalize hT3 : (1 - w ^ 2) * ((tau7 - x * y) ^ 2 - gab ^ 2) = T3 at hP s3
  generalize hT4 : (tau7 - x * y) * (tau7 - y * w) * (tau7 - w * x) + gab * gbc * gca = T4
    at hP q4
  generalize hPP : Pz tau7 x y w = PP at hP hle
  have t1 : T1 = 0 := by linarith only [hP, hle, s1, s2, s3, q4]
  have t2 : T2 = 0 := by linarith only [hP, hle, s1, s2, s3, q4]
  have t3 : T3 = 0 := by linarith only [hP, hle, s1, s2, s3, q4]
  have t4 : T4 = 0 := by linarith only [hP, hle, s1, s2, s3, q4]
  have hP0 : PP = 0 := by linarith only [hP, t1, t2, t3, t4]
  have e1 : gbc ^ 2 = (tau7 - y * w) ^ 2 := by
    have := (mul_eq_zero.mp (hT1.trans t1)).resolve_left n1.ne'; linarith
  have e2 : gca ^ 2 = (tau7 - w * x) ^ 2 := by
    have := (mul_eq_zero.mp (hT2.trans t2)).resolve_left n2.ne'; linarith
  have e3 : gab ^ 2 = (tau7 - x * y) ^ 2 := by
    have := (mul_eq_zero.mp (hT3.trans t3)).resolve_left n3.ne'; linarith
  have hk := hh_sq_eq
  have t4' := hT4.trans t4
  rcases Pz_eq_zero tau7_param xa xb ya yb wa wb zxy zyw zwx (hPP.trans hP0) with
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> subst h1 h2 h3
  · left
    refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
    · rw [e3, ← hk]; ring
    · rw [e2, ← hk]; ring
    · rw [← hk]; linear_combination t4'
  · right; left
    refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
    · rw [e1, ← hk]; ring
    · rw [e3, ← hk]; ring
    · rw [← hk]; linear_combination t4'
  · right; right
    refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
    · rw [e2, ← hk]; ring
    · rw [e1, ← hk]; ring
    · rw [← hk]; linear_combination t4'

theorem half_case (hM101 : M101) {X : Points 7} (hX : Configuration X) (hH : HasAxisHalf X)
    (hmax : MaxLe X tau7) : shape X = shape ref := by
  obtain ⟨u0, hu0, hp⟩ := hH
  have hu0' : ⟪u0, u0⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu0]; norm_num
  have hunit : ∀ i, ⟪X i, X i⟫ = 1 := fun i => by
    rw [real_inner_self_eq_norm_sq, hX.2 i]; norm_num
  obtain ⟨τ, hτ0⟩ := index_of_preserves X _ hp
  have hinv : Function.Involutive τ := invol_of hX.1 (halfTurn_invol u0 hu0') hτ0
  have hfixX : ∀ i, τ i = i → X i = u0 ∨ X i = -u0 := fun i hi =>
    halfTurn_fixed u0 (X i) hu0' (hunit i) (by rw [← hτ0, hi])
  obtain ⟨i0, hfix⟩ := unique_fixed τ hinv (by
    intro i j k hi hj hk hij
    have hXij : X i ≠ X j := fun e => hij (hX.1 e)
    rcases hfixX i hi with h1 | h1 <;> rcases hfixX j hj with h2 | h2
    · exact absurd (h1.trans h2.symm) hXij
    · rcases hfixX k hk with h3 | h3
      · left; exact hX.1 (h3.trans h1.symm)
      · right; exact hX.1 (h3.trans h2.symm)
    · rcases hfixX k hk with h3 | h3
      · right; exact hX.1 (h3.trans h2.symm)
      · left; exact hX.1 (h3.trans h1.symm)
    · exact absurd (h1.trans h2.symm) hXij)
  have hgu : halfTurn (X i0) = halfTurn u0 := by
    rcases hfixX i0 ((hfix i0).mpr rfl) with h | h <;> rw [h]
    exact halfTurn_neg u0
  have hτX : ∀ i, X (τ i) = halfTurn (X i0) (X i) := fun i => by rw [hgu]; exact hτ0 i
  have hu : ⟪X i0, X i0⟫ = 1 := hunit i0
  obtain ⟨u, hXu⟩ : ∃ u, X i0 = u := ⟨_, rfl⟩
  rw [hXu] at hτX hu
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := exists_pairs τ hinv i0
  have hca := hac.symm hinv
  -- 高度与水平内积的界
  have zle (k : Fin 7) (hk : k ≠ i0) : ⟪X k, u⟫ ≤ tau7 := by
    have := maxLe_of_ne hmax (Ne.symm hk)
    rwa [hXu, real_inner_comm] at this
  have zge (k : Fin 7) (hk : k ≠ i0) : -(1 - tau7) ≤ ⟪X k, u⟫ := by
    have hne : k ≠ τ k := fun e => hk ((hfix k).mp e.symm)
    have h1 := maxLe_of_ne hmax hne
    rw [hv_inner u _ _ hu, tau_z hu hτX, tau_hv hu hτX, inner_neg_right, hv_self hu hunit] at h1
    exact low_of_pair (by linarith)
  have gle (k l : Fin 7) (hkl : Sep τ k l) :
      |⟪hv u (X k), hv u (X l)⟫| ≤ tau7 - ⟪X k, u⟫ * ⟪X l, u⟫ := by
    have h1 := maxLe_of_ne hmax hkl.1
    have h2 := maxLe_of_ne hmax hkl.2
    rw [hv_inner u _ _ hu] at h1
    rw [hv_inner u _ _ hu, tau_z hu hτX, tau_hv hu hτX, inner_neg_right] at h2
    rw [abs_le]; constructor <;> linarith
  have zz (k l : Fin 7) (hkl : Sep τ k l) : ⟪X k, u⟫ * ⟪X l, u⟫ ≤ tau7 := by
    have := gle k l hkl
    linarith [abs_nonneg ⟪hv u (X k), hv u (X l)⟫]
  have hdet := gram_det u (hv u (X a)) (hv u (X b)) (hv u (X c)) hu (hv_perp _ _ hu)
    (hv_perp _ _ hu) (hv_perp _ _ hu)
  rw [hv_self hu hunit, hv_self hu hunit, hv_self hu hunit] at hdet
  rcases half_alg (zge a ha) (zle a ha) (zge b hb) (zle b hb) (zge c hc) (zle c hc)
    (zz a b hab) (zz b c hbc) (zz c a hca) (gle a b hab) (gle b c hbc) (gle c a hca) hdet with
    ⟨h1, h2, h3, g1, g2, g3⟩ | ⟨h1, h2, h3, g1, g2, g3⟩ | ⟨h1, h2, h3, g1, g2, g3⟩
  · exact half_signs hM101 hu hunit hinv hτX hfix hXu ha hb hc hab hac hbc h1 h2 h3 g1
      (by rw [real_inner_comm]; exact g2) g3
  · refine half_signs hM101 hu hunit hinv hτX hfix hXu hb hc ha hbc (hab.symm hinv) hca h2 h3 h1
      g1 (by rw [real_inner_comm]; exact g2) ?_
    linear_combination g3
  · refine half_signs hM101 hu hunit hinv hτX hfix hXu hc ha hb hca (hbc.symm hinv) hab h3 h1 h2
      g1 (by rw [real_inner_comm]; exact g2) ?_
    linear_combination g3

end Sphere.Work.M804
