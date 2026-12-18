import SphereWork.M539.Convex

/-!
# M539：高度系数为正时唯一的受限最低者是正方反棱柱

由 M537，受限最低者是参数之和不超过 `Cδ` 的 `inHalf M u v ψ`。高度系数与扭转系数为正时，
截面中心 `(M, 0, 0, 0)` 严格最小，而中心本身可行（`M ≥ q` 时四条跨环正号边不超过 `M`），
故受限最低者只能是中心，即平方高度 `M` 的正方反棱柱；反向由紧性存在最低者。
-/

noncomputable section
open Filter Topology

namespace Sphere.Work.M539
open Sphere Sphere.Tasks

theorem spec_softExp {s : ℝ} (hs : 0 < s) : FiniteSpectrum (softExp s) 1 := by
  refine ⟨one_pos, fun _ => 1 / s, fun _ => s, -(1 / s), fun _ => ⟨by positivity, hs⟩, ?_⟩
  intro t _
  simp only [softExp, expPot, Finset.univ_unique, Finset.sum_singleton]
  field_simp
  ring

theorem cont_softExp (s : ℝ) : Continuous (softExp s) := by unfold softExp; fun_prop

/-- 编码点的二阶量。 -/
theorem base_D2vals {s ε : ℝ} (hsm : ContDiffOn ℝ 2 (F (softExp s)) (Metric.ball base ε))
    (hε : 0 < ε) :
    fderiv ℝ (fderiv ℝ (F (softExp s))) base wh wh = 2 * heightCoef (softExp s) codeQ ∧
      fderiv ℝ (fderiv ℝ (F (softExp s))) base wψ wψ = eightGamma s := by
  have hU := (Metric.isOpen_ball : IsOpen (Metric.ball base ε))
  have hb : base ∈ Metric.ball base ε := Metric.mem_ball_self hε
  have Lh := iter2_line hsm hU (w := wh) hb
  have Lψ := iter2_line hsm hU (w := wψ) hb
  constructor
  · have hfun : (fun x => Energy (dot (softExp s))
        (inHalf codeQ (id x) ((0 : ℝ → ℝ) x) ((0 : ℝ → ℝ) x)))
        = fun t : ℝ => F (softExp s) (base + t • wh) := by
      funext t; simp [F, wh, base]
    simp only [heightCoef, cfLine, hfun]
    rw [Lh]
    norm_num
    ring
  · have hfun : (fun x => Energy (dot (softExp s))
        (inHalf codeQ ((0 : ℝ → ℝ) x) ((0 : ℝ → ℝ) x) (id x)))
        = fun t : ℝ => F (softExp s) (base + t • wψ) := by
      funext t; simp [F, wψ, base]
    simp only [eightGamma, cfLine, hfun]
    rw [Lψ]
    ring

/-- 中心可行。 -/
theorem center_feasible {M : ℝ} (hM : codeQ ≤ M)
    (hG : Good (hA (M, 0, 0, 0)) (hB (M, 0, 0, 0)) (hH (M, 0, 0, 0)) (hE (M, 0, 0, 0))
      (hC (M, 0, 0, 0)) (hS (M, 0, 0, 0))) :
    Configuration (inHalf M 0 0 0) ∧ MaxLe (inHalf M 0 0 0) M := by
  have hM0 : 0 ≤ M := le_trans q_pos.le hM
  have hpt := inHalf_hgt (M, 0, 0, 0)
  simp only at hpt
  rw [hpt]
  refine ⟨hG.config, ?_⟩
  have hah := hAH (M, 0, 0, 0) hM0
  have hbe := hBE (M, 0, 0, 0) hM0
  -- 四条跨环正号边都等于 `-M + (1 - M)√2/2`
  have hval : ∀ a b c : ℝ, a = Real.sqrt M → b = Real.sqrt M → c = Real.sqrt 2 / 2 →
      Qp a b c ≤ M := by
    rintro a b c rfl rfl rfl
    unfold Qp
    have h1 : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hM0
    have hM1 : M < 1 := by
      have := hG.M_lt hah; simp only at this; linarith
    have h2 : R (Real.sqrt M) * R (Real.sqrt M) = 1 - M := by
      rw [← sq, R_sq (by rw [Real.sq_sqrt hM0]; linarith), Real.sq_sqrt hM0]
    rw [h1, h2]
    have hq := q_half
    have hs := sqrt2_bounds
    nlinarith
  have eA : hA (M, 0, 0, 0) = Real.sqrt M := by simp [hA]
  have eB : hB (M, 0, 0, 0) = Real.sqrt M := by simp [hB]
  have eH : hH (M, 0, 0, 0) = Real.sqrt M := by simp [hH]
  have eE : hE (M, 0, 0, 0) = Real.sqrt M := by simp [hE]
  have eC : hC (M, 0, 0, 0) = Real.sqrt 2 / 2 := by simp [hC]
  have eS : hS (M, 0, 0, 0) = Real.sqrt 2 / 2 := by simp [hS]
  exact maxLe_ring8 hG hah hbe (hval _ _ _ eA eB eC) (hval _ _ _ eA eE eS)
    (hval _ _ _ eH eB eS) (hval _ _ _ eH eE eC)

/-- 高度系数为正的情形。 -/
theorem case_pos (hM537 : M537) {s : ℝ} (hs : 0 < s) (hH : 0 < heightCoef (softExp s) codeQ)
    (hγ : 0 < eightGamma s) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ X : Points 8, Configuration X →
      (capMin (softExp s) (codeQ + δ) X ↔ shape X = shape (antiprism (codeQ + δ))) := by
  obtain ⟨C, hC, hev⟩ := hM537 1 (softExp s) (spec_softExp hs)
  obtain ⟨ε, hε, hgood, hsm⟩ := F_ball (smooth_softExp s)
  obtain ⟨hvh, hvψ⟩ := base_D2vals hsm hε
  obtain ⟨ρ, hρ, hρε, hpd⟩ := slice_posdef hsm hε (by rw [hvh]; linarith) (by rw [hvψ]; exact hγ)
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < ρ := nhdsWithin_le_nhds (eventually_lt_nhds hρ)
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), C * δ < ρ := by
    have ht : Tendsto (fun δ : ℝ => C * δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have : Tendsto (fun δ : ℝ => C * δ) (𝓝 (0 : ℝ)) (𝓝 (C * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact ht.eventually (eventually_lt_nhds hρ)
  have h3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  have h4 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1 / 2 :=
    nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num))
  filter_upwards [hev, h1, h2, h3, h4] with δ hX hδ1 hδ2 hδ0 hδ4
  set M := codeQ + δ with hMdef
  have hMq : |M - codeQ| < ρ := by rw [hMdef, add_sub_cancel_left, abs_of_pos hδ0]; exact hδ1
  have hG0 := hgood (M, 0, 0, 0) (lt_of_lt_of_le
    (dist_base_lt hMq (by simpa using hρ) (by simpa using hρ) (by simpa using hρ)) hρε)
  obtain ⟨hcfg0, hmax0⟩ := center_feasible (by rw [hMdef]; linarith) hG0
  -- 正向
  have fwd : ∀ X : Points 8, capMin (softExp s) M X → shape X = shape (antiprism M) := by
    intro X hXmin
    obtain ⟨u, v, ψ, hsum, hshape⟩ := hX X hXmin
    have a1 := abs_nonneg u; have a2 := abs_nonneg v; have a3 := abs_nonneg ψ
    by_cases hz : u = 0 ∧ v = 0 ∧ ψ = 0
    · obtain ⟨rfl, rfl, rfl⟩ := hz
      rw [hshape, shape_antiprism]
    · have hne : u ≠ 0 ∨ v ≠ 0 ∨ ψ ≠ 0 := by tauto
      have hlt := center_min hsm hρ hρε hpd hMq (by linarith) (by linarith) (by linarith) hne
      have hle := hXmin.2.2 _ hcfg0 hmax0
      rw [energy_shape (softExp s) hshape] at hle
      simp only [F] at hlt
      linarith
  intro X hXcfg
  constructor
  · exact fwd X
  · intro hXs
    obtain ⟨Z, hZ⟩ := capMin_exists (cont_softExp s)
      (show M < 1 by rw [hMdef]; linarith [q_bounds.2]) hcfg0 hmax0
    exact capMin_shape hZ ((fwd Z hZ).trans hXs.symm)

end Sphere.Work.M539
