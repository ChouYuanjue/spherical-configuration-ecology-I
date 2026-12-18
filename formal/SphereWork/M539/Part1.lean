import SphereWork.M539.Slope

/-!
# M539：曲线上的二阶系数

沿曲线 `γ(v) = (q, curveU q v, v, curvePsi q v)`，二阶链式法则给出
`(F∘γ)''(0) = D²F(γ₀)(γ', γ') + DF(γ₀)(γ'')`。由对称性，`DF` 在编码点对 `u, v, ψ` 三个方向为零，
而 `γ''` 的 `M` 分量为零；二阶型的交叉项为零。`γ' = (0, 0, 1, ψ₁)`，故
`(F∘γ)''(0) = 2·heightCoef + ψ₁²·eightGamma`，再由 `ψ₁² = 2q²K²/(1 - q)²` 得题面恒等式。
-/

noncomputable section
open Filter Topology

namespace Sphere.Work.M539
open Sphere Sphere.Tasks

/-! ## 光滑球 -/

theorem F_ball {f : ℝ → ℝ} (hf : ∀ t < 1, ContDiffAt ℝ 2 f t) :
    ∃ ε > 0, (∀ p, dist p base < ε → Good (hA p) (hB p) (hH p) (hE p) (hC p) (hS p)) ∧
      ContDiffOn ℝ 2 (F f) (Metric.ball base ε) := by
  obtain ⟨ε, hε, hgood⟩ := good_ball
  refine ⟨ε, hε, hgood, fun p hp => ?_⟩
  have hG := hgood p hp
  have h1 : ContDiffAt ℝ 2 (Fc f) p := cd_Fc hf hG
  have h2 : F f =ᶠ[𝓝 p] Fc f := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hp] with q hq
    exact F_eq_Fc f (hgood q hq)
  exact (h1.congr_of_eventuallyEq h2).contDiffWithinAt

theorem smooth_softExp (s : ℝ) : ∀ t < 1, ContDiffAt ℝ 2 (softExp s) t := by
  intro t _
  have : ContDiff ℝ 2 (softExp s) := by unfold softExp; fun_prop
  exact this.contDiffAt

/-! ## 一般引理 -/

section general
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : V → ℝ} {U : Set V}

theorem deriv_differentiableAt {γ : ℝ → V} (hγ : ContDiffAt ℝ 2 γ 0) :
    DifferentiableAt ℝ (deriv γ) 0 := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ γ) 0 := hγ.fderiv_right (by norm_num)
  have h2 : ContDiffAt ℝ 1 (fun t => fderiv ℝ γ t 1) 0 := h1.clm_apply contDiffAt_const
  exact h2.differentiableAt (by norm_num)

/-- 沿曲线的二阶链式法则。 -/
theorem iter2_curve (hG : ContDiffOn ℝ 2 G U) (hU : IsOpen U) {γ : ℝ → V}
    (hγ : ContDiffAt ℝ 2 γ 0) (h0 : γ 0 ∈ U) :
    iteratedDeriv 2 (fun t => G (γ t)) 0 =
      fderiv ℝ (fderiv ℝ G) (γ 0) (deriv γ 0) (deriv γ 0) +
        fderiv ℝ G (γ 0) (deriv (deriv γ) 0) := by
  have hγd : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ γ t :=
    (hγ.eventually (by simp)).mono fun t ht => ht.differentiableAt (by norm_num)
  have hγU : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U :=
    hγ.continuousAt.preimage_mem_nhds (hU.mem_nhds h0)
  have hGd : ∀ x ∈ U, DifferentiableAt ℝ G x := fun x hx =>
    (hG.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have hderiv : deriv (fun t => G (γ t)) =ᶠ[𝓝 0] fun t => fderiv ℝ G (γ t) (deriv γ t) := by
    filter_upwards [hγd, hγU] with t h1 h2
    exact ((hGd _ h2).hasFDerivAt.comp_hasDerivAt t h1.hasDerivAt).deriv
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ G) U := hG.fderiv_of_isOpen hU (by norm_num)
  have hDd : DifferentiableAt ℝ (fderiv ℝ G) (γ 0) :=
    (h1.contDiffAt (hU.mem_nhds h0)).differentiableAt (by norm_num)
  have hA := hDd.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hγ.differentiableAt (by norm_num)).hasDerivAt
  have hB := (deriv_differentiableAt hγ).hasDerivAt
  have hC := hA.clm_apply hB
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hderiv.deriv_eq]
  exact hC.deriv

/-- 偶函数在零处的方向导数为零。 -/
theorem fderiv_even_zero {p w : V} (hd : DifferentiableAt ℝ G p)
    (heven : ∀ t : ℝ, G (p + (-t) • w) = G (p + t • w)) : fderiv ℝ G p w = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => G (p + t • w)) (fderiv ℝ G (p + (0 : ℝ) • w) w) 0 := by
    have hl := line_deriv p w (0 : ℝ)
    have hd' : DifferentiableAt ℝ G (p + (0 : ℝ) • w) := by simpa using hd
    exact hd'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
  have h1' : HasDerivAt (fun t : ℝ => G (p + t • w)) (fderiv ℝ G (p + (0 : ℝ) • w) w)
      (-0 : ℝ) := by rw [neg_zero]; exact h1
  have h2 := h1'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  have heq : ((fun t : ℝ => G (p + t • w)) ∘ Neg.neg) = fun t : ℝ => G (p + t • w) := by
    funext t; simp only [Function.comp]; exact heven t
  rw [heq] at h2
  have := h1.unique h2
  simp only [zero_smul, add_zero] at this
  linarith

/-- 对称给出二阶型交叉项为零。 -/
theorem cross_zero (hG : ContDiffOn ℝ 2 G U) (hU : IsOpen U) {p w1 w2 : V} (hp : p ∈ U)
    (hsym : ∀ t : ℝ, G (p + t • (w1 + w2)) = G (p + t • (-w1 + w2))) :
    fderiv ℝ (fderiv ℝ G) p w1 w2 + fderiv ℝ (fderiv ℝ G) p w2 w1 = 0 := by
  have h1 := iter2_line hG hU (w := w1 + w2) hp
  have h2 := iter2_line hG hU (w := -w1 + w2) hp
  have hfun : (fun t : ℝ => G (p + t • (w1 + w2))) = fun t : ℝ => G (p + t • (-w1 + w2)) :=
    funext hsym
  rw [hfun, h2] at h1
  simp only [map_add, map_neg, add_apply, neg_apply] at h1
  linarith

end general

/-! ## 编码点的一阶与二阶量 -/

def wψ : P4 := (0, 0, 0, 1)

theorem F_line (f : ℝ → ℝ) (p w : P4) (t : ℝ) :
    F f (p + t • w) = F f (p.1 + t * w.1, p.2.1 + t * w.2.1, p.2.2.1 + t * w.2.2.1,
      p.2.2.2 + t * w.2.2.2) := by
  obtain ⟨a, b, c, d⟩ := p; obtain ⟨w1, w2, w3, w4⟩ := w
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]

/-- 在 `v = ψ = 0` 的点，`DF` 沿 `(0, 0, 1, z)` 为零（由反射对称）。 -/
theorem DF_v_zero {f : ℝ → ℝ} {M a z : ℝ} (hd : DifferentiableAt ℝ (F f) (M, a, 0, 0)) :
    fderiv ℝ (F f) (M, a, 0, 0) (0, 0, 1, z) = 0 := by
  apply fderiv_even_zero hd
  intro t
  rw [F_line, F_line]
  simp only [mul_zero, add_zero, mul_one, zero_add]
  have := shape_refl M a t (t * z)
  rw [show -(t * z) = -t * z by ring] at this
  exact energy_shape f this

/-- 在 `u = v = ψ = 0` 的点，`DF` 沿 `(0, x, y, 0)` 为零。 -/
theorem DF_uv_zero {f : ℝ → ℝ} {M x y : ℝ} (hd : DifferentiableAt ℝ (F f) (M, 0, 0, 0)) :
    fderiv ℝ (F f) (M, 0, 0, 0) (0, x, y, 0) = 0 := by
  apply fderiv_even_zero hd
  intro t
  rw [F_line, F_line]
  simp only [mul_zero, add_zero, zero_add]
  have := shape_neg M (t * x) (t * y) 0
  rw [show -(t * x) = -t * x by ring, show -(t * y) = -t * y by ring] at this
  exact energy_shape f this

theorem DF_psi_zero {f : ℝ → ℝ} {M : ℝ} (hd : DifferentiableAt ℝ (F f) (M, 0, 0, 0)) :
    fderiv ℝ (F f) (M, 0, 0, 0) wψ = 0 := by
  apply fderiv_even_zero hd
  intro t
  rw [F_line, F_line]
  simp only [wψ, mul_zero, add_zero, mul_one, zero_add]
  have := shape_refl M 0 0 t
  rw [neg_zero] at this
  exact energy_shape f this

/-- `DF` 在 `(M, 0, 0, 0)` 处只依赖 `M` 分量。 -/
theorem DF_slice_zero {f : ℝ → ℝ} {M : ℝ} (hd : DifferentiableAt ℝ (F f) (M, 0, 0, 0))
    (w : P4) (hw : w.1 = 0) : fderiv ℝ (F f) (M, 0, 0, 0) w = 0 := by
  obtain ⟨w1, w2, w3, w4⟩ := w
  simp only at hw
  subst hw
  have hdec : ((0 : ℝ), w2, w3, w4) = ((0 : ℝ), w2, w3, (0 : ℝ)) + w4 • wψ := by
    simp [wψ]
  rw [hdec, map_add, map_smul, DF_uv_zero hd, DF_psi_zero hd, smul_zero, add_zero]

theorem hasDerivAt_fst' {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {g : ℝ → ℝ × P}
    {g' : ℝ × P} {x : ℝ} (h : HasDerivAt g g' x) : HasDerivAt (fun t => (g t).1) g'.1 x := by
  have := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := P) (p := g x)).comp_hasDerivAt x h
  exact this

/-! ## 第一部分 -/

theorem part1 (s : ℝ) : curveCoef 2 s = codeQ ^ 2 * eightK ^ 2 / 2 * eightSigma s := by
  obtain ⟨ε, hε, -, hsm⟩ := F_ball (smooth_softExp s)
  have hU := (Metric.isOpen_ball : IsOpen (Metric.ball base ε))
  have hb : base ∈ Metric.ball base ε := Metric.mem_ball_self hε
  set B := fderiv ℝ (fderiv ℝ (F (softExp s))) base with hBdef
  -- 高度系数与扭转系数
  have Lh := iter2_line hsm hU (w := wh) hb
  have Lv := iter2_line hsm hU (w := wv) hb
  have Lψ := iter2_line hsm hU (w := wψ) hb
  have hH : heightCoef (softExp s) codeQ = B wh wh / 2 := by
    have hfun : (fun x => Energy (dot (softExp s))
        (inHalf codeQ (id x) ((0 : ℝ → ℝ) x) ((0 : ℝ → ℝ) x)))
        = fun t : ℝ => F (softExp s) (base + t • wh) := by
      funext t; simp [F, wh, base]
    simp only [heightCoef, cfLine, hfun]
    rw [Lh, hBdef]
    norm_num
  have hvh : (fun t : ℝ => F (softExp s) (base + t • wv)) =
      fun t : ℝ => F (softExp s) (base + t • wh) := by
    funext t
    simp only [F, base_line, wv, wh]
    simp only [mul_zero, add_zero, mul_one]
    exact energy_shape (softExp s) (shape_swap codeQ t 0 0)
  rw [hvh, Lh] at Lv
  have hG : eightGamma s = B wψ wψ := by
    have hfun : (fun x => Energy (dot (softExp s))
        (inHalf codeQ ((0 : ℝ → ℝ) x) ((0 : ℝ → ℝ) x) (id x)))
        = fun t : ℝ => F (softExp s) (base + t • wψ) := by
      funext t; simp [F, wψ, base]
    simp only [eightGamma, cfLine, hfun]
    rw [Lψ, hBdef]
    ring
  have hcross : B wv wψ + B wψ wv = 0 := by
    apply cross_zero hsm hU hb
    intro t
    rw [F_line, F_line]
    simp only [wv, wψ, base, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, neg_zero,
      zero_add, mul_zero, mul_one, mul_neg, add_zero]
    have := shape_neg codeQ 0 t t
    rw [neg_zero] at this
    exact (energy_shape (softExp s) this).symm
  -- 曲线
  have hD : CDom (codeQ, 0) := cdom_near.self_of_nhds
  set γ : ℝ → P4 := fun v => cpt codeQ v with hγdef
  have hγ : ContDiffAt ℝ 2 γ 0 := by
    have hl : ContDiffAt ℝ 2 (fun v : ℝ => ((codeQ, v) : ℝ × ℝ)) 0 := by fun_prop
    exact (cd_cpt hD).comp (0 : ℝ) hl
  have hγ0 : γ 0 = base := cpt_q0
  set ψ1 := Real.sqrt 2 * codeQ * (1 + codeQ) / (1 - codeQ) ^ 2 with hψ1
  have hγ' : deriv γ 0 = ((0 : ℝ), (0 : ℝ), (1 : ℝ), ψ1) := by
    have h := (curve_hasDerivAt_v hD).deriv
    rw [hasDerivAt_psi_q.deriv] at h
    exact h
  have hγd : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ γ t :=
    (hγ.eventually (by simp)).mono fun t ht => ht.differentiableAt (by norm_num)
  have hγ''1 : (deriv (deriv γ) 0).1 = 0 := by
    have hfst : ∀ᶠ t in 𝓝 (0 : ℝ), (deriv γ t).1 = 0 := by
      filter_upwards [hγd] with t ht
      have h1 := hasDerivAt_fst' ht.hasDerivAt
      have h2 : HasDerivAt (fun t => (γ t).1) 0 t := hasDerivAt_const t codeQ
      exact h1.unique h2
    have h3 := hasDerivAt_fst' (deriv_differentiableAt hγ).hasDerivAt
    have h4 : HasDerivAt (fun t => (deriv γ t).1) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hfst
    exact h3.unique h4
  have hdF : DifferentiableAt ℝ (F (softExp s)) base :=
    (hsm.contDiffAt (hU.mem_nhds hb)).differentiableAt (by norm_num)
  have hDF : fderiv ℝ (F (softExp s)) base (deriv (deriv γ) 0) = 0 :=
    DF_slice_zero hdF _ hγ''1
  have hchain := iter2_curve hsm hU hγ (by rw [hγ0]; exact hb)
  rw [hγ0, hγ', hDF, add_zero] at hchain
  have hdec : ((0 : ℝ), (0 : ℝ), (1 : ℝ), ψ1) = wv + ψ1 • wψ := by simp [wv, wψ]
  rw [hdec] at hchain
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul] at hchain
  -- 代数
  have hval : iteratedDeriv 2 (curveEnergy (softExp s) codeQ) 0 =
      B wh wh + ψ1 ^ 2 * B wψ wψ := by
    have : curveEnergy (softExp s) codeQ = fun t => F (softExp s) (γ t) := rfl
    rw [this, hchain, ← Lv]
    linear_combination ψ1 * hcross
  have hK := K_eq
  have hs := sqrt2_sq
  have hq := q_bounds
  have hq0 : codeQ ≠ 0 := by linarith
  have h1q : (1 - codeQ) ≠ 0 := by linarith
  have hK0 : eightK ≠ 0 := by unfold eightK; positivity
  unfold curveCoef eightSigma eightAlpha
  rw [hval, ← hG, hH, hψ1]
  simp only [Nat.factorial]
  rw [hK]
  field_simp
  rw [hs]
  ring

end Sphere.Work.M539
