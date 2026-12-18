import SphereWork.M539.Exist

/-!
# M539：高度系数为正时的对称中心

在编码点，二阶型在 `(u, v, ψ)` 截面上等于 `2h(a² + b²) + γc²`（`h` 为高度系数、`γ` 为扭转系数），
交叉项由对称为零；两者为正时由连续性在邻域内仍正定。截面中心 `(M, 0, 0, 0)` 的梯度为零，
故能量在中心严格最小。中心即平方高度 `M` 的正方反棱柱。
-/

noncomputable section
open Filter Topology
open scoped RealInnerProductSpace

namespace Sphere.Work.M539
open Sphere Sphere.Tasks

/-! ## 正方反棱柱 -/

section ap
variable (M : ℝ)
theorem ap0 : antiprism M 0 = polar (Real.sqrt M) 0 := by simp [antiprism]
theorem ap1 : antiprism M 1 = polar (Real.sqrt M) (Real.pi / 2) := by
  simp only [antiprism]; norm_num
theorem ap2 : antiprism M 2 = polar (Real.sqrt M) Real.pi := by
  simp only [antiprism]; norm_num; congr 1; ring
theorem ap3 : antiprism M 3 = polar (Real.sqrt M) (3 * (Real.pi / 2)) := by
  simp only [antiprism]; norm_num
theorem ap4 : antiprism M 4 = polar (-Real.sqrt M) (Real.pi / 4) := by
  simp only [antiprism]; norm_num
theorem ap5 : antiprism M 5 = polar (-Real.sqrt M) (Real.pi / 2 + Real.pi / 4) := by
  simp only [antiprism]; norm_num
theorem ap6 : antiprism M 6 = polar (-Real.sqrt M) (Real.pi + Real.pi / 4) := by
  simp only [antiprism]; norm_num; congr 1; ring
theorem ap7 : antiprism M 7 = polar (-Real.sqrt M) (3 * (Real.pi / 2) + Real.pi / 4) := by
  simp only [antiprism]; norm_num
end ap

theorem antiprism_pts (M : ℝ) (i : Fin 8) :
    inHalf M 0 0 0 i = antiprism M (![0, 4, 1, 5, 2, 6, 3, 7] i) := by
  have c4 := cos_pi4; have s4 := sin_pi4
  have ca : Real.cos (Real.pi / 2 + Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [add_comm, Real.cos_add_pi_div_two, s4]
  have sa : Real.sin (Real.pi / 2 + Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [add_comm, Real.sin_add_pi_div_two, c4]
  have cb : Real.cos (Real.pi + Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [add_comm, Real.cos_add_pi, c4]
  have sb : Real.sin (Real.pi + Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [add_comm, Real.sin_add_pi, s4]
  have cc : Real.cos (3 * (Real.pi / 2) + Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [show 3 * (Real.pi / 2) + Real.pi / 4 = Real.pi / 4 + Real.pi + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two, Real.sin_add_pi, s4, neg_neg]
  have sc : Real.sin (3 * (Real.pi / 2) + Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show 3 * (Real.pi / 2) + Real.pi / 4 = Real.pi / 4 + Real.pi + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two, Real.cos_add_pi, c4]
  have c3 : Real.cos (3 * (Real.pi / 2)) = 0 := by
    rw [show 3 * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  have s3 : Real.sin (3 * (Real.pi / 2)) = -1 := by
    rw [show 3 * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
  rw [inHalf_ring8]
  simp only [neg_zero, Real.exp_zero, mul_one, add_zero, c4, s4]
  rcases fin8_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · show ring8 _ _ _ _ _ _ 0 = antiprism M 0
    rw [ring8_0, ap0, polar_eq, Real.cos_zero, Real.sin_zero, mul_one, mul_zero]
  · show ring8 _ _ _ _ _ _ 1 = antiprism M 4
    rw [ring8_1, ap4, polar_neg, c4, s4]
  · show ring8 _ _ _ _ _ _ 2 = antiprism M 1
    rw [ring8_2, ap1, polar_eq, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, mul_one]
  · show ring8 _ _ _ _ _ _ 3 = antiprism M 5
    rw [ring8_3, ap5, polar_neg, ca, sa]
    refine xyz_ext ?_ rfl rfl; ring
  · show ring8 _ _ _ _ _ _ 4 = antiprism M 2
    rw [ring8_4, ap2, polar_eq, Real.cos_pi, Real.sin_pi]
    refine xyz_ext ?_ ?_ rfl <;> ring
  · show ring8 _ _ _ _ _ _ 5 = antiprism M 6
    rw [ring8_5, ap6, polar_neg, cb, sb]
    refine xyz_ext ?_ ?_ rfl <;> ring
  · show ring8 _ _ _ _ _ _ 6 = antiprism M 3
    rw [ring8_6, ap3, polar_eq, c3, s3]
    refine xyz_ext ?_ ?_ rfl <;> ring
  · show ring8 _ _ _ _ _ _ 7 = antiprism M 7
    rw [ring8_7, ap7, polar_neg, cc, sc]
    refine xyz_ext rfl ?_ rfl; ring

theorem shape_antiprism (M : ℝ) : shape (inHalf M 0 0 0) = shape (antiprism M) := by
  let σ : Equiv.Perm (Fin 8) :=
    ⟨![0, 4, 1, 5, 2, 6, 3, 7], ![0, 2, 4, 6, 1, 3, 5, 7], by decide, by decide⟩
  exact shape_of_pts (LinearIsometryEquiv.refl ℝ E) σ (fun i => antiprism_pts M i)

/-! ## 截面上的二阶型 -/

theorem dist_base_lt {p : P4} {ε : ℝ} (h1 : |p.1 - codeQ| < ε) (h2 : |p.2.1| < ε)
    (h3 : |p.2.2.1| < ε) (h4 : |p.2.2.2| < ε) : dist p base < ε := by
  obtain ⟨M, u, v, ψ⟩ := p
  simp only [base, Prod.dist_eq, Real.dist_eq, sub_zero] at *
  exact max_lt h1 (max_lt h2 (max_lt h3 h4))

section slice
variable {f : ℝ → ℝ} {ε : ℝ}

theorem slice_form (hsm : ContDiffOn ℝ 2 (F f) (Metric.ball base ε)) (hε : 0 < ε) (a b c : ℝ) :
    fderiv ℝ (fderiv ℝ (F f)) base ((0 : ℝ), a, b, c) ((0 : ℝ), a, b, c) =
      (a ^ 2 + b ^ 2) * fderiv ℝ (fderiv ℝ (F f)) base wh wh +
        c ^ 2 * fderiv ℝ (fderiv ℝ (F f)) base wψ wψ := by
  have hU := (Metric.isOpen_ball : IsOpen (Metric.ball base ε))
  have hb : base ∈ Metric.ball base ε := Metric.mem_ball_self hε
  set B := fderiv ℝ (fderiv ℝ (F f)) base with hBdef
  have Lh := iter2_line hsm hU (w := wh) hb
  have Lv := iter2_line hsm hU (w := wv) hb
  have hvh : (fun t : ℝ => F f (base + t • wv)) = fun t : ℝ => F f (base + t • wh) := by
    funext t
    simp only [F, base_line, wv, wh]
    simp only [mul_zero, add_zero, mul_one]
    exact energy_shape f (shape_swap codeQ t 0 0)
  rw [hvh, Lh] at Lv
  have c1 : B wv wh + B wh wv = 0 := by
    apply cross_zero hsm hU hb
    intro t
    rw [F_line, F_line]
    simp only [wv, wh, base, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, neg_zero,
      zero_add, mul_zero, mul_one, mul_neg, add_zero]
    have := shape_refl codeQ t t 0
    rw [neg_zero] at this
    exact (energy_shape f this).symm
  have c2 : B wh wψ + B wψ wh = 0 := by
    apply cross_zero hsm hU hb
    intro t
    rw [F_line, F_line]
    simp only [wψ, wh, base, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, neg_zero,
      zero_add, mul_zero, mul_one, mul_neg, add_zero]
    have := shape_neg codeQ t 0 t
    rw [neg_zero] at this
    exact (energy_shape f this).symm
  have c3 : B wv wψ + B wψ wv = 0 := by
    apply cross_zero hsm hU hb
    intro t
    rw [F_line, F_line]
    simp only [wv, wψ, base, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, neg_zero,
      zero_add, mul_zero, mul_one, mul_neg, add_zero]
    have := shape_neg codeQ 0 t t
    rw [neg_zero] at this
    exact (energy_shape f this).symm
  have hdec : ((0 : ℝ), a, b, c) = a • wh + b • wv + c • wψ := by
    simp [wh, wv, wψ]
  rw [hdec]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  rw [← Lv]
  linear_combination (a * b) * c1 + (a * c) * c2 + (b * c) * c3

theorem norm_slice_sq (a b c : ℝ) : ‖((0 : ℝ), a, b, c)‖ ^ 2 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  have hT : ‖((0 : ℝ), a, b, c)‖ ≤ Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := by
    have ha : |a| ≤ Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) :=
      Real.abs_le_sqrt (by nlinarith [sq_nonneg b, sq_nonneg c])
    have hb : |b| ≤ Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) :=
      Real.abs_le_sqrt (by nlinarith [sq_nonneg a, sq_nonneg c])
    have hc : |c| ≤ Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) :=
      Real.abs_le_sqrt (by nlinarith [sq_nonneg a, sq_nonneg b])
    simp only [Prod.norm_def, norm_zero, Real.norm_eq_abs]
    exact max_le (Real.sqrt_nonneg _) (max_le ha (max_le hb hc))
  calc ‖((0 : ℝ), a, b, c)‖ ^ 2 ≤ Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hT 2
    _ = a ^ 2 + b ^ 2 + c ^ 2 := Real.sq_sqrt (by positivity)

/-- 截面上的正定性在编码点附近保持。 -/
theorem slice_posdef (hsm : ContDiffOn ℝ 2 (F f) (Metric.ball base ε)) (hε : 0 < ε)
    (h1 : 0 < fderiv ℝ (fderiv ℝ (F f)) base wh wh)
    (h2 : 0 < fderiv ℝ (fderiv ℝ (F f)) base wψ wψ) :
    ∃ ρ > 0, ρ ≤ ε ∧ ∀ p, dist p base < ρ → ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      0 < fderiv ℝ (fderiv ℝ (F f)) p ((0 : ℝ), a, b, c) ((0 : ℝ), a, b, c) := by
  have hU := (Metric.isOpen_ball : IsOpen (Metric.ball base ε))
  have hb : base ∈ Metric.ball base ε := Metric.mem_ball_self hε
  set B := fderiv ℝ (fderiv ℝ (F f)) base with hBdef
  set m := min (B wh wh) (B wψ wψ) with hm
  have hm0 : 0 < m := lt_min h1 h2
  have hcont : ContinuousOn (fderiv ℝ (fderiv ℝ (F f))) (Metric.ball base ε) :=
    (hsm.fderiv_of_isOpen hU (by norm_num)).continuousOn_fderiv_of_isOpen hU le_rfl
  have hca := (hcont.continuousAt (hU.mem_nhds hb))
  have hball0 : ∀ᶠ y in 𝓝 (fderiv ℝ (fderiv ℝ (F f)) base),
      dist y (fderiv ℝ (fderiv ℝ (F f)) base) < m / 2 :=
    Metric.eventually_nhds_iff.mpr ⟨m / 2, by positivity, fun y hy => hy⟩
  have hev : ∀ᶠ p in 𝓝 base,
      dist (fderiv ℝ (fderiv ℝ (F f)) p) (fderiv ℝ (fderiv ℝ (F f)) base) < m / 2 :=
    hca.eventually hball0
  obtain ⟨ρ1, hρ1, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨min ρ1 ε, lt_min hρ1 hε, min_le_right _ _, fun p hp a b c hne => ?_⟩
  have hp1 : dist p base < ρ1 := lt_of_lt_of_le hp (min_le_left _ _)
  have hdist0 := hball hp1
  have hdist : ‖fderiv ℝ (fderiv ℝ (F f)) p - B‖ < m / 2 := by
    have e := dist_eq_norm (fderiv ℝ (fderiv ℝ (F f)) p) B
    rw [← e]; exact hdist0
  set w : P4 := ((0 : ℝ), a, b, c) with hw
  have hpos : 0 < a ^ 2 + b ^ 2 + c ^ 2 := by
    rcases hne with h | h | h
    · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg b, sq_nonneg c]
    · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg a, sq_nonneg c]
    · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg a, sq_nonneg b]
  have hBw : B w w = (a ^ 2 + b ^ 2) * B wh wh + c ^ 2 * B wψ wψ := slice_form hsm hε a b c
  have hBlow : m * (a ^ 2 + b ^ 2 + c ^ 2) ≤ B w w := by
    rw [hBw]
    have := min_le_left (B wh wh) (B wψ wψ)
    have := min_le_right (B wh wh) (B wψ wψ)
    nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have hdiff : |(fderiv ℝ (fderiv ℝ (F f)) p - B) w w| ≤
      ‖fderiv ℝ (fderiv ℝ (F f)) p - B‖ * ‖w‖ * ‖w‖ := by
    have := ContinuousLinearMap.le_opNorm₂ (fderiv ℝ (fderiv ℝ (F f)) p - B) w w
    rwa [Real.norm_eq_abs] at this
  have hn := norm_slice_sq a b c
  have hsplit : fderiv ℝ (fderiv ℝ (F f)) p w w =
      B w w + (fderiv ℝ (fderiv ℝ (F f)) p - B) w w := by
    simp
  rw [hsplit]
  have h3 : ‖fderiv ℝ (fderiv ℝ (F f)) p - B‖ * ‖w‖ * ‖w‖ ≤ m / 2 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    rw [mul_assoc, ← sq]
    exact mul_le_mul hdist.le hn (sq_nonneg _) (by positivity)
  have := abs_le.mp (hdiff.trans h3)
  nlinarith

/-- 截面中心严格最小。 -/
theorem center_min (hsm : ContDiffOn ℝ 2 (F f) (Metric.ball base ε)) {ρ : ℝ} (hρ : 0 < ρ)
    (hρε : ρ ≤ ε)
    (hpd : ∀ p, dist p base < ρ → ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      0 < fderiv ℝ (fderiv ℝ (F f)) p ((0 : ℝ), a, b, c) ((0 : ℝ), a, b, c))
    {M u v ψ : ℝ} (hM : |M - codeQ| < ρ) (hu : |u| < ρ) (hv : |v| < ρ) (hψ : |ψ| < ρ)
    (hne : u ≠ 0 ∨ v ≠ 0 ∨ ψ ≠ 0) : F f (M, 0, 0, 0) < F f (M, u, v, ψ) := by
  have hU := (Metric.isOpen_ball : IsOpen (Metric.ball base ρ))
  have hsm' := hsm.mono (Metric.ball_subset_ball hρε)
  have hline (t : ℝ) : ((M, 0, 0, 0) : P4) + t • ((0 : ℝ), u, v, ψ) = (M, t * u, t * v, t * ψ) := by
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero, zero_add]
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ((M, 0, 0, 0) : P4) + t • ((0 : ℝ), u, v, ψ) ∈ Metric.ball base ρ := by
    intro t ht
    rw [hline, Metric.mem_ball]
    have h0 := ht.1; have h1 := ht.2
    have b1 : |t * u| < ρ := by
      rw [abs_mul, abs_of_nonneg h0]; nlinarith [abs_nonneg u]
    have b2 : |t * v| < ρ := by
      rw [abs_mul, abs_of_nonneg h0]; nlinarith [abs_nonneg v]
    have b3 : |t * ψ| < ρ := by
      rw [abs_mul, abs_of_nonneg h0]; nlinarith [abs_nonneg ψ]
    exact dist_base_lt hM b1 b2 b3
  have hp0 : ((M, 0, 0, 0) : P4) ∈ Metric.ball base ρ := by
    rw [Metric.mem_ball]
    exact dist_base_lt hM (by simpa using hρ) (by simpa using hρ) (by simpa using hρ)
  have hd : DifferentiableAt ℝ (F f) (M, 0, 0, 0) :=
    (hsm'.contDiffAt (hU.mem_nhds hp0)).differentiableAt (by norm_num)
  have h0 : fderiv ℝ (F f) (M, 0, 0, 0) ((0 : ℝ), u, v, ψ) = 0 := DF_slice_zero hd _ rfl
  have hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < fderiv ℝ (fderiv ℝ (F f))
      (((M, 0, 0, 0) : P4) + t • ((0 : ℝ), u, v, ψ)) ((0 : ℝ), u, v, ψ) ((0 : ℝ), u, v, ψ) :=
    fun t ht => hpd _ (Metric.mem_ball.mp (hseg t ht)) u v ψ hne
  have hmono := strictMono_of_D2 hsm' hU zero_lt_one hseg h0 hpos
  have key := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
  have e0 : ((M, 0, 0, 0) : P4) + (0 : ℝ) • ((0 : ℝ), u, v, ψ) = (M, 0, 0, 0) := by simp
  have e1 : ((M, 0, 0, 0) : P4) + (1 : ℝ) • ((0 : ℝ), u, v, ψ) = (M, u, v, ψ) := by
    rw [hline]; simp
  simp only at key
  rw [e0, e1] at key
  exact key

end slice

end Sphere.Work.M539
