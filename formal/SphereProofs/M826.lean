import SphereTasks.Part8AB

noncomputable section

open scoped BigOperators Topology

namespace Sphere.Proofs

open Sphere Sphere.Tasks

namespace M826Work

private lemma rimRadius_neg (h : ℝ) : rimRadius (-h) = rimRadius h := by
  simp only [rimRadius, neg_sq]

private lemma rimRadius_sq {h : ℝ} (hh : h ^ 2 ≤ 1) : rimRadius h ^ 2 = 1 - h ^ 2 :=
  Real.sq_sqrt (sub_nonneg.mpr hh)

private lemma rimRadius_bracket {h lo hi : ℝ} (hle1 : lo ^ 2 ≤ 1 - h ^ 2)
    (hle2 : 1 - h ^ 2 ≤ hi ^ 2) (hhi : 0 ≤ hi) :
    lo ≤ rimRadius h ∧ rimRadius h ≤ hi := by
  rw [rimRadius]
  exact ⟨Real.le_sqrt_of_sq_le hle1, Real.sqrt_le_iff.mpr ⟨hhi, hle2⟩⟩

private lemma inner_xyz (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    inner ℝ (xyz x₁ y₁ z₁) (xyz x₂ y₂ z₂) = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [xyz, mul_comm]

private lemma fourHeights_eq (h₀ h₁ h₂ h₃ : ℝ) (i : Fin 8) :
    fourHeights h₀ h₁ h₂ h₃ i =
      if i.val = 0 then xyz (rimRadius h₀) 0 h₀
      else if i.val = 1 then xyz (-rimRadius h₀) 0 h₀
      else if i.val = 2 then xyz (rimRadius h₁) 0 h₁
      else if i.val = 3 then xyz (-rimRadius h₁) 0 h₁
      else if i.val = 4 then xyz 0 (rimRadius h₂) h₂
      else if i.val = 5 then xyz 0 (-rimRadius h₂) h₂
      else if i.val = 6 then xyz 0 (rimRadius h₃) h₃
      else xyz 0 (-rimRadius h₃) h₃ := by
  fin_cases i <;> rfl

private lemma energy_signedHeights (f : ℝ → ℝ) {h₀ h₁ h₂ h₃ : ℝ}
    (hh₀ : h₀ ^ 2 ≤ 1) (hh₁ : h₁ ^ 2 ≤ 1) (hh₂ : h₂ ^ 2 ≤ 1) (hh₃ : h₃ ^ 2 ≤ 1) :
    Energy (dot f) (signedHeights h₀ h₁ h₂ h₃) =
      f (2 * h₀ ^ 2 - 1) + f (2 * h₁ ^ 2 - 1) + f (2 * h₂ ^ 2 - 1) + f (2 * h₃ ^ 2 - 1) +
      2 * f (rimRadius h₀ * rimRadius h₁ - h₀ * h₁) +
      2 * f (-(rimRadius h₀ * rimRadius h₁) - h₀ * h₁) +
      2 * f (rimRadius h₂ * rimRadius h₃ - h₂ * h₃) +
      2 * f (-(rimRadius h₂ * rimRadius h₃) - h₂ * h₃) +
      4 * f (h₀ * h₂) + 4 * f (-(h₀ * h₃)) + 4 * f (-(h₁ * h₂)) + 4 * f (h₁ * h₃) := by
  have hr₀ : rimRadius h₀ ^ 2 = 1 - h₀ ^ 2 := rimRadius_sq hh₀
  have hr₁ : rimRadius h₁ ^ 2 = 1 - h₁ ^ 2 := rimRadius_sq hh₁
  have hr₂ : rimRadius h₂ ^ 2 = 1 - h₂ ^ 2 := rimRadius_sq hh₂
  have hr₃ : rimRadius h₃ ^ 2 = 1 - h₃ ^ 2 := rimRadius_sq hh₃
  have h01 : -(rimRadius h₀ * rimRadius h₀) + h₀ * h₀ = 2 * h₀ ^ 2 - 1 := by
    linear_combination -hr₀
  have h23 : -(rimRadius h₁ * rimRadius h₁) + h₁ * h₁ = 2 * h₁ ^ 2 - 1 := by
    linear_combination -hr₁
  have h45 : -(rimRadius h₂ * rimRadius h₂) + h₂ * h₂ = 2 * h₂ ^ 2 - 1 := by
    linear_combination -hr₂
  have h67 : -(rimRadius h₃ * rimRadius h₃) + h₃ * h₃ = 2 * h₃ ^ 2 - 1 := by
    linear_combination -hr₃
  dsimp [Energy, dot, signedHeights]
  simp only [Fin.sum_univ_eight, Finset.sum_filter, Fin.lt_def, Fin.isValue, fourHeights_eq]
  norm_num [inner_xyz, rimRadius_neg]
  rw [h01, h23, h45, h67,
    show rimRadius h₀ * rimRadius h₁ + -(h₀ * h₁) = rimRadius h₀ * rimRadius h₁ - h₀ * h₁ by ring,
    show -(rimRadius h₀ * rimRadius h₁) + -(h₀ * h₁) = -(rimRadius h₀ * rimRadius h₁) - h₀ * h₁ by ring,
    show rimRadius h₂ * rimRadius h₃ + -(h₂ * h₃) = rimRadius h₂ * rimRadius h₃ - h₂ * h₃ by ring,
    show -(rimRadius h₂ * rimRadius h₃) + -(h₂ * h₃) = -(rimRadius h₂ * rimRadius h₃) - h₂ * h₃ by ring]
  ring

private lemma exp_le_pow64 {y : ℝ} (hy : y ≤ 0) :
    Real.exp y ≤ (1 - y / 64)⁻¹ ^ 64 := by
  have h1 : 1 - y / 64 ≤ Real.exp (-y / 64) := by
    have := Real.add_one_le_exp (-y / 64)
    linarith only [this]
  have hpos1 : 0 < 1 - y / 64 := by linarith only [hy]
  have hpow : (1 - y / 64) ^ 64 ≤ (Real.exp (-y / 64)) ^ 64 :=
    pow_le_pow_left₀ hpos1.le h1 64
  have hexp : (Real.exp (-y / 64)) ^ 64 = (Real.exp y)⁻¹ := by
    rw [← Real.exp_nat_mul]
    have hmul : ((64 : ℕ) : ℝ) * (-y / 64) = -y := by norm_num; ring
    rw [hmul, Real.exp_neg]
  rw [hexp] at hpow
  have hle1 : (1 - y / 64) ^ 64 * Real.exp y ≤ 1 := by
    calc (1 - y / 64) ^ 64 * Real.exp y
        ≤ (Real.exp y)⁻¹ * Real.exp y := mul_le_mul_of_nonneg_right hpow (Real.exp_pos y).le
      _ = 1 := inv_mul_cancel₀ (Real.exp_pos y).ne'
  have hinv_pos : 0 ≤ (1 - y / 64)⁻¹ ^ 64 := by positivity
  have hsq_ne : (1 - y / 64) ^ 64 ≠ 0 := pow_ne_zero 64 hpos1.ne'
  calc Real.exp y = (1 - y / 64)⁻¹ ^ 64 * ((1 - y / 64) ^ 64 * Real.exp y) := by
        rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ hsq_ne, one_mul]
    _ ≤ (1 - y / 64)⁻¹ ^ 64 * 1 := mul_le_mul_of_nonneg_left hle1 hinv_pos
    _ = (1 - y / 64)⁻¹ ^ 64 := mul_one _

private lemma pow64_le_exp {y : ℝ} (hy : -64 ≤ y) :
    (1 + y / 64) ^ 64 ≤ Real.exp y := by
  have hpos : 0 ≤ y / 64 + 1 := by linarith only [hy]
  have h1 : y / 64 + 1 ≤ Real.exp (y / 64) := Real.add_one_le_exp (y / 64)
  have hpow := pow_le_pow_left₀ hpos h1 64
  rw [← Real.exp_nat_mul] at hpow
  have hmul : ((64 : ℕ) : ℝ) * (y / 64) = y := by norm_num; ring
  rw [hmul] at hpow
  simpa only [add_comm (1 : ℝ)] using hpow

private lemma pow64_le_of_steps {x a b c d e f g : ℝ} (hx : 0 ≤ x) (h0 : x ≤ a)
    (h1 : a ^ 2 ≤ b) (h2 : b ^ 2 ≤ c) (h3 : c ^ 2 ≤ d) (h4 : d ^ 2 ≤ e)
    (h5 : e ^ 2 ≤ f) (h6 : f ^ 2 ≤ g) : x ^ 64 ≤ g := by
  have x2 : x ^ 2 ≤ b := (pow_le_pow_left₀ hx h0 2).trans h1
  have x4 : x ^ 4 ≤ c := by
    rw [show x ^ 4 = (x ^ 2) ^ 2 by ring]
    exact (pow_le_pow_left₀ (pow_nonneg hx 2) x2 2).trans h2
  have x8 : x ^ 8 ≤ d := by
    rw [show x ^ 8 = (x ^ 4) ^ 2 by ring]
    exact (pow_le_pow_left₀ (pow_nonneg hx 4) x4 2).trans h3
  have x16 : x ^ 16 ≤ e := by
    rw [show x ^ 16 = (x ^ 8) ^ 2 by ring]
    exact (pow_le_pow_left₀ (pow_nonneg hx 8) x8 2).trans h4
  have x32 : x ^ 32 ≤ f := by
    rw [show x ^ 32 = (x ^ 16) ^ 2 by ring]
    exact (pow_le_pow_left₀ (pow_nonneg hx 16) x16 2).trans h5
  rw [show x ^ 64 = (x ^ 32) ^ 2 by ring]
  exact (pow_le_pow_left₀ (pow_nonneg hx 32) x32 2).trans h6

private lemma steps_le_pow64 {x a b c d e f g : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (h0 : a ≤ x) (h1 : b ≤ a ^ 2) (h2 : c ≤ b ^ 2) (h3 : d ≤ c ^ 2)
    (h4 : e ≤ d ^ 2) (h5 : f ≤ e ^ 2) (h6 : g ≤ f ^ 2) : g ≤ x ^ 64 := by
  have x2 : b ≤ x ^ 2 := h1.trans (pow_le_pow_left₀ ha h0 2)
  have x4 : c ≤ x ^ 4 := by
    rw [show x ^ 4 = (x ^ 2) ^ 2 by ring]
    exact h2.trans (pow_le_pow_left₀ hb x2 2)
  have x8 : d ≤ x ^ 8 := by
    rw [show x ^ 8 = (x ^ 4) ^ 2 by ring]
    exact h3.trans (pow_le_pow_left₀ hc x4 2)
  have x16 : e ≤ x ^ 16 := by
    rw [show x ^ 16 = (x ^ 8) ^ 2 by ring]
    exact h4.trans (pow_le_pow_left₀ hd x8 2)
  have x32 : f ≤ x ^ 32 := by
    rw [show x ^ 32 = (x ^ 16) ^ 2 by ring]
    exact h5.trans (pow_le_pow_left₀ he x16 2)
  rw [show x ^ 64 = (x ^ 32) ^ 2 by ring]
  exact h6.trans (pow_le_pow_left₀ hf x32 2)

private lemma tiny_exp_bound {t : ℝ} (ht : t ≤ 26 / 100) :
    Real.exp (300 * (t - 1 / 3)) ≤ (1 / 10000000 : ℝ) := by
  have hy : 300 * (t - 1 / 3) ≤ -22 := by linarith only [ht]
  have h1 : Real.exp (300 * (t - 1 / 3)) ≤ Real.exp (-22) := Real.exp_le_exp.mpr hy
  have h2 : Real.exp (-22 : ℝ) ≤ (1 - (-22 : ℝ) / 64)⁻¹ ^ 64 := exp_le_pow64 (by norm_num)
  have h3 : (1 - (-22 : ℝ) / 64)⁻¹ ≤ 3 / 4 := by norm_num
  have h4 : (1 - (-22 : ℝ) / 64)⁻¹ ^ 64 ≤ (3 / 4 : ℝ) ^ 64 :=
    pow_le_pow_left₀ (by norm_num) h3 64
  have h5 : (3 / 4 : ℝ) ^ 64 ≤ 1 / 10000000 :=
    pow64_le_of_steps (a := 3 / 4) (b := 9 / 16) (c := 31641 / 100000) (d := 2503 / 25000)
      (e := 1003 / 100000) (f := 11 / 100000) (by norm_num) (le_refl _) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h1.trans (h2.trans (h4.trans h5))

private lemma e02_pow64_lb : (59 / 1250 : ℝ) ≤ (1 + (-297 / 100 : ℝ) / 64) ^ 64 :=
  steps_le_pow64 (a := 1907 / 2000) (b := 9091 / 10000) (c := 1033 / 1250)
    (d := 6829 / 10000) (e := 4663 / 10000) (f := 1087 / 5000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

private lemma e46_pow64_lb : (133 / 5000 : ℝ) ≤ (1 + (-352 / 100 : ℝ) / 64) ^ 64 :=
  steps_le_pow64 (a := 189 / 200) (b := 893 / 1000) (c := 3987 / 5000)
    (d := 3179 / 5000) (e := 2021 / 5000) (f := 1633 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

private lemma e04_pow64_ub : (9023 / 10000 : ℝ) ^ 64 ≤ 7 / 5000 :=
  pow64_le_of_steps (a := 9023 / 10000) (b := 4071 / 5000) (c := 663 / 1000)
    (d := 1099 / 2500) (e := 1933 / 10000) (f := 187 / 5000)
    (by norm_num) (le_refl _) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private lemma tiny_term_le {t td : ℝ} (ht : t ≤ 26 / 100) (htd : td ≤ 1) :
    Real.exp (300 * (t - 1 / 3)) * td ≤ (1 / 10000000 : ℝ) := by
  have he_pos : 0 < Real.exp (300 * (t - 1 / 3)) := Real.exp_pos _
  have he_le : Real.exp (300 * (t - 1 / 3)) ≤ 1 / 10000000 := tiny_exp_bound ht
  nlinarith only [he_pos, he_le, htd]

private lemma hasDerivAt_rimRadius {h : ℝ → ℝ} {hval h' : ℝ}
    (hh : HasDerivAt h h' 1) (h1 : h 1 = hval) (hpos : 0 < 1 - hval ^ 2) :
    HasDerivAt (fun r => rimRadius (h r)) (-(hval * h') / rimRadius hval) 1 := by
  have hsq_d : HasDerivAt (fun r => h r ^ 2) (2 * hval * h') 1 := by
    have hm := hh.mul hh
    convert hm using 1
    · funext r; dsimp [Pi.mul_apply]; ring
    · rw [h1]; ring
  have hsub : HasDerivAt (fun r => 1 - h r ^ 2) (-(2 * hval * h')) 1 := hsq_d.const_sub 1
  set g : ℝ → ℝ := fun r => 1 - h r ^ 2
  set g' : ℝ := -(2 * hval * h')
  have hg1 : g 1 = 1 - hval ^ 2 := by dsimp [g]; rw [h1]
  have hsqrt_pos : 0 < Real.sqrt (g 1) := Real.sqrt_pos.mpr (by rw [hg1]; exact hpos)
  set S : ℝ → ℝ := fun r => Real.sqrt (g r) + Real.sqrt (g 1)
  have hS1 : S 1 = 2 * Real.sqrt (g 1) := by dsimp [S]; ring
  have hS1_ne : S 1 ≠ 0 := by rw [hS1]; positivity
  have hcont_g : ContinuousAt g 1 := hsub.continuousAt
  have hcont_S : ContinuousAt S 1 :=
    (Real.continuous_sqrt.continuousAt.comp hcont_g).add continuousAt_const
  have hcont_invS : ContinuousAt (fun r => (S r)⁻¹) 1 := hcont_S.inv₀ hS1_ne
  have hg_pos : ∀ᶠ r in 𝓝 (1 : ℝ), 0 < g r :=
    hcont_g.eventually (Ioi_mem_nhds (by rw [hg1]; exact hpos))
  have hten_g : Filter.Tendsto (fun r => ‖r - 1‖⁻¹ * ‖g r - g 1 - (r - 1) * g'‖) (𝓝 1) (𝓝 0) :=
    hasDerivAt_iff_tendsto.mp hsub
  have hten_rem : Filter.Tendsto
      (fun r => (S r)⁻¹ * (‖r - 1‖⁻¹ * ‖g r - g 1 - (r - 1) * g'‖) +
        |g'| * |(S r)⁻¹ - (S 1)⁻¹|) (𝓝 1) (𝓝 0) := by
    have hlim1 : Filter.Tendsto
        (fun r => (S r)⁻¹ * (‖r - 1‖⁻¹ * ‖g r - g 1 - (r - 1) * g'‖)) (𝓝 1) (𝓝 ((S 1)⁻¹ * 0)) :=
      hcont_invS.tendsto.mul hten_g
    have hlim2 : Filter.Tendsto (fun r => |g'| * |(S r)⁻¹ - (S 1)⁻¹|) (𝓝 1)
        (𝓝 (|g'| * |(S 1)⁻¹ - (S 1)⁻¹|)) :=
      tendsto_const_nhds.mul ((hcont_invS.tendsto.sub tendsto_const_nhds).abs)
    simpa only [mul_zero, sub_self, abs_zero, add_zero] using hlim1.add hlim2
  have hle_ev :
      ∀ᶠ r in 𝓝 (1 : ℝ),
        ‖r - 1‖⁻¹ * ‖Real.sqrt (g r) - Real.sqrt (g 1) - (r - 1) * (g' / S 1)‖ ≤
          (S r)⁻¹ * (‖r - 1‖⁻¹ * ‖g r - g 1 - (r - 1) * g'‖) + |g'| * |(S r)⁻¹ - (S 1)⁻¹| := by
    refine hg_pos.mono fun r hr => ?_
    have hSr_pos : 0 < S r := add_pos (Real.sqrt_pos.mpr hr) hsqrt_pos
    have hdiff_sq : (Real.sqrt (g r) - Real.sqrt (g 1)) * S r = g r - g 1 := by
      dsimp [S]
      calc (Real.sqrt (g r) - Real.sqrt (g 1)) * (Real.sqrt (g r) + Real.sqrt (g 1))
          = Real.sqrt (g r) ^ 2 - Real.sqrt (g 1) ^ 2 := by ring
        _ = g r - g 1 := by rw [Real.sq_sqrt hr.le, Real.sq_sqrt (by rw [hg1]; exact hpos.le)]
    have hsplit : Real.sqrt (g r) - Real.sqrt (g 1) - (r - 1) * (g' / S 1) =
        (S r)⁻¹ * (g r - g 1 - (r - 1) * g') + (r - 1) * (g' * ((S r)⁻¹ - (S 1)⁻¹)) := by
      have hdiv : Real.sqrt (g r) - Real.sqrt (g 1) = (S r)⁻¹ * (g r - g 1) := by
        calc Real.sqrt (g r) - Real.sqrt (g 1)
            = (Real.sqrt (g r) - Real.sqrt (g 1)) * (S r * (S r)⁻¹) := by
                rw [mul_inv_cancel₀ hSr_pos.ne', mul_one]
          _ = (S r)⁻¹ * ((Real.sqrt (g r) - Real.sqrt (g 1)) * S r) := by ring
          _ = (S r)⁻¹ * (g r - g 1) := by rw [hdiff_sq]
      rw [hdiv]
      ring
    rw [hsplit]
    have htri : ‖(S r)⁻¹ * (g r - g 1 - (r - 1) * g') + (r - 1) * (g' * ((S r)⁻¹ - (S 1)⁻¹))‖ ≤
        (S r)⁻¹ * ‖g r - g 1 - (r - 1) * g'‖ + ‖r - 1‖ * (|g'| * |(S r)⁻¹ - (S 1)⁻¹|) := by
      calc ‖(S r)⁻¹ * (g r - g 1 - (r - 1) * g') + (r - 1) * (g' * ((S r)⁻¹ - (S 1)⁻¹))‖
          ≤ ‖(S r)⁻¹ * (g r - g 1 - (r - 1) * g')‖ + ‖(r - 1) * (g' * ((S r)⁻¹ - (S 1)⁻¹))‖ :=
              norm_add_le _ _
        _ = (S r)⁻¹ * ‖g r - g 1 - (r - 1) * g'‖ + ‖r - 1‖ * (|g'| * |(S r)⁻¹ - (S 1)⁻¹|) := by
              simp only [norm_mul, Real.norm_eq_abs]
              rw [abs_of_pos (inv_pos.mpr hSr_pos)]
    have hmul_inv := mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (norm_nonneg (r - 1)))
    have hcancel : ‖r - 1‖⁻¹ * (‖r - 1‖ * (|g'| * |(S r)⁻¹ - (S 1)⁻¹|)) ≤ |g'| * |(S r)⁻¹ - (S 1)⁻¹| := by
      by_cases h0 : ‖r - 1‖ = 0
      · rw [h0, inv_zero, zero_mul]
        positivity
      · rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]
    calc ‖r - 1‖⁻¹ * ‖(S r)⁻¹ * (g r - g 1 - (r - 1) * g') + (r - 1) * (g' * ((S r)⁻¹ - (S 1)⁻¹))‖
        ≤ ‖r - 1‖⁻¹ * ((S r)⁻¹ * ‖g r - g 1 - (r - 1) * g'‖ +
            ‖r - 1‖ * (|g'| * |(S r)⁻¹ - (S 1)⁻¹|)) := hmul_inv
      _ = (S r)⁻¹ * (‖r - 1‖⁻¹ * ‖g r - g 1 - (r - 1) * g'‖) +
            ‖r - 1‖⁻¹ * (‖r - 1‖ * (|g'| * |(S r)⁻¹ - (S 1)⁻¹|)) := by ring
      _ ≤ (S r)⁻¹ * (‖r - 1‖⁻¹ * ‖g r - g 1 - (r - 1) * g'‖) + |g'| * |(S r)⁻¹ - (S 1)⁻¹| := by
            linarith only [hcancel]
  have hderiv_raw : HasDerivAt (fun r => Real.sqrt (g r)) (g' / S 1) 1 := by
    rw [hasDerivAt_iff_tendsto]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hten_rem
      (Filter.Eventually.of_forall fun r => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
      hle_ev
  have hfun : (fun r => rimRadius (h r)) = (fun r => Real.sqrt (g r)) := rfl
  rw [hfun]
  convert hderiv_raw using 1
  rw [hS1, hg1]
  dsimp [g', rimRadius]
  have hne : Real.sqrt (1 - hval ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hne]

private lemma final_sum_lt (x01 x23 x45 x67 x02 x03 x46 x47 x04 x06 x24 x26 : ℝ)
    (h01 : x01 ≤ 1 / 10000000) (h23 : x23 ≤ 1 / 10000000) (h45 : x45 ≤ 1 / 10000000)
    (h67 : x67 ≤ 1 / 10000000) (h02 : x02 ≤ (59 / 1250 : ℝ) * (-123 / 100000))
    (h03 : x03 ≤ 1 / 10000000) (h46 : x46 ≤ (133 / 5000 : ℝ) * (-289 / 100000))
    (h47 : x47 ≤ 1 / 10000000) (h04 : x04 ≤ (7 / 5000 : ℝ) * (38 / 1000))
    (h06 : x06 ≤ 1 / 10000000) (h24 : x24 ≤ 1 / 10000000) (h26 : x26 ≤ 1 / 10000000) :
    x01 + x23 + x45 + x67 + 2 * x02 + 2 * x03 + 2 * x46 + 2 * x47 +
      4 * x04 + 4 * x06 + 4 * x24 + 4 * x26 < -1 / 100000 := by
  linarith only [h01, h23, h45, h67, h02, h03, h46, h47, h04, h06, h24, h26]

private lemma hasDerivAt_f {t : ℝ → ℝ} {tval t' : ℝ}
    (ht : HasDerivAt t t' 1) (h1 : t 1 = tval) :
    HasDerivAt (fun r => Real.exp (300 * (t r - 1 / 3)) / 300)
      (Real.exp (300 * (tval - 1 / 3)) * t') 1 := by
  have hexp : HasDerivAt (fun r => Real.exp (300 * (t r - 1 / 3)))
      (Real.exp (300 * (tval - 1 / 3)) * (300 * t')) 1 := by
    have := HasDerivAt.exp ((ht.sub_const (1 / 3)).const_mul 300)
    rwa [h1] at this
  have hdiv := hexp.div_const (300 : ℝ)
  convert hdiv using 1
  ring

private lemma m826_maxLt
    {a b c d : ℝ} (ha : a = 9509 / 12000) (hb : b = 1283 / 4000)
    (hc : c = 783 / 2000) (hd : d = 2981 / 4000) :
    MaxLt (movingFour ((a + d) / 2) ((b + c) / 2) (1 * (a - d) / 2) (1 * (b - c) / 2)) (324 / 1000) := by
  have hra : 6099 / 10000 ≤ rimRadius a ∧ rimRadius a ≤ 6100 / 10000 :=
    rimRadius_bracket (by rw [ha]; norm_num) (by rw [ha]; norm_num) (by norm_num)
  have hrb : 9471 / 10000 ≤ rimRadius b ∧ rimRadius b ≤ 9472 / 10000 :=
    rimRadius_bracket (by rw [hb]; norm_num) (by rw [hb]; norm_num) (by norm_num)
  have hrc : 9201 / 10000 ≤ rimRadius c ∧ rimRadius c ≤ 9202 / 10000 :=
    rimRadius_bracket (by rw [hc]; norm_num) (by rw [hc]; norm_num) (by norm_num)
  have hrd : 6667 / 10000 ≤ rimRadius d ∧ rimRadius d ≤ 6668 / 10000 :=
    rimRadius_bracket (by rw [hd]; norm_num) (by rw [hd]; norm_num) (by norm_num)
  have hsq_a : rimRadius a ^ 2 = 1 - a ^ 2 := rimRadius_sq (by rw [ha]; norm_num)
  have hsq_b : rimRadius b ^ 2 = 1 - b ^ 2 := rimRadius_sq (by rw [hb]; norm_num)
  have hsq_c : rimRadius c ^ 2 = 1 - c ^ 2 := rimRadius_sq (by rw [hc]; norm_num)
  have hsq_d : rimRadius d ^ 2 = 1 - d ^ 2 := rimRadius_sq (by rw [hd]; norm_num)
  intro i j hij
  have hX1 : movingFour ((a + d) / 2) ((b + c) / 2) (1 * (a - d) / 2) (1 * (b - c) / 2) =
      signedHeights a b c d := by
    dsimp [movingFour]
    rw [show (a + d) / 2 + 1 * (a - d) / 2 = a by ring,
      show (b + c) / 2 + 1 * (b - c) / 2 = b by ring,
      show (b + c) / 2 - 1 * (b - c) / 2 = c by ring,
      show (a + d) / 2 - 1 * (a - d) / 2 = d by ring]
  rw [hX1]
  have h01 : -(rimRadius a * rimRadius a) + a * a < 324 / 1000 := by
    have : -(rimRadius a * rimRadius a) + a * a = 2 * a ^ 2 - 1 := by linear_combination -hsq_a
    rw [this, ha]; norm_num
  have h23 : -(rimRadius b * rimRadius b) + b * b < 324 / 1000 := by
    have : -(rimRadius b * rimRadius b) + b * b = 2 * b ^ 2 - 1 := by linear_combination -hsq_b
    rw [this, hb]; norm_num
  have h45 : -(rimRadius c * rimRadius c) + c * c < 324 / 1000 := by
    have : -(rimRadius c * rimRadius c) + c * c = 2 * c ^ 2 - 1 := by linear_combination -hsq_c
    rw [this, hc]; norm_num
  have h67 : -(rimRadius d * rimRadius d) + d * d < 324 / 1000 := by
    have : -(rimRadius d * rimRadius d) + d * d = 2 * d ^ 2 - 1 := by linear_combination -hsq_d
    rw [this, hd]; norm_num
  have h02 : rimRadius a * rimRadius b - a * b < 324 / 1000 := by
    nlinarith only [hra.1, hra.2, hrb.1, hrb.2, show a * b = 9509 * 1283 / (12000 * 4000) by rw [ha, hb]; norm_num]
  have h03 : -(rimRadius a * rimRadius b) - a * b < 324 / 1000 := by
    nlinarith only [hra.1, hrb.1, show a * b = 9509 * 1283 / (12000 * 4000) by rw [ha, hb]; norm_num]
  have h46 : rimRadius c * rimRadius d - c * d < 324 / 1000 := by
    nlinarith only [hrc.1, hrc.2, hrd.1, hrd.2, show c * d = 783 * 2981 / (2000 * 4000) by rw [hc, hd]; norm_num]
  have h47 : -(rimRadius c * rimRadius d) - c * d < 324 / 1000 := by
    nlinarith only [hrc.1, hrd.1, show c * d = 783 * 2981 / (2000 * 4000) by rw [hc, hd]; norm_num]
  have h04 : a * c < 324 / 1000 := by rw [ha, hc]; norm_num
  have h06 : -(a * d) < 324 / 1000 := by rw [ha, hd]; norm_num
  have h24 : -(b * c) < 324 / 1000 := by rw [hb, hc]; norm_num
  have h26 : b * d < 324 / 1000 := by rw [hb, hd]; norm_num
  fin_cases i <;> fin_cases j <;>
    (first
      | exact absurd hij (by decide)
      | (dsimp [signedHeights, fourHeights]; rw [inner_xyz];
         simp only [rimRadius_neg, mul_zero, add_zero, zero_add, zero_mul, neg_mul, mul_neg, neg_neg];
         linarith only [h01, h23, h45, h67, h02, h03, h46, h47, h04, h06, h24, h26]))

private lemma m826_rhs_neg
    {a b c d da db dc dd r₀' r₁' r₂' r₃' : ℝ}
    (ha : a = 9509 / 12000) (hb : b = 1283 / 4000)
    (hc : c = 783 / 2000) (hd : d = 2981 / 4000)
    (hda : da = (a - d) / 2) (hdb : db = (b - c) / 2)
    (hdc : dc = -(b - c) / 2) (hdd : dd = -(a - d) / 2)
    (hr0 : r₀' = -(a * da) / rimRadius a) (hr1 : r₁' = -(b * db) / rimRadius b)
    (hr2 : r₂' = -(c * dc) / rimRadius c) (hr3 : r₃' = -(d * dd) / rimRadius d) :
    Real.exp (300 * (2 * a ^ 2 - 1 - 1 / 3)) * (2 * (2 * a * da)) +
      Real.exp (300 * (2 * b ^ 2 - 1 - 1 / 3)) * (2 * (2 * b * db)) +
      Real.exp (300 * (2 * c ^ 2 - 1 - 1 / 3)) * (2 * (2 * c * dc)) +
      Real.exp (300 * (2 * d ^ 2 - 1 - 1 / 3)) * (2 * (2 * d * dd)) +
      2 * (Real.exp (300 * (rimRadius a * rimRadius b - a * b - 1 / 3)) *
        (r₀' * rimRadius b + rimRadius a * r₁' - (da * b + a * db))) +
      2 * (Real.exp (300 * (-(rimRadius a * rimRadius b) - a * b - 1 / 3)) *
        (-(r₀' * rimRadius b + rimRadius a * r₁') - (da * b + a * db))) +
      2 * (Real.exp (300 * (rimRadius c * rimRadius d - c * d - 1 / 3)) *
        (r₂' * rimRadius d + rimRadius c * r₃' - (dc * d + c * dd))) +
      2 * (Real.exp (300 * (-(rimRadius c * rimRadius d) - c * d - 1 / 3)) *
        (-(r₂' * rimRadius d + rimRadius c * r₃') - (dc * d + c * dd))) +
      4 * (Real.exp (300 * (a * c - 1 / 3)) * (da * c + a * dc)) +
      4 * (Real.exp (300 * (-(a * d) - 1 / 3)) * -(da * d + a * dd)) +
      4 * (Real.exp (300 * (-(b * c) - 1 / 3)) * -(db * c + b * dc)) +
      4 * (Real.exp (300 * (b * d - 1 / 3)) * (db * d + b * dd)) < -1 / 100000 := by
  have hra : 6099 / 10000 ≤ rimRadius a ∧ rimRadius a ≤ 6100 / 10000 :=
    rimRadius_bracket (by rw [ha]; norm_num) (by rw [ha]; norm_num) (by norm_num)
  have hrb : 9471 / 10000 ≤ rimRadius b ∧ rimRadius b ≤ 9472 / 10000 :=
    rimRadius_bracket (by rw [hb]; norm_num) (by rw [hb]; norm_num) (by norm_num)
  have hrc : 9201 / 10000 ≤ rimRadius c ∧ rimRadius c ≤ 9202 / 10000 :=
    rimRadius_bracket (by rw [hc]; norm_num) (by rw [hc]; norm_num) (by norm_num)
  have hrd : 6667 / 10000 ≤ rimRadius d ∧ rimRadius d ≤ 6668 / 10000 :=
    rimRadius_bracket (by rw [hd]; norm_num) (by rw [hd]; norm_num) (by norm_num)
  have h01' : 2 * (2 * a * da) ≤ 1 := by rw [hda, ha, hd]; norm_num
  have h23' : 2 * (2 * b * db) ≤ 1 := by rw [hdb, hb, hc]; norm_num
  have h45' : 2 * (2 * c * dc) ≤ 1 := by rw [hdc, hb, hc]; norm_num
  have h67' : 2 * (2 * d * dd) ≤ 1 := by rw [hdd, ha, hd]; norm_num
  have hr0'_bd : |r₀'| ≤ 1 / 10 := by
    have hnum : |-(a * da)| ≤ 1 / 40 := by rw [hda, ha, hd]; norm_num
    have hrpos : 0 < rimRadius a := by linarith only [hra.1]
    rw [hr0, abs_div, abs_of_pos hrpos]
    have hd1 := div_le_div_of_nonneg_right hnum hrpos.le
    have hd2 : (1 / 40 : ℝ) / rimRadius a ≤ 1 / 10 := (div_le_iff₀ hrpos).mpr (by linarith only [hra.1])
    exact hd1.trans hd2
  have hr1'_bd : |r₁'| ≤ 1 / 10 := by
    have hnum : |-(b * db)| ≤ 1 / 40 := by rw [hdb, hb, hc]; norm_num
    have hrpos : 0 < rimRadius b := by linarith only [hrb.1]
    rw [hr1, abs_div, abs_of_pos hrpos]
    have hd1 := div_le_div_of_nonneg_right hnum hrpos.le
    have hd2 : (1 / 40 : ℝ) / rimRadius b ≤ 1 / 10 := (div_le_iff₀ hrpos).mpr (by linarith only [hrb.1])
    exact hd1.trans hd2
  have hr2'_bd : |r₂'| ≤ 1 / 10 := by
    have hnum : |-(c * dc)| ≤ 1 / 40 := by rw [hdc, hb, hc]; norm_num
    have hrpos : 0 < rimRadius c := by linarith only [hrc.1]
    rw [hr2, abs_div, abs_of_pos hrpos]
    have hd1 := div_le_div_of_nonneg_right hnum hrpos.le
    have hd2 : (1 / 40 : ℝ) / rimRadius c ≤ 1 / 10 := (div_le_iff₀ hrpos).mpr (by linarith only [hrc.1])
    exact hd1.trans hd2
  have hr3'_bd : |r₃'| ≤ 1 / 10 := by
    have hnum : |-(d * dd)| ≤ 1 / 40 := by rw [hdd, ha, hd]; norm_num
    have hrpos : 0 < rimRadius d := by linarith only [hrd.1]
    rw [hr3, abs_div, abs_of_pos hrpos]
    have hd1 := div_le_div_of_nonneg_right hnum hrpos.le
    have hd2 : (1 / 40 : ℝ) / rimRadius d ≤ 1 / 10 := (div_le_iff₀ hrpos).mpr (by linarith only [hrd.1])
    exact hd1.trans hd2
  have hb03' : -(r₀' * rimRadius b + rimRadius a * r₁') - (da * b + a * db) ≤ 1 := by
    have h_0 := abs_le.mp hr0'_bd
    have h_1 := abs_le.mp hr1'_bd
    have hp0 : -(r₀' * rimRadius b) ≤ 1 / 10 := by nlinarith only [h_0.1, h_0.2, hrb.1, hrb.2]
    have hp1 : -(rimRadius a * r₁') ≤ 1 / 10 := by nlinarith only [h_1.1, h_1.2, hra.1, hra.2]
    have hlin : -(da * b + a * db) ≤ 1 / 10 := by rw [hda, hdb, ha, hb, hc, hd]; norm_num
    linarith only [hp0, hp1, hlin]
  have hb47' : -(r₂' * rimRadius d + rimRadius c * r₃') - (dc * d + c * dd) ≤ 1 := by
    have h_2 := abs_le.mp hr2'_bd
    have h_3 := abs_le.mp hr3'_bd
    have hp2 : -(r₂' * rimRadius d) ≤ 1 / 10 := by nlinarith only [h_2.1, h_2.2, hrd.1, hrd.2]
    have hp3 : -(rimRadius c * r₃') ≤ 1 / 10 := by nlinarith only [h_3.1, h_3.2, hrc.1, hrc.2]
    have hlin : -(dc * d + c * dd) ≤ 1 / 10 := by rw [hdc, hdd, ha, hb, hc, hd]; norm_num
    linarith only [hp2, hp3, hlin]
  have hb06' : -(da * d + a * dd) ≤ 1 := by rw [hda, hdd, ha, hd]; norm_num
  have hb24' : -(db * c + b * dc) ≤ 1 := by rw [hdb, hdc, hb, hc]; norm_num
  have hb26' : db * d + b * dd ≤ 1 := by rw [hdb, hdd, ha, hb, hc, hd]; norm_num
  have ht01 := tiny_term_le (t := 2 * a ^ 2 - 1) (by rw [ha]; norm_num) h01'
  have ht23 := tiny_term_le (t := 2 * b ^ 2 - 1) (by rw [hb]; norm_num) h23'
  have ht45 := tiny_term_le (t := 2 * c ^ 2 - 1) (by rw [hc]; norm_num) h45'
  have ht67 := tiny_term_le (t := 2 * d ^ 2 - 1) (by rw [hd]; norm_num) h67'
  have ht03 := tiny_term_le (t := -(rimRadius a * rimRadius b) - a * b)
    (by nlinarith only [hra.1, hrb.1, show -(a * b) ≤ 0 by rw [ha, hb]; norm_num]) hb03'
  have ht47 := tiny_term_le (t := -(rimRadius c * rimRadius d) - c * d)
    (by nlinarith only [hrc.1, hrd.1, show -(c * d) ≤ 0 by rw [hc, hd]; norm_num]) hb47'
  have ht06 := tiny_term_le (t := -(a * d)) (by rw [ha, hd]; norm_num) hb06'
  have ht24 := tiny_term_le (t := -(b * c)) (by rw [hb, hc]; norm_num) hb24'
  have ht26 := tiny_term_le (t := b * d) (by rw [hb, hd]; norm_num) hb26'
  have hr0'_ub : r₀' ≤ -(a * da) / (6100 / 10000) := by
    rw [hr0]
    have h1 := div_le_div_of_nonneg_left (by rw [hda, ha, hd]; norm_num : (0 : ℝ) ≤ a * da)
      (by linarith only [hra.1]) hra.2
    simpa only [neg_div] using neg_le_neg h1
  have hr1'_ub : r₁' ≤ -(b * db) / (9471 / 10000) := by
    rw [hr1]
    exact div_le_div_of_nonneg_left (by rw [hdb, hb, hc]; norm_num) (by norm_num) hrb.1
  have ht02'_ub : r₀' * rimRadius b + rimRadius a * r₁' - (da * b + a * db) ≤ -123 / 100000 := by
    have hp1 : r₀' * rimRadius b ≤ (-(a * da) / (6100 / 10000)) * (9471 / 10000) := by
      calc r₀' * rimRadius b ≤ (-(a * da) / (6100 / 10000)) * rimRadius b :=
            mul_le_mul_of_nonneg_right hr0'_ub (by linarith only [hrb.1])
        _ ≤ (-(a * da) / (6100 / 10000)) * (9471 / 10000) :=
            mul_le_mul_of_nonpos_left hrb.1 (by rw [hda, ha, hd]; norm_num)
    have hp2 : rimRadius a * r₁' ≤ (6100 / 10000) * (-(b * db) / (9471 / 10000)) := by
      have hpos : 0 ≤ r₁' := by rw [hr1]; exact div_nonneg (by rw [hdb, hb, hc]; norm_num) (by linarith only [hrb.1])
      calc rimRadius a * r₁' ≤ (6100 / 10000) * r₁' := mul_le_mul_of_nonneg_right hra.2 hpos
        _ ≤ (6100 / 10000) * (-(b * db) / (9471 / 10000)) := mul_le_mul_of_nonneg_left hr1'_ub (by norm_num)
    linarith only [hp1, hp2,
      (by rw [hda, hdb, ha, hb, hc, hd]; norm_num :
        (-(a * da) / (6100 / 10000)) * (9471 / 10000) + (6100 / 10000) * (-(b * db) / (9471 / 10000)) - (da * b + a * db) ≤ -123 / 100000)]
  have hr2'_ub : r₂' ≤ -(c * dc) / (9202 / 10000) := by
    rw [hr2]
    have h1 := div_le_div_of_nonneg_left (by rw [hdc, hb, hc]; norm_num : (0 : ℝ) ≤ c * dc)
      (by linarith only [hrc.1]) hrc.2
    simpa only [neg_div] using neg_le_neg h1
  have hr3'_ub : r₃' ≤ -(d * dd) / (6667 / 10000) := by
    rw [hr3]
    exact div_le_div_of_nonneg_left (by rw [hdd, ha, hd]; norm_num) (by norm_num) hrd.1
  have ht46'_ub : r₂' * rimRadius d + rimRadius c * r₃' - (dc * d + c * dd) ≤ -289 / 100000 := by
    have hp1 : r₂' * rimRadius d ≤ (-(c * dc) / (9202 / 10000)) * (6667 / 10000) := by
      calc r₂' * rimRadius d ≤ (-(c * dc) / (9202 / 10000)) * rimRadius d :=
            mul_le_mul_of_nonneg_right hr2'_ub (by linarith only [hrd.1])
        _ ≤ (-(c * dc) / (9202 / 10000)) * (6667 / 10000) :=
            mul_le_mul_of_nonpos_left hrd.1 (by rw [hdc, hb, hc]; norm_num)
    have hp2 : rimRadius c * r₃' ≤ (9202 / 10000) * (-(d * dd) / (6667 / 10000)) := by
      have hpos : 0 ≤ r₃' := by rw [hr3]; exact div_nonneg (by rw [hdd, ha, hd]; norm_num) (by linarith only [hrd.1])
      calc rimRadius c * r₃' ≤ (9202 / 10000) * r₃' := mul_le_mul_of_nonneg_right hrc.2 hpos
        _ ≤ (9202 / 10000) * (-(d * dd) / (6667 / 10000)) := mul_le_mul_of_nonneg_left hr3'_ub (by norm_num)
    linarith only [hp1, hp2,
      (by rw [hdc, hdd, ha, hb, hc, hd]; norm_num :
        (-(c * dc) / (9202 / 10000)) * (6667 / 10000) + (9202 / 10000) * (-(d * dd) / (6667 / 10000)) - (dc * d + c * dd) ≤ -289 / 100000)]
  have he02_lb : (59 / 1250 : ℝ) ≤ Real.exp (300 * (rimRadius a * rimRadius b - a * b - 1 / 3)) := by
    have hy : (-297 / 100 : ℝ) ≤ 300 * (rimRadius a * rimRadius b - a * b - 1 / 3) := by
      nlinarith only [hra.1, hrb.1, show a * b = 9509 * 1283 / (12000 * 4000) by rw [ha, hb]; norm_num]
    exact e02_pow64_lb.trans ((pow64_le_exp (by norm_num)).trans (Real.exp_le_exp.mpr hy))
  have he46_lb : (133 / 5000 : ℝ) ≤ Real.exp (300 * (rimRadius c * rimRadius d - c * d - 1 / 3)) := by
    have hy : (-352 / 100 : ℝ) ≤ 300 * (rimRadius c * rimRadius d - c * d - 1 / 3) := by
      nlinarith only [hrc.1, hrd.1, show c * d = 783 * 2981 / (2000 * 4000) by rw [hc, hd]; norm_num]
    exact e46_pow64_lb.trans ((pow64_le_exp (by norm_num)).trans (Real.exp_le_exp.mpr hy))
  have he04_ub : Real.exp (300 * (a * c - 1 / 3)) ≤ 7 / 5000 := by
    have hy : 300 * (a * c - 1 / 3) ≤ -693 / 100 := by rw [ha, hc]; norm_num
    have h1 : Real.exp (300 * (a * c - 1 / 3)) ≤ Real.exp (-693 / 100) := Real.exp_le_exp.mpr hy
    have h2 : Real.exp (-693 / 100 : ℝ) ≤ (1 - (-693 / 100 : ℝ) / 64)⁻¹ ^ 64 := exp_le_pow64 (by norm_num)
    have h3 : (1 - (-693 / 100 : ℝ) / 64)⁻¹ ≤ 9023 / 10000 := by norm_num
    have h4 : (1 - (-693 / 100 : ℝ) / 64)⁻¹ ^ 64 ≤ (9023 / 10000 : ℝ) ^ 64 :=
      pow_le_pow_left₀ (by norm_num) h3 64
    exact h1.trans (h2.trans (h4.trans e04_pow64_ub))
  have ht02_ub : Real.exp (300 * (rimRadius a * rimRadius b - a * b - 1 / 3)) *
      (r₀' * rimRadius b + rimRadius a * r₁' - (da * b + a * db)) ≤ (59 / 1250 : ℝ) * (-123 / 100000) :=
    (mul_le_mul_of_nonpos_right he02_lb (ht02'_ub.trans (by norm_num))).trans
      (mul_le_mul_of_nonneg_left ht02'_ub (by norm_num))
  have ht46_ub : Real.exp (300 * (rimRadius c * rimRadius d - c * d - 1 / 3)) *
      (r₂' * rimRadius d + rimRadius c * r₃' - (dc * d + c * dd)) ≤ (133 / 5000 : ℝ) * (-289 / 100000) :=
    (mul_le_mul_of_nonpos_right he46_lb (ht46'_ub.trans (by norm_num))).trans
      (mul_le_mul_of_nonneg_left ht46'_ub (by norm_num))
  have ht04_ub : Real.exp (300 * (a * c - 1 / 3)) * (da * c + a * dc) ≤ (7 / 5000 : ℝ) * (38 / 1000) :=
    (mul_le_mul_of_nonneg_left (by rw [hda, hdc, ha, hb, hc, hd]; norm_num : da * c + a * dc ≤ 38 / 1000)
      (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_right he04_ub (by norm_num))
  have h2nn : (0 : ℝ) ≤ 2 := zero_le_two
  have h4nn : (0 : ℝ) ≤ 4 := by norm_num
  have hsum_ub := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (add_le_add (add_le_add (add_le_add ht01 ht23) ht45) ht67)
      (mul_le_mul_of_nonneg_left ht02_ub h2nn))
      (mul_le_mul_of_nonneg_left ht03 h2nn))
      (mul_le_mul_of_nonneg_left ht46_ub h2nn))
      (mul_le_mul_of_nonneg_left ht47 h2nn))
      (mul_le_mul_of_nonneg_left ht04_ub h4nn))
      (mul_le_mul_of_nonneg_left ht06 h4nn))
      (mul_le_mul_of_nonneg_left ht24 h4nn))
      (mul_le_mul_of_nonneg_left ht26 h4nn)
  exact lt_of_le_of_lt hsum_ub (by norm_num)

end M826Work
open M826Work

theorem verifiedM826 : M826 := by
  dsimp only [M826]
  set a : ℝ := 9509 / 12000
  set b : ℝ := 1283 / 4000
  set c : ℝ := 783 / 2000
  set d : ℝ := 2981 / 4000
  let h₀ : ℝ → ℝ := fun r => (a + d) / 2 + r * (a - d) / 2
  let h₁ : ℝ → ℝ := fun r => (b + c) / 2 + r * (b - c) / 2
  let h₂ : ℝ → ℝ := fun r => (b + c) / 2 - r * (b - c) / 2
  let h₃ : ℝ → ℝ := fun r => (a + d) / 2 - r * (a - d) / 2
  have hh0_1 : h₀ 1 = a := by dsimp [h₀]; ring
  have hh1_1 : h₁ 1 = b := by dsimp [h₁]; ring
  have hh2_1 : h₂ 1 = c := by dsimp [h₂]; ring
  have hh3_1 : h₃ 1 = d := by dsimp [h₃]; ring
  constructor
  · exact m826_maxLt rfl rfl rfl rfl
  · let f : ℝ → ℝ := fun t => Real.exp (300 * (t - 1 / 3)) / 300
    let da : ℝ := (a - d) / 2
    let db : ℝ := (b - c) / 2
    let dc : ℝ := -(b - c) / 2
    let dd : ℝ := -(a - d) / 2
    have hdh0 : HasDerivAt h₀ da 1 := by
      have := (((hasDerivAt_id (1 : ℝ)).mul_const ((a - d) / 2)).const_add ((a + d) / 2))
      convert this using 1
      · funext r; dsimp [h₀]; ring
      · simp [da]
    have hdh1 : HasDerivAt h₁ db 1 := by
      have := (((hasDerivAt_id (1 : ℝ)).mul_const ((b - c) / 2)).const_add ((b + c) / 2))
      convert this using 1
      · funext r; dsimp [h₁]; ring
      · simp [db]
    have hdh2 : HasDerivAt h₂ dc 1 := by
      have := (((hasDerivAt_id (1 : ℝ)).mul_const (-(b - c) / 2)).const_add ((b + c) / 2))
      convert this using 1
      · funext r; dsimp [h₂]; ring
      · simp [dc]
    have hdh3 : HasDerivAt h₃ dd 1 := by
      have := (((hasDerivAt_id (1 : ℝ)).mul_const (-(a - d) / 2)).const_add ((a + d) / 2))
      convert this using 1
      · funext r; dsimp [h₃]; ring
      · simp [dd]
    have hdr0 := hasDerivAt_rimRadius hdh0 hh0_1 (by norm_num [a])
    have hdr1 := hasDerivAt_rimRadius hdh1 hh1_1 (by norm_num [b])
    have hdr2 := hasDerivAt_rimRadius hdh2 hh2_1 (by norm_num [c])
    have hdr3 := hasDerivAt_rimRadius hdh3 hh3_1 (by norm_num [d])
    let r₀' : ℝ := -(a * da) / rimRadius a
    let r₁' : ℝ := -(b * db) / rimRadius b
    let r₂' : ℝ := -(c * dc) / rimRadius c
    let r₃' : ℝ := -(d * dd) / rimRadius d
    have hsum_eq :
        ∀ᶠ r in 𝓝 (1 : ℝ),
          Energy (dot f) (movingFour ((a + d) / 2) ((b + c) / 2) (r * (a - d) / 2) (r * (b - c) / 2)) =
            f (2 * h₀ r ^ 2 - 1) + f (2 * h₁ r ^ 2 - 1) + f (2 * h₂ r ^ 2 - 1) + f (2 * h₃ r ^ 2 - 1) +
            2 * f (rimRadius (h₀ r) * rimRadius (h₁ r) - h₀ r * h₁ r) +
            2 * f (-(rimRadius (h₀ r) * rimRadius (h₁ r)) - h₀ r * h₁ r) +
            2 * f (rimRadius (h₂ r) * rimRadius (h₃ r) - h₂ r * h₃ r) +
            2 * f (-(rimRadius (h₂ r) * rimRadius (h₃ r)) - h₂ r * h₃ r) +
            4 * f (h₀ r * h₂ r) + 4 * f (-(h₀ r * h₃ r)) + 4 * f (-(h₁ r * h₂ r)) +
            4 * f (h₁ r * h₃ r) := by
      refine Filter.Eventually.mono (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 3 / 2)) ?_
      intro r hr
      have hh0_sq : h₀ r ^ 2 ≤ 1 := by
        have hlo : 1 / 2 ≤ h₀ r := by dsimp [h₀]; nlinarith only [hr.1, hr.2, show (a - d) / 2 = 283 / 12000 by norm_num [a, d], show (a + d) / 2 = 18452 / 24000 by norm_num [a, d]]
        have hhi : h₀ r ≤ 9 / 10 := by dsimp [h₀]; nlinarith only [hr.1, hr.2, show (a - d) / 2 = 283 / 12000 by norm_num [a, d], show (a + d) / 2 = 18452 / 24000 by norm_num [a, d]]
        nlinarith only [hlo, hhi]
      have hh1_sq : h₁ r ^ 2 ≤ 1 := by
        have hlo : 0 ≤ h₁ r := by dsimp [h₁]; nlinarith only [hr.1, hr.2, show (b - c) / 2 = -283 / 8000 by norm_num [b, c], show (b + c) / 2 = 2849 / 8000 by norm_num [b, c]]
        have hhi : h₁ r ≤ 1 / 2 := by dsimp [h₁]; nlinarith only [hr.1, hr.2, show (b - c) / 2 = -283 / 8000 by norm_num [b, c], show (b + c) / 2 = 2849 / 8000 by norm_num [b, c]]
        nlinarith only [hlo, hhi]
      have hh2_sq : h₂ r ^ 2 ≤ 1 := by
        have hlo : 0 ≤ h₂ r := by dsimp [h₂]; nlinarith only [hr.1, hr.2, show (b - c) / 2 = -283 / 8000 by norm_num [b, c], show (b + c) / 2 = 2849 / 8000 by norm_num [b, c]]
        have hhi : h₂ r ≤ 1 / 2 := by dsimp [h₂]; nlinarith only [hr.1, hr.2, show (b - c) / 2 = -283 / 8000 by norm_num [b, c], show (b + c) / 2 = 2849 / 8000 by norm_num [b, c]]
        nlinarith only [hlo, hhi]
      have hh3_sq : h₃ r ^ 2 ≤ 1 := by
        have hlo : 1 / 2 ≤ h₃ r := by dsimp [h₃]; nlinarith only [hr.1, hr.2, show (a - d) / 2 = 283 / 12000 by norm_num [a, d], show (a + d) / 2 = 18452 / 24000 by norm_num [a, d]]
        have hhi : h₃ r ≤ 9 / 10 := by dsimp [h₃]; nlinarith only [hr.1, hr.2, show (a - d) / 2 = 283 / 12000 by norm_num [a, d], show (a + d) / 2 = 18452 / 24000 by norm_num [a, d]]
        nlinarith only [hlo, hhi]
      change Energy (dot f) (signedHeights (h₀ r) (h₁ r) (h₂ r) (h₃ r)) = _
      exact energy_signedHeights f hh0_sq hh1_sq hh2_sq hh3_sq
    have hdf01_arg : HasDerivAt (fun r => 2 * h₀ r ^ 2 - 1) (2 * (2 * a * da)) 1 := by
      have hp := ((hdh0.mul hdh0).const_mul 2).sub_const 1
      convert hp using 1
      · funext r; dsimp; ring
      · rw [hh0_1]; ring
    have hdf23_arg : HasDerivAt (fun r => 2 * h₁ r ^ 2 - 1) (2 * (2 * b * db)) 1 := by
      have hp := ((hdh1.mul hdh1).const_mul 2).sub_const 1
      convert hp using 1
      · funext r; dsimp; ring
      · rw [hh1_1]; ring
    have hdf45_arg : HasDerivAt (fun r => 2 * h₂ r ^ 2 - 1) (2 * (2 * c * dc)) 1 := by
      have hp := ((hdh2.mul hdh2).const_mul 2).sub_const 1
      convert hp using 1
      · funext r; dsimp; ring
      · rw [hh2_1]; ring
    have hdf67_arg : HasDerivAt (fun r => 2 * h₃ r ^ 2 - 1) (2 * (2 * d * dd)) 1 := by
      have hp := ((hdh3.mul hdh3).const_mul 2).sub_const 1
      convert hp using 1
      · funext r; dsimp; ring
      · rw [hh3_1]; ring
    have hdf01 := hasDerivAt_f hdf01_arg (by rw [hh0_1])
    have hdf23 := hasDerivAt_f hdf23_arg (by rw [hh1_1])
    have hdf45 := hasDerivAt_f hdf45_arg (by rw [hh2_1])
    have hdf67 := hasDerivAt_f hdf67_arg (by rw [hh3_1])
    have hd_r01 : HasDerivAt (fun r => rimRadius (h₀ r) * rimRadius (h₁ r) - h₀ r * h₁ r)
        (r₀' * rimRadius b + rimRadius a * r₁' - (da * b + a * db)) 1 := by
      have hm1 := hdr0.mul hdr1
      have hm2 := hdh0.mul hdh1
      rw [hh0_1, hh1_1] at hm1 hm2
      exact hm1.sub hm2
    have hd_nr01 : HasDerivAt (fun r => -(rimRadius (h₀ r) * rimRadius (h₁ r)) - h₀ r * h₁ r)
        (-(r₀' * rimRadius b + rimRadius a * r₁') - (da * b + a * db)) 1 := by
      have hm1 := (hdr0.mul hdr1).neg
      have hm2 := hdh0.mul hdh1
      rw [hh0_1, hh1_1] at hm1 hm2
      exact hm1.sub hm2
    have hd_r23 : HasDerivAt (fun r => rimRadius (h₂ r) * rimRadius (h₃ r) - h₂ r * h₃ r)
        (r₂' * rimRadius d + rimRadius c * r₃' - (dc * d + c * dd)) 1 := by
      have hm1 := hdr2.mul hdr3
      have hm2 := hdh2.mul hdh3
      rw [hh2_1, hh3_1] at hm1 hm2
      exact hm1.sub hm2
    have hd_nr23 : HasDerivAt (fun r => -(rimRadius (h₂ r) * rimRadius (h₃ r)) - h₂ r * h₃ r)
        (-(r₂' * rimRadius d + rimRadius c * r₃') - (dc * d + c * dd)) 1 := by
      have hm1 := (hdr2.mul hdr3).neg
      have hm2 := hdh2.mul hdh3
      rw [hh2_1, hh3_1] at hm1 hm2
      exact hm1.sub hm2
    have hdf02 := (hasDerivAt_f hd_r01 (by rw [hh0_1, hh1_1])).const_mul 2
    have hdf03 := (hasDerivAt_f hd_nr01 (by rw [hh0_1, hh1_1])).const_mul 2
    have hdf46 := (hasDerivAt_f hd_r23 (by rw [hh2_1, hh3_1])).const_mul 2
    have hdf47 := (hasDerivAt_f hd_nr23 (by rw [hh2_1, hh3_1])).const_mul 2
    have hdf04 := (hasDerivAt_f (hdh0.mul hdh2) (by change h₀ 1 * h₂ 1 = a * c; rw [hh0_1, hh2_1])).const_mul 4
    have hdf06 := (hasDerivAt_f (hdh0.mul hdh3).neg (by change -(h₀ 1 * h₃ 1) = -(a * d); rw [hh0_1, hh3_1])).const_mul 4
    have hdf24 := (hasDerivAt_f (hdh1.mul hdh2).neg (by change -(h₁ 1 * h₂ 1) = -(b * c); rw [hh1_1, hh2_1])).const_mul 4
    have hdf26 := (hasDerivAt_f (hdh1.mul hdh3) (by change h₁ 1 * h₃ 1 = b * d; rw [hh1_1, hh3_1])).const_mul 4
    have hd_rhs := (((((((((((hdf01.add hdf23).add hdf45).add hdf67).add hdf02).add hdf03).add
      hdf46).add hdf47).add hdf04).add hdf06).add hdf24).add hdf26)
    have hderiv_eq : deriv (fun r => Energy (dot f) (movingFour ((a + d) / 2) ((b + c) / 2)
        (r * (a - d) / 2) (r * (b - c) / 2))) 1 = _ :=
      (hd_rhs.congr_of_eventuallyEq hsum_eq).deriv
    rw [hh0_1, hh1_1, hh2_1, hh3_1] at hderiv_eq
    rw [hderiv_eq]
    exact m826_rhs_neg rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

end Sphere.Proofs
