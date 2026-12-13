import SphereTasks.Part1TamAngles

namespace Sphere.Proofs
open Sphere.Tasks Sphere.Tasks.Coding

namespace M170Work

private lemma codeQ_lt_bound : codeQ < 131 / 500 := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnum : (369 : ℝ) < 262 * Real.sqrt 2 := by nlinarith
  have hden : 0 < 1 + 2 * Real.sqrt 2 := by linarith
  dsimp only [codeQ]
  rw [div_lt_iff₀ hden]
  linarith

private lemma three_tenths_lt_cos_two_pi_div_five :
    (3 : ℝ) / 10 < Real.cos (2 * Real.pi / 5) := by
  let θ : ℝ := 2 * Real.pi / 5
  let c : ℝ := Real.cos θ
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_lt : θ < Real.pi / 2 := by dsimp [θ]; linarith [Real.pi_pos]
  have hcos_pos : 0 < c :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ_pos, Real.pi_pos], hθ_lt⟩
  have hcos_lt_one : c < 1 := by
    have h0 : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
    have hθ_mem : θ ∈ Set.Icc 0 Real.pi := ⟨hθ_pos.le, by linarith⟩
    simpa [c] using Real.strictAntiOn_cos h0 hθ_mem hθ_pos
  have hcos3 : Real.cos (3 * θ) = Real.cos (2 * θ) := by
    rw [show 3 * θ = 2 * Real.pi - 2 * θ by dsimp [θ]; ring]
    rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]
    ring
  rw [Real.cos_three_mul, Real.cos_two_mul] at hcos3
  have hquad : 4 * c ^ 2 + 2 * c - 1 = 0 := by
    have hfac : (c - 1) * (4 * c ^ 2 + 2 * c - 1) = 0 := by
      dsimp only [c]
      linarith
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hcos_lt_one.ne)
  nlinarith

private lemma halfCot_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) : 0 < halfCot x := by
  have hx0 : 0 < x / 2 := by linarith [hx.1]
  have hxp : x / 2 < Real.pi / 2 := by linarith [hx.2]
  have hc : 0 < Real.cos (x / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hxp⟩
  have hs : 0 < Real.sin (x / 2) :=
    Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos])
  exact div_pos hc hs

private lemma halfCot_strictAnti : StrictAntiOn halfCot (Set.Ioo 0 Real.pi) := by
  intro x₁ hx₁ x₂ hx₂ hx12
  have hu₁0 : 0 < x₁ / 2 := by linarith [hx₁.1]
  have hu₁p : x₁ / 2 < Real.pi / 2 := by linarith [hx₁.2]
  have hu₂0 : 0 < x₂ / 2 := by linarith [hx₂.1]
  have hu₂p : x₂ / 2 < Real.pi / 2 := by linarith [hx₂.2]
  have hu12 : x₁ / 2 < x₂ / 2 := by linarith
  have hs₁ : 0 < Real.sin (x₁ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi hu₁0 (by linarith [Real.pi_pos])
  have hs₂ : 0 < Real.sin (x₂ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi hu₂0 (by linarith [Real.pi_pos])
  have hc₁ : 0 < Real.cos (x₁ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hu₁p⟩
  have hc₂ : 0 < Real.cos (x₂ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hu₂p⟩
  have hs_lt : Real.sin (x₁ / 2) < Real.sin (x₂ / 2) :=
    Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], hu₁p.le⟩
      ⟨by linarith [Real.pi_pos], hu₂p.le⟩
      hu12
  have hc_lt : Real.cos (x₂ / 2) < Real.cos (x₁ / 2) :=
    Real.strictAntiOn_cos
      ⟨hu₁0.le, by linarith⟩
      ⟨hu₂0.le, by linarith⟩
      hu12
  dsimp only [halfCot]
  rw [div_lt_div_iff₀ hs₂ hs₁]
  nlinarith

private lemma adj_denom_pos (t x : ℝ) (hx : x ∈ Set.Ioo 0 Real.pi) :
    0 < Real.cos (x / 2) ^ 2 + t ^ 2 * Real.sin (x / 2) ^ 2 := by
  have hc : 0 < Real.cos (x / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩
  have hc2 : 0 < Real.cos (x / 2) ^ 2 := sq_pos_of_pos hc
  have hts : 0 ≤ t ^ 2 * Real.sin (x / 2) ^ 2 := by positivity
  linarith

private lemma adj_arg_mem {t x : ℝ} (ht : 0 < t) (hx : x ∈ Set.Ioo 0 Real.pi) :
    let D := Real.cos (x / 2) ^ 2 + t ^ 2 * Real.sin (x / 2) ^ 2
    0 < t * Real.sin (x / 2) / Real.sqrt D ∧
    t * Real.sin (x / 2) / Real.sqrt D < 1 := by
  intro D
  have hD : 0 < D := adj_denom_pos t x hx
  have hsqD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  have hs : 0 < Real.sin (x / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2, Real.pi_pos])
  have hc : 0 < Real.cos (x / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩
  have hnum_pos : 0 < t * Real.sin (x / 2) := mul_pos ht hs
  have hlt_sq : (t * Real.sin (x / 2)) ^ 2 < D := by
    have hc2 : 0 < Real.cos (x / 2) ^ 2 := sq_pos_of_pos hc
    dsimp only [D]
    nlinarith
  have hlt_sqrt : t * Real.sin (x / 2) < Real.sqrt D := by
    nlinarith [Real.sq_sqrt hD.le, hsqD]
  exact ⟨div_pos hnum_pos hsqD, (div_lt_one hsqD).mpr hlt_sqrt⟩

private lemma adjacentAngle_mem {t x : ℝ} (ht : 0 < t) (hx : x ∈ Set.Ioo 0 Real.pi) :
    adjacentAngle t x ∈ Set.Ioo 0 Real.pi := by
  have ⟨h0, h1⟩ := adj_arg_mem ht hx
  set arg := t * Real.sin (x / 2) / Real.sqrt (Real.cos (x / 2) ^ 2 + t ^ 2 * Real.sin (x / 2) ^ 2)
  have ha0 : 0 < Real.arccos arg := by
    rw [← Real.arccos_one]
    exact Real.strictAntiOn_arccos ⟨by linarith, h1.le⟩ ⟨by norm_num, by norm_num⟩ h1
  have hap : Real.arccos arg < Real.pi / 2 := by
    rw [← Real.arccos_zero]
    exact Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ ⟨by linarith, h1.le⟩ h0
  dsimp only [adjacentAngle]
  exact ⟨by linarith, by linarith⟩

private lemma halfCot_mul_adjacentAngle {t x : ℝ} (ht : 0 < t) (hx : x ∈ Set.Ioo 0 Real.pi) :
    halfCot x * halfCot (adjacentAngle t x) = t := by
  have ⟨h0, h1⟩ := adj_arg_mem ht hx
  set c := Real.cos (x / 2)
  set s := Real.sin (x / 2)
  set D := c ^ 2 + t ^ 2 * s ^ 2
  set arg := t * s / Real.sqrt D
  have hD : 0 < D := adj_denom_pos t x hx
  have hsqD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  have hc : 0 < c :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩
  have hs : 0 < s :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2, Real.pi_pos])
  have hcos_y : Real.cos (adjacentAngle t x / 2) = arg := by
    have hdiv : adjacentAngle t x / 2 = Real.arccos arg := by
      dsimp only [adjacentAngle, c, s, D, arg]
      ring
    rw [hdiv, Real.cos_arccos (by linarith) (by linarith)]
  have hsin_y : Real.sin (adjacentAngle t x / 2) = c / Real.sqrt D := by
    have hdiv : adjacentAngle t x / 2 = Real.arccos arg := by
      dsimp only [adjacentAngle, c, s, D, arg]
      ring
    rw [hdiv, Real.sin_arccos]
    have hid : 1 - arg ^ 2 = (c / Real.sqrt D) ^ 2 := by
      have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
      dsimp only [arg]
      field_simp
      rw [hsq]
      dsimp only [D]
      ring
    rw [hid, Real.sqrt_sq (div_pos hc hsqD).le]
  have hcot_y : halfCot (adjacentAngle t x) = t * s / c := by
    dsimp only [halfCot]
    rw [hcos_y, hsin_y]
    dsimp only [arg]
    field_simp
  dsimp only [halfCot]
  rw [show Real.cos (x / 2) / Real.sin (x / 2) = c / s by rfl,
      show Real.cos (adjacentAngle t x / 2) / Real.sin (adjacentAngle t x / 2) =
        halfCot (adjacentAngle t x) by rfl,
      hcot_y]
  field_simp

end M170Work
open M170Work

theorem verifiedM170 : M170 := by
  intro t ht0 htq
  have hsmall : t < 131 / 500 := lt_of_le_of_lt htq codeQ_lt_bound
  set θ : ℝ := 2 * Real.pi / 5
  have hc_lt : (3 : ℝ) / 10 < Real.cos θ := three_tenths_lt_cos_two_pi_div_five
  have hθ_mem : θ ∈ Set.Icc 0 Real.pi := ⟨by dsimp [θ]; positivity, by dsimp [θ]; linarith [Real.pi_pos]⟩
  have harc_θ : Real.arccos (Real.cos θ) = θ := Real.arccos_cos hθ_mem.1 hθ_mem.2
  have hdist : 2 * Real.pi / 5 < Real.arccos t := by
    have ht_lt : t < Real.cos θ := by linarith
    calc
      2 * Real.pi / 5 = Real.arccos (Real.cos θ) := harc_θ.symm
      _ < Real.arccos t :=
        Real.strictAntiOn_arccos ⟨by linarith, by linarith [Real.cos_le_one θ]⟩
          ⟨by linarith [Real.neg_one_le_cos θ], Real.cos_le_one θ⟩ ht_lt
  have h1t : 0 < 1 + t := by linarith
  have hfrac_pos : 0 < t / (1 + t) := div_pos ht0 h1t
  have hfrac_lt_t : t / (1 + t) < t := by
    rw [div_lt_iff₀ h1t]
    nlinarith
  have hfrac_lt_one : t / (1 + t) < 1 := by linarith
  have halpha_low : 2 * Real.pi / 5 < alpha t := by
    dsimp only [alpha]
    change θ < Real.arccos (t / (1 + t))
    rw [← harc_θ]
    exact Real.strictAntiOn_arccos ⟨by linarith, by linarith⟩
      ⟨by linarith [Real.neg_one_le_cos θ], Real.cos_le_one θ⟩ (by linarith)
  have halpha_high : alpha t < Real.pi / 2 := by
    dsimp only [alpha]
    rw [← Real.arccos_zero]
    exact Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ hfrac_pos
  have hrange : alpha t ∈ Set.Ioo (2 * Real.pi / 5) (Real.pi / 2) := ⟨halpha_low, halpha_high⟩
  have hcos_alpha : Real.cos (alpha t) = t / (1 + t) := by
    dsimp only [alpha]
    exact Real.cos_arccos (by linarith) (by linarith)
  have hbeta : beta t ∈ Set.Ioo (alpha t) (2 * alpha t) := by
    dsimp only [beta]
    exact ⟨by linarith [hrange.2], by linarith [hrange.1]⟩
  have hmaps : Set.MapsTo (adjacentAngle t) (Set.Ioo 0 Real.pi) (Set.Ioo 0 Real.pi) :=
    fun _ hx => adjacentAngle_mem ht0 hx
  have hhalf : ∀ x y : ℝ, x ∈ Set.Ioo 0 Real.pi → y ∈ Set.Ioo 0 Real.pi →
      (halfCot x * halfCot y = t ↔ adjacentAngle t x = y) := by
    intro x y hx hy
    constructor
    · intro hmul
      have heq : halfCot x * halfCot y = halfCot x * halfCot (adjacentAngle t x) := by
        rw [hmul, halfCot_mul_adjacentAngle ht0 hx]
      have hcot_eq : halfCot y = halfCot (adjacentAngle t x) :=
        mul_left_cancel₀ (halfCot_pos hx).ne' heq
      exact (halfCot_strictAnti.injOn hy (adjacentAngle_mem ht0 hx) hcot_eq).symm
    · intro heq
      rw [← heq]
      exact halfCot_mul_adjacentAngle ht0 hx
  have hinvol : ∀ x : ℝ, x ∈ Set.Ioo 0 Real.pi →
      adjacentAngle t (adjacentAngle t x) = x := by
    intro x hx
    refine (hhalf (adjacentAngle t x) x (adjacentAngle_mem ht0 hx) hx).mp ?_
    rw [mul_comm]
    exact halfCot_mul_adjacentAngle ht0 hx
  have hanti : StrictAntiOn (adjacentAngle t) (Set.Ioo 0 Real.pi) := by
    intro x₁ hx₁ x₂ hx₂ hx12
    have hcot12 : halfCot x₂ < halfCot x₁ := halfCot_strictAnti hx₁ hx₂ hx12
    have hcot_pos₁ : 0 < halfCot x₁ := halfCot_pos hx₁
    have hcot_pos₂ : 0 < halfCot x₂ := halfCot_pos hx₂
    have hfx₁ := adjacentAngle_mem ht0 hx₁
    have hfx₂ := adjacentAngle_mem ht0 hx₂
    have hm₁ : halfCot x₁ * halfCot (adjacentAngle t x₁) = t := halfCot_mul_adjacentAngle ht0 hx₁
    have hm₂ : halfCot x₂ * halfCot (adjacentAngle t x₂) = t := halfCot_mul_adjacentAngle ht0 hx₂
    have hf1_pos : 0 < halfCot (adjacentAngle t x₁) := halfCot_pos hfx₁
    have hf2_pos : 0 < halfCot (adjacentAngle t x₂) := halfCot_pos hfx₂
    have hcot_f12 : halfCot (adjacentAngle t x₁) < halfCot (adjacentAngle t x₂) := by
      nlinarith
    by_contra hle
    rw [not_lt] at hle
    exact absurd hcot_f12 (not_lt.mpr (halfCot_strictAnti.antitoneOn hfx₁ hfx₂ hle))
  have halpha_ioo : alpha t ∈ Set.Ioo 0 Real.pi :=
    ⟨by linarith [hrange.1, Real.pi_pos], by linarith [hrange.2, Real.pi_pos]⟩
  have htwo_alpha_ioo : 2 * alpha t ∈ Set.Ioo 0 Real.pi :=
    ⟨by linarith [halpha_ioo.1], by linarith [hrange.2]⟩
  have hleft : adjacentAngle t (alpha t) = 2 * alpha t := by
    refine (hhalf (alpha t) (2 * alpha t) halpha_ioo htwo_alpha_ioo).mp ?_
    have hs_pos : 0 < Real.sin (alpha t / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [halpha_ioo.1]) (by linarith [halpha_ioo.2, Real.pi_pos])
    have hc_pos : 0 < Real.cos (alpha t / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [halpha_ioo.1, Real.pi_pos], by linarith [hrange.2]⟩
    have hsa_pos : 0 < Real.sin (alpha t) :=
      Real.sin_pos_of_pos_of_lt_pi halpha_ioo.1 halpha_ioo.2
    have h2 : 2 * (alpha t / 2) = alpha t := by ring
    have h2a : 2 * alpha t / 2 = alpha t := by ring
    have hsin_dbl : Real.sin (alpha t) = 2 * Real.sin (alpha t / 2) * Real.cos (alpha t / 2) := by
      simpa [h2] using Real.sin_two_mul (alpha t / 2)
    have hcos_dbl : Real.cos (alpha t) = 1 - 2 * Real.sin (alpha t / 2) ^ 2 := by
      have hc2 := Real.cos_two_mul (alpha t / 2)
      have hsc := Real.sin_sq_add_cos_sq (alpha t / 2)
      rw [h2] at hc2
      linarith
    dsimp only [halfCot]
    rw [h2a, hsin_dbl]
    have hprod : (Real.cos (alpha t / 2) / Real.sin (alpha t / 2)) *
        (Real.cos (alpha t) / (2 * Real.sin (alpha t / 2) * Real.cos (alpha t / 2))) =
        Real.cos (alpha t) / (2 * Real.sin (alpha t / 2) ^ 2) := by
      field_simp
    rw [hprod]
    have hden_eq : 2 * Real.sin (alpha t / 2) ^ 2 = 1 - Real.cos (alpha t) := by linarith
    rw [hden_eq, hcos_alpha]
    field_simp
    ring
  have hright : adjacentAngle t (2 * alpha t) = alpha t := by
    rw [← hleft, hinvol (alpha t) halpha_ioo]
  exact ⟨hsmall, hdist, hrange, hcos_alpha, hbeta, hmaps, hhalf, hinvol, hanti, hleft, hright⟩

end Sphere.Proofs
