import SphereTasks.Part3

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

namespace M326Work

private lemma inner_eq_sum_fin3 (x y : E) : ⟪x, y⟫ = ∑ a : Fin 3, x.ofLp a * y.ofLp a := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma norm_sq_xyz (x y z : ℝ) : ‖xyz x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_fin3, Fin.sum_univ_three]
  have h0 : (xyz x y z).ofLp 0 = x := rfl
  have h1 : (xyz x y z).ofLp 1 = y := rfl
  have h2 : (xyz x y z).ofLp 2 = z := rfl
  rw [h0, h1, h2]
  ring

private noncomputable def mkRotOrth (c0 s0 : ℝ) (hcs : c0 ^ 2 + s0 ^ 2 = 1) : O where
  toFun := fun v => xyz (c0 * v.ofLp 0 - s0 * v.ofLp 1) (s0 * v.ofLp 0 + c0 * v.ofLp 1) (v.ofLp 2)
  invFun := fun v => xyz (c0 * v.ofLp 0 + s0 * v.ofLp 1) (-s0 * v.ofLp 0 + c0 * v.ofLp 1) (v.ofLp 2)
  map_add' := fun x y => by
    ext a
    rcases a with ⟨a, ha⟩; interval_cases a <;> simp [xyz] <;> ring
  map_smul' := fun r x => by
    ext a
    rcases a with ⟨a, ha⟩; interval_cases a <;> simp [xyz] <;> ring
  left_inv := fun x => by
    ext a
    rcases a with ⟨a, ha⟩; interval_cases a
    · simp only [xyz, Matrix.cons_val_zero, Matrix.cons_val_one]
      calc c0 * (c0 * x.ofLp 0 - s0 * x.ofLp 1) + s0 * (s0 * x.ofLp 0 + c0 * x.ofLp 1)
          = (c0 ^ 2 + s0 ^ 2) * x.ofLp 0 := by ring
        _ = x.ofLp 0 := by rw [hcs, one_mul]
    · simp only [xyz, Matrix.cons_val_zero, Matrix.cons_val_one]
      calc -s0 * (c0 * x.ofLp 0 - s0 * x.ofLp 1) + c0 * (s0 * x.ofLp 0 + c0 * x.ofLp 1)
          = (c0 ^ 2 + s0 ^ 2) * x.ofLp 1 := by ring
        _ = x.ofLp 1 := by rw [hcs, one_mul]
    · rfl
  right_inv := fun x => by
    ext a
    rcases a with ⟨a, ha⟩; interval_cases a
    · simp only [xyz, Matrix.cons_val_zero, Matrix.cons_val_one]
      calc c0 * (c0 * x.ofLp 0 + s0 * x.ofLp 1) - s0 * (-s0 * x.ofLp 0 + c0 * x.ofLp 1)
          = (c0 ^ 2 + s0 ^ 2) * x.ofLp 0 := by ring
        _ = x.ofLp 0 := by rw [hcs, one_mul]
    · simp only [xyz, Matrix.cons_val_zero, Matrix.cons_val_one]
      calc s0 * (c0 * x.ofLp 0 + s0 * x.ofLp 1) + c0 * (-s0 * x.ofLp 0 + c0 * x.ofLp 1)
          = (c0 ^ 2 + s0 ^ 2) * x.ofLp 1 := by ring
        _ = x.ofLp 1 := by rw [hcs, one_mul]
    · rfl
  norm_map' := fun x => by
    change ‖xyz (c0 * x.ofLp 0 - s0 * x.ofLp 1) (s0 * x.ofLp 0 + c0 * x.ofLp 1) (x.ofLp 2)‖ = ‖x‖
    have hx : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_eq_sum_fin3, Fin.sum_univ_three]
      ring
    have h2 : ‖xyz (c0 * x.ofLp 0 - s0 * x.ofLp 1) (s0 * x.ofLp 0 + c0 * x.ofLp 1) (x.ofLp 2)‖ ^ 2 =
        ‖x‖ ^ 2 := by
      rw [norm_sq_xyz, hx]
      calc (c0 * x.ofLp 0 - s0 * x.ofLp 1) ^ 2 + (s0 * x.ofLp 0 + c0 * x.ofLp 1) ^ 2 + x.ofLp 2 ^ 2
          = (c0 ^ 2 + s0 ^ 2) * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) + x.ofLp 2 ^ 2 := by ring
        _ = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 := by rw [hcs, one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

private noncomputable def mkFlipOrth : O where
  toFun := fun v => xyz (v.ofLp 1) (v.ofLp 0) (v.ofLp 2)
  invFun := fun v => xyz (v.ofLp 1) (v.ofLp 0) (v.ofLp 2)
  map_add' := fun x y => by
    ext a
    rcases a with ⟨a, ha⟩; interval_cases a <;> rfl
  map_smul' := fun r x => by
    ext a
    rcases a with ⟨a, ha⟩; interval_cases a <;> rfl
  left_inv := fun x => by
    ext a
    rcases a with ⟨a, ha⟩; interval_cases a <;> rfl
  right_inv := fun x => by
    ext a
    rcases a with ⟨a, ha⟩; interval_cases a <;> rfl
  norm_map' := fun x => by
    change ‖xyz (x.ofLp 1) (x.ofLp 0) (x.ofLp 2)‖ = ‖x‖
    have hx : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_eq_sum_fin3, Fin.sum_univ_three]
      ring
    have h2 : ‖xyz (x.ofLp 1) (x.ofLp 0) (x.ofLp 2)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sq_xyz, hx]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

private lemma mkRotOrth_apply_cplx (u : ℂ) (hu : ‖u‖ = 1) (r z : ℝ) (ξ : ℂ) :
    mkRotOrth u.re u.im (by
        have h2 : Complex.normSq u = 1 := by rw [← Complex.sq_norm, hu, one_pow]
        simpa [Complex.normSq_apply, sq] using h2)
      (xyz (r * ξ.re) (r * ξ.im) z) =
      xyz (r * (u * ξ).re) (r * (u * ξ).im) z := by
  ext a
  rcases a with ⟨_ | _ | _ | _, ha⟩
  · simp [mkRotOrth, xyz, Complex.mul_re]; ring
  · simp [mkRotOrth, xyz, Complex.mul_im]; ring
  · simp [mkRotOrth, xyz]
  · omega

private lemma mkFlipOrth_apply_cplx (r z : ℝ) (ξ : ℂ) :
    mkFlipOrth (xyz (r * ξ.re) (r * ξ.im) z) =
      xyz (r * (Complex.I * starRingEnd ℂ ξ).re) (r * (Complex.I * starRingEnd ℂ ξ).im) z := by
  ext a
  rcases a with ⟨_ | _ | _ | _, ha⟩
  · simp [mkFlipOrth, xyz]
  · simp [mkFlipOrth, xyz]
  · simp [mkFlipOrth, xyz]
  · omega

private lemma vieta_quartic (z z0 z1 z2 z3 : ℂ)
    (hs1 : z0 + z1 + z2 + z3 = 0)
    (hs2 : z0 * z1 + z0 * z2 + z0 * z3 + z1 * z2 + z1 * z3 + z2 * z3 = 0)
    (hs3 : z0 * z1 * z2 + z0 * z1 * z3 + z0 * z2 * z3 + z1 * z2 * z3 = 0) :
    (z - z0) * (z - z1) * (z - z2) * (z - z3) = z ^ 4 + z0 * z1 * z2 * z3 := by
  calc (z - z0) * (z - z1) * (z - z2) * (z - z3)
      = z ^ 4 - (z0 + z1 + z2 + z3) * z ^ 3 +
          (z0 * z1 + z0 * z2 + z0 * z3 + z1 * z2 + z1 * z3 + z2 * z3) * z ^ 2 -
          (z0 * z1 * z2 + z0 * z1 * z3 + z0 * z2 * z3 + z1 * z2 * z3) * z +
          z0 * z1 * z2 * z3 := by ring
    _ = z ^ 4 + z0 * z1 * z2 * z3 := by rw [hs1, hs2, hs3]; ring

private lemma quartic_eq_roots (a b : ℂ) (hb : b ≠ 0) (hpow : a ^ 4 = b ^ 4) :
    a = b * 1 ∨ a = b * Complex.I ∨ a = b * (-1) ∨ a = b * (-Complex.I) := by
  let q := a / b
  have hq4 : q ^ 4 = 1 := by
    calc q ^ 4 = a ^ 4 / b ^ 4 := div_pow a b 4
      _ = b ^ 4 / b ^ 4 := by rw [hpow]
      _ = 1 := div_self (pow_ne_zero 4 hb)
  have hfac : (q - 1) * (q + 1) * (q - Complex.I) * (q + Complex.I) = 0 := by
    calc (q - 1) * (q + 1) * (q - Complex.I) * (q + Complex.I)
        = (q ^ 2 - 1) * (q ^ 2 - Complex.I ^ 2) := by ring
      _ = (q ^ 2 - 1) * (q ^ 2 - (-1)) := by rw [Complex.I_sq]
      _ = q ^ 4 - 1 := by ring
      _ = 0 := by rw [hq4, sub_self]
  have ha_eq : a = b * q := by simp [q, mul_div_cancel₀ _ hb]
  rcases mul_eq_zero.mp hfac with h123 | h4
  · rcases mul_eq_zero.mp h123 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · have hq : q = 1 := sub_eq_zero.mp h1
        exact Or.inl (by rw [ha_eq, hq])
      · have hq : q = -1 := eq_neg_of_add_eq_zero_left h2
        exact Or.inr (Or.inr (Or.inl (by rw [ha_eq, hq])))
    · have hq : q = Complex.I := sub_eq_zero.mp h3
      exact Or.inr (Or.inl (by rw [ha_eq, hq]))
  · have hq : q = -Complex.I := eq_neg_of_add_eq_zero_left h4
    exact Or.inr (Or.inr (Or.inr (by rw [ha_eq, hq])))

private lemma unit_quartic_mem (u : Fin 4 → ℂ)
    (hnorm : ∀ k : Fin 4, ‖u k‖ = 1)
    (hs1 : u 0 + u 1 + u 2 + u 3 = 0)
    (hs2 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = 0) :
    ∀ k : Fin 4,
      u k = u 0 * 1 ∨ u k = u 0 * Complex.I ∨ u k = u 0 * (-1) ∨ u k = u 0 * (-Complex.I) := by
  have hne (k : Fin 4) : u k ≠ 0 := by
    intro h0
    have hn := hnorm k
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  have hconj (k : Fin 4) : starRingEnd ℂ (u k) = (u k)⁻¹ := by
    have hmul : u k * starRingEnd ℂ (u k) = 1 := by
      rw [Complex.mul_conj]
      have hsq : Complex.normSq (u k) = 1 := by rw [← Complex.sq_norm, hnorm k, one_pow]
      rw [hsq]
      simp
    exact eq_inv_of_mul_eq_one_right hmul
  have hinv_sum : (u 0)⁻¹ + (u 1)⁻¹ + (u 2)⁻¹ + (u 3)⁻¹ = 0 := by
    rw [← hconj 0, ← hconj 1, ← hconj 2, ← hconj 3]
    have hc : starRingEnd ℂ (u 0 + u 1 + u 2 + u 3) = starRingEnd ℂ (0 : ℂ) := by rw [hs1]
    simpa only [map_add, map_zero] using hc
  have he2 : u 0 * u 1 + u 0 * u 2 + u 0 * u 3 + u 1 * u 2 + u 1 * u 3 + u 2 * u 3 = 0 := by
    have h2 : 2 * (u 0 * u 1 + u 0 * u 2 + u 0 * u 3 + u 1 * u 2 + u 1 * u 3 + u 2 * u 3) = 0 := by
      calc 2 * (u 0 * u 1 + u 0 * u 2 + u 0 * u 3 + u 1 * u 2 + u 1 * u 3 + u 2 * u 3)
          = (u 0 + u 1 + u 2 + u 3) ^ 2 - (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) := by ring
        _ = 0 ^ 2 - 0 := by rw [hs1, hs2]
        _ = 0 := by ring
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have he3 : u 0 * u 1 * u 2 + u 0 * u 1 * u 3 + u 0 * u 2 * u 3 + u 1 * u 2 * u 3 = 0 := by
    have hprod : (u 0 * u 1 * u 2 * u 3) * ((u 0)⁻¹ + (u 1)⁻¹ + (u 2)⁻¹ + (u 3)⁻¹) = 0 := by
      rw [hinv_sum, mul_zero]
    have hexp : (u 0 * u 1 * u 2 * u 3) * ((u 0)⁻¹ + (u 1)⁻¹ + (u 2)⁻¹ + (u 3)⁻¹) =
        u 0 * u 1 * u 2 + u 0 * u 1 * u 3 + u 0 * u 2 * u 3 + u 1 * u 2 * u 3 := by
      have h0 := hne 0
      have h1 := hne 1
      have h2 := hne 2
      have h3 := hne 3
      field_simp
      ring
    rw [← hexp, hprod]
  have hvanish (z : ℂ) (hz : z = u 0 ∨ z = u 1 ∨ z = u 2 ∨ z = u 3) :
      z ^ 4 = -(u 0 * u 1 * u 2 * u 3) := by
    have hz0 : (z - u 0) * (z - u 1) * (z - u 2) * (z - u 3) = 0 := by
      rcases hz with rfl | rfl | rfl | rfl <;> ring
    have hv := vieta_quartic z (u 0) (u 1) (u 2) (u 3) hs1 he2 he3
    rw [hz0] at hv
    exact eq_neg_of_add_eq_zero_left hv.symm
  have hu0_4 : u 0 ^ 4 = -(u 0 * u 1 * u 2 * u 3) := hvanish (u 0) (Or.inl rfl)
  intro k
  have hk_4 : u k ^ 4 = u 0 ^ 4 := by
    rw [hu0_4]
    refine hvanish (u k) ?_
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  exact quartic_eq_roots (u k) (u 0) (hne 0) hk_4

private lemma root4_mul_mem (a b : ℂ)
    (ha : a = 1 ∨ a = Complex.I ∨ a = -1 ∨ a = -Complex.I)
    (hb : b = 1 ∨ b = Complex.I ∨ b = -1 ∨ b = -Complex.I) :
    a * b = 1 ∨ a * b = Complex.I ∨ a * b = -1 ∨ a * b = -Complex.I := by
  have hI2 : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    simp [hI2]

private lemma root4_conj_mem (a : ℂ)
    (ha : a = 1 ∨ a = Complex.I ∨ a = -1 ∨ a = -Complex.I) :
    starRingEnd ℂ a = 1 ∨ starRingEnd ℂ a = Complex.I ∨
      starRingEnd ℂ a = -1 ∨ starRingEnd ℂ a = -Complex.I := by
  rcases ha with rfl | rfl | rfl | rfl
  · simp
  · simp
  · simp
  · simp

private lemma quadrant_shift (w : ℂ) :
    ∃ ζ : ℂ, (ζ = 1 ∨ ζ = Complex.I ∨ ζ = -1 ∨ ζ = -Complex.I) ∧
      0 ≤ (w * ζ).re ∧ 0 ≤ (w * ζ).im := by
  by_cases hpp : 0 ≤ w.re ∧ 0 ≤ w.im
  · exact ⟨1, Or.inl rfl, by simpa using hpp⟩
  · by_cases hnp : w.re ≤ 0 ∧ 0 ≤ w.im
    · refine ⟨-Complex.I, Or.inr (Or.inr (Or.inr rfl)), ?_, ?_⟩
      · simpa [Complex.mul_re] using hnp.2
      · simpa [Complex.mul_im] using hnp.1
    · by_cases hnn : w.re ≤ 0 ∧ w.im ≤ 0
      · refine ⟨-1, Or.inr (Or.inr (Or.inl rfl)), ?_, ?_⟩
        · simpa using hnn.1
        · simpa using hnn.2
      · refine ⟨Complex.I, Or.inr (Or.inl rfl), ?_, ?_⟩
        · have him : w.im ≤ 0 := by
            by_contra h
            push Not at h
            by_cases hre : 0 ≤ w.re
            · exact hpp ⟨hre, h.le⟩
            · exact hnp ⟨le_of_not_ge hre, h.le⟩
          simpa [Complex.mul_re] using him
        · have hre : 0 ≤ w.re := by
            by_contra h
            push Not at h
            by_cases him : 0 ≤ w.im
            · exact hnp ⟨h.le, him⟩
            · exact hnn ⟨h.le, le_of_not_ge him⟩
          simpa [Complex.mul_im] using hre

private lemma cos_sin_arccos_pair (w : ℂ) (hw : ‖w‖ = 1) (hre : 0 ≤ w.re) (him : 0 ≤ w.im) :
    let θ := Real.arccos w.re
    0 ≤ θ ∧ θ ≤ Real.pi / 2 ∧ Real.cos θ = w.re ∧ Real.sin θ = w.im := by
  intro θ
  have hnormSq : w.re ^ 2 + w.im ^ 2 = 1 := by
    have h2 : Complex.normSq w = 1 := by rw [← Complex.sq_norm, hw, one_pow]
    simpa [Complex.normSq_apply, sq] using h2
  have hle1 : w.re ≤ 1 := by nlinarith [sq_nonneg w.im]
  have hm1 : -1 ≤ w.re := by linarith
  have hcos : Real.cos θ = w.re := Real.cos_arccos hm1 hle1
  have hsin : Real.sin θ = w.im := by
    have hs := Real.sin_arccos w.re
    have him_sq : 1 - w.re ^ 2 = w.im ^ 2 := by linarith
    rw [him_sq, Real.sqrt_sq him] at hs
    exact hs
  have h0 : 0 ≤ θ := Real.arccos_nonneg w.re
  have hpi : θ ≤ Real.pi := Real.arccos_le_pi w.re
  have hlepi2 : θ ≤ Real.pi / 2 := by
    refine (Real.strictAntiOn_cos.le_iff_ge ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨h0, hpi⟩).mp ?_
    rw [Real.cos_pi_div_two, hcos]
    exact hre
  exact ⟨h0, hlepi2, hcos, hsin⟩

private lemma root4_to_fin4 (ζ : ℂ)
    (hζ : ζ = 1 ∨ ζ = Complex.I ∨ ζ = -1 ∨ ζ = -Complex.I) :
    ∃ m : Fin 4,
      Real.cos ((m.1 : ℝ) * (Real.pi / 2)) = ζ.re ∧
      Real.sin ((m.1 : ℝ) * (Real.pi / 2)) = ζ.im := by
  rcases hζ with rfl | rfl | rfl | rfl
  · refine ⟨0, ?_, ?_⟩
    · change Real.cos (0 * (Real.pi / 2)) = (1 : ℂ).re
      rw [zero_mul, Real.cos_zero, Complex.one_re]
    · change Real.sin (0 * (Real.pi / 2)) = (1 : ℂ).im
      rw [zero_mul, Real.sin_zero, Complex.one_im]
  · refine ⟨1, ?_, ?_⟩
    · change Real.cos (1 * (Real.pi / 2)) = Complex.I.re
      rw [one_mul, Real.cos_pi_div_two, Complex.I_re]
    · change Real.sin (1 * (Real.pi / 2)) = Complex.I.im
      rw [one_mul, Real.sin_pi_div_two, Complex.I_im]
  · refine ⟨2, ?_, ?_⟩
    · change Real.cos ((2 : ℝ) * (Real.pi / 2)) = (-1 : ℂ).re
      rw [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, Real.cos_pi, Complex.neg_re,
        Complex.one_re]
    · change Real.sin ((2 : ℝ) * (Real.pi / 2)) = (-1 : ℂ).im
      rw [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, Real.sin_pi, Complex.neg_im,
        Complex.one_im, neg_zero]
  · refine ⟨3, ?_, ?_⟩
    · change Real.cos ((3 : ℝ) * (Real.pi / 2)) = (-Complex.I).re
      rw [show (3 : ℝ) * (Real.pi / 2) = Real.pi + Real.pi / 2 by ring,
        Real.cos_add_pi_div_two, Real.sin_pi, neg_zero, Complex.neg_re, Complex.I_re, neg_zero]
    · change Real.sin ((3 : ℝ) * (Real.pi / 2)) = (-Complex.I).im
      rw [show (3 : ℝ) * (Real.pi / 2) = Real.pi + Real.pi / 2 by ring,
        Real.sin_add_pi_div_two, Real.cos_pi, Complex.neg_im, Complex.I_im]

private lemma polar_add_angle (z φ ψ : ℝ) :
    polar z (φ + ψ) =
      xyz (Real.sqrt (1 - z ^ 2) *
            ((⟨Real.cos φ, Real.sin φ⟩ : ℂ) * ⟨Real.cos ψ, Real.sin ψ⟩).re)
          (Real.sqrt (1 - z ^ 2) *
            ((⟨Real.cos φ, Real.sin φ⟩ : ℂ) * ⟨Real.cos ψ, Real.sin ψ⟩).im) z := by
  simp only [polar, Real.cos_add, Real.sin_add, Complex.mul_re, Complex.mul_im]
  congr 1; ring

private lemma split_layer_coords (X : Points 8) (h : ℝ)
    (hcent : Centered X) (h3 : thirdZero X)
    (hz2 : ∀ i : Fin 8, (X i).ofLp 2 ^ 2 = h)
    (hoff : ∀ a b : Fin 3, a ≠ b → ∑ i : Fin 8, (X i).ofLp a * (X i).ofLp b = 0)
    (heq01 : ∑ i : Fin 8, (X i).ofLp 0 ^ 2 = ∑ i : Fin 8, (X i).ofLp 1 ^ 2)
    (hh0 : 0 < h) (hh1 : h < 1) :
    let s := Real.sqrt h
    let r := Real.sqrt (1 - h)
    let Sp : Finset (Fin 8) := Finset.univ.filter (fun i => (X i).ofLp 2 = s)
    let Sm : Finset (Fin 8) := Finset.univ.filter (fun i => (X i).ofLp 2 = -s)
    Sp.card = 4 ∧ Sm.card = 4 ∧
    (∀ i : Fin 8, i ∈ Sp ∨ i ∈ Sm) ∧
    (∑ i ∈ Sp, (⟨(X i).ofLp 0 / r, (X i).ofLp 1 / r⟩ : ℂ) = 0) ∧
    (∑ i ∈ Sm, (⟨(X i).ofLp 0 / r, (X i).ofLp 1 / r⟩ : ℂ) = 0) ∧
    (∑ i ∈ Sp, (⟨(X i).ofLp 0 / r, (X i).ofLp 1 / r⟩ : ℂ) ^ 2 = 0) ∧
    (∑ i ∈ Sm, (⟨(X i).ofLp 0 / r, (X i).ofLp 1 / r⟩ : ℂ) ^ 2 = 0) := by
  intro s r Sp Sm
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hh0
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = h := Real.sq_sqrt hh0.le
  have hr_sq : r ^ 2 = 1 - h := Real.sq_sqrt (by linarith)
  have hcover (i : Fin 8) : i ∈ Sp ∨ i ∈ Sm := by
    have hi2 : (X i).ofLp 2 ^ 2 = s ^ 2 := by rw [hz2 i, hs_sq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi2 with hp | hm
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hm⟩)
  have hdisj : Disjoint Sp Sm := by
    rw [Finset.disjoint_left]
    intro i hp hm
    have h1 := (Finset.mem_filter.mp hp).2
    have h2 := (Finset.mem_filter.mp hm).2
    linarith
  have hunion : Sp ∪ Sm = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    exact hcover i
  have hcard_sum : Sp.card + Sm.card = 8 := by
    calc Sp.card + Sm.card = (Sp ∪ Sm).card := (Finset.card_union_of_disjoint hdisj).symm
      _ = (Finset.univ : Finset (Fin 8)).card := by rw [hunion]
      _ = 8 := Fintype.card_fin 8
  have hsum_split (f : Fin 8 → ℝ) :
      ∑ i : Fin 8, f i = (∑ i ∈ Sp, f i) + (∑ i ∈ Sm, f i) := by
    rw [← hunion, Finset.sum_union hdisj]
  have hcard_diff : (Sp.card : ℝ) * s - (Sm.card : ℝ) * s = 0 := by
    have hz := congrArg (fun v : E => v.ofLp 2) hcent
    have hz_sum : ∑ i : Fin 8, (X i).ofLp 2 = 0 := by simpa using hz
    rw [hsum_split] at hz_sum
    have hp : ∑ i ∈ Sp, (X i).ofLp 2 = (Sp.card : ℝ) * s := by
      calc ∑ i ∈ Sp, (X i).ofLp 2 = ∑ _ ∈ Sp, s := Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
        _ = (Sp.card : ℝ) * s := by simp
    have hm : ∑ i ∈ Sm, (X i).ofLp 2 = -((Sm.card : ℝ) * s) := by
      calc ∑ i ∈ Sm, (X i).ofLp 2 = ∑ _ ∈ Sm, (-s) := Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
        _ = -((Sm.card : ℝ) * s) := by simp
    linarith
  have hcard_eq : Sp.card = Sm.card := by
    have hdiff : ((Sp.card : ℝ) - (Sm.card : ℝ)) * s = 0 := by linarith
    have h0 := (mul_eq_zero.mp hdiff).resolve_right hs_pos.ne'
    exact Nat.cast_injective (by linarith : (Sp.card : ℝ) = (Sm.card : ℝ))
  have hSp_card : Sp.card = 4 := by omega
  have hSm_card : Sm.card = 4 := by omega
  have split_both (f : Fin 8 → ℝ)
      (hs0 : ∑ i : Fin 8, f i = 0)
      (hs1 : ∑ i : Fin 8, (X i).ofLp 2 * f i = 0) :
      (∑ i ∈ Sp, f i = 0) ∧ (∑ i ∈ Sm, f i = 0) := by
    rw [hsum_split] at hs0 hs1
    have hzp : ∑ i ∈ Sp, (X i).ofLp 2 * f i = s * ∑ i ∈ Sp, f i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2]
    have hzm : ∑ i ∈ Sm, (X i).ofLp 2 * f i = -s * ∑ i ∈ Sm, f i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2]
    rw [hzp, hzm] at hs1
    have hmul : s * ((∑ i ∈ Sp, f i) - (∑ i ∈ Sm, f i)) = 0 := by linarith
    have hsub : (∑ i ∈ Sp, f i) - (∑ i ∈ Sm, f i) = 0 :=
      (mul_eq_zero.mp hmul).resolve_left hs_pos.ne'
    exact ⟨by linarith, by linarith⟩
  have hx0 : ∑ i : Fin 8, (X i).ofLp 0 = 0 := by
    simpa using congrArg (fun v : E => v.ofLp 0) hcent
  have hy0 : ∑ i : Fin 8, (X i).ofLp 1 = 0 := by
    simpa using congrArg (fun v : E => v.ofLp 1) hcent
  have hzx0 : ∑ i : Fin 8, (X i).ofLp 2 * (X i).ofLp 0 = 0 := hoff 2 0 (by decide)
  have hzy0 : ∑ i : Fin 8, (X i).ofLp 2 * (X i).ofLp 1 = 0 := hoff 2 1 (by decide)
  obtain ⟨hxp, hxm⟩ := split_both (fun i => (X i).ofLp 0) hx0 hzx0
  obtain ⟨hyp, hym⟩ := split_both (fun i => (X i).ofLp 1) hy0 hzy0
  have hdiff_sq0 : ∑ i : Fin 8, ((X i).ofLp 0 ^ 2 - (X i).ofLp 1 ^ 2) = 0 := by
    rw [Finset.sum_sub_distrib, heq01, sub_self]
  have hdiff_sq_z : ∑ i : Fin 8, (X i).ofLp 2 * ((X i).ofLp 0 ^ 2 - (X i).ofLp 1 ^ 2) = 0 := by
    have h1 := h3 0 0 2
    have h2 := h3 1 1 2
    have ha : ∑ i : Fin 8, (X i).ofLp 2 * (X i).ofLp 0 ^ 2 = 0 := by
      rw [← h1]; refine Finset.sum_congr rfl fun i _ => by ring
    have hb : ∑ i : Fin 8, (X i).ofLp 2 * (X i).ofLp 1 ^ 2 = 0 := by
      rw [← h2]; refine Finset.sum_congr rfl fun i _ => by ring
    calc ∑ i : Fin 8, (X i).ofLp 2 * ((X i).ofLp 0 ^ 2 - (X i).ofLp 1 ^ 2)
        = (∑ i : Fin 8, (X i).ofLp 2 * (X i).ofLp 0 ^ 2) -
          (∑ i : Fin 8, (X i).ofLp 2 * (X i).ofLp 1 ^ 2) := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [ha, hb, sub_zero]
  obtain ⟨hdp, hdm⟩ := split_both (fun i => (X i).ofLp 0 ^ 2 - (X i).ofLp 1 ^ 2) hdiff_sq0 hdiff_sq_z
  have hxy0 : ∑ i : Fin 8, (X i).ofLp 0 * (X i).ofLp 1 = 0 := hoff 0 1 (by decide)
  have hxyz0 : ∑ i : Fin 8, (X i).ofLp 2 * ((X i).ofLp 0 * (X i).ofLp 1) = 0 := by
    have h := h3 0 1 2
    rw [← h]; refine Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨hxyp, hxym⟩ := split_both (fun i => (X i).ofLp 0 * (X i).ofLp 1) hxy0 hxyz0
  let w : Fin 8 → ℂ := fun i => ⟨(X i).ofLp 0 / r, (X i).ofLp 1 / r⟩
  have hsum_lin (S : Finset (Fin 8)) (hx : ∑ i ∈ S, (X i).ofLp 0 = 0)
      (hy : ∑ i ∈ S, (X i).ofLp 1 = 0) : ∑ i ∈ S, w i = 0 := by
    apply Complex.ext
    · simp only [Complex.re_sum, w, Complex.zero_re]
      calc ∑ i ∈ S, (X i).ofLp 0 / r = (∑ i ∈ S, (X i).ofLp 0) / r := (Finset.sum_div S _ r).symm
        _ = 0 := by rw [hx, zero_div]
    · simp only [Complex.im_sum, w, Complex.zero_im]
      calc ∑ i ∈ S, (X i).ofLp 1 / r = (∑ i ∈ S, (X i).ofLp 1) / r := (Finset.sum_div S _ r).symm
        _ = 0 := by rw [hy, zero_div]
  have hsum_sq (S : Finset (Fin 8))
      (hd : ∑ i ∈ S, ((X i).ofLp 0 ^ 2 - (X i).ofLp 1 ^ 2) = 0)
      (hxy : ∑ i ∈ S, (X i).ofLp 0 * (X i).ofLp 1 = 0) :
      ∑ i ∈ S, w i ^ 2 = 0 := by
    have hre : ∑ i ∈ S, (w i ^ 2).re = 0 := by
      have hid : ∀ i : Fin 8, (w i ^ 2).re = ((X i).ofLp 0 ^ 2 - (X i).ofLp 1 ^ 2) / r ^ 2 := by
        intro i
        simp only [w, sq, Complex.mul_re]
        ring
      simp_rw [hid]
      rw [← Finset.sum_div, hd, zero_div]
    have him : ∑ i ∈ S, (w i ^ 2).im = 0 := by
      have hid : ∀ i : Fin 8, (w i ^ 2).im = 2 * ((X i).ofLp 0 * (X i).ofLp 1) / r ^ 2 := by
        intro i
        simp only [w, sq, Complex.mul_im]
        ring
      simp_rw [hid]
      have : (∑ i ∈ S, 2 * ((X i).ofLp 0 * (X i).ofLp 1) / r ^ 2) =
          (2 / r ^ 2) * ∑ i ∈ S, (X i).ofLp 0 * (X i).ofLp 1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, hxy, mul_zero]
    exact Complex.ext (by simpa [Complex.re_sum] using hre) (by simpa [Complex.im_sum] using him)
  refine ⟨hSp_card, hSm_card, hcover, hsum_lin Sp hxp hyp, hsum_lin Sm hxm hym,
    hsum_sq Sp hdp hxyp, hsum_sq Sm hdm hxym⟩

end M326Work
open M326Work

theorem verifiedM326 : M326 := by
  intro X h hconfig hh0 hh1 hcent h3 hz2 hoff heq01
  rcases hconfig with ⟨hinjX, hunitX⟩
  let s := Real.sqrt h
  let r := Real.sqrt (1 - h)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hh0
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = h := Real.sq_sqrt hh0.le
  have hr_sq : r ^ 2 = 1 - h := Real.sq_sqrt (by linarith)
  let Sp : Finset (Fin 8) := Finset.univ.filter (fun i => (X i).ofLp 2 = s)
  let Sm : Finset (Fin 8) := Finset.univ.filter (fun i => (X i).ofLp 2 = -s)
  obtain ⟨hSp_card, hSm_card, hcover, hSp1, hSm1, hSp2, hSm2⟩ :=
    split_layer_coords X h hcent h3 hz2 hoff heq01 hh0 hh1
  let w : Fin 8 → ℂ := fun i => ⟨(X i).ofLp 0 / r, (X i).ofLp 1 / r⟩
  have hw_norm (i : Fin 8) : ‖w i‖ = 1 := by
    have hni : (X i).ofLp 0 ^ 2 + (X i).ofLp 1 ^ 2 + (X i).ofLp 2 ^ 2 = 1 := by
      have h1 := hunitX i
      have h2 : ‖X i‖ ^ 2 = 1 := by rw [h1, one_pow]
      rw [← real_inner_self_eq_norm_sq, inner_eq_sum_fin3, Fin.sum_univ_three] at h2
      linarith [show (X i).ofLp 0 ^ 2 = (X i).ofLp 0 * (X i).ofLp 0 from sq _,
        show (X i).ofLp 1 ^ 2 = (X i).ofLp 1 * (X i).ofLp 1 from sq _,
        show (X i).ofLp 2 ^ 2 = (X i).ofLp 2 * (X i).ofLp 2 from sq _]
    have hnormSq : Complex.normSq (w i) = 1 := by
      have hsum : (X i).ofLp 0 ^ 2 + (X i).ofLp 1 ^ 2 = r ^ 2 := by linarith [hz2 i]
      simp only [Complex.normSq_apply, w, ← sq]
      calc ((X i).ofLp 0 / r) ^ 2 + ((X i).ofLp 1 / r) ^ 2
          = ((X i).ofLp 0 ^ 2 + (X i).ofLp 1 ^ 2) / r ^ 2 := by ring
        _ = r ^ 2 / r ^ 2 := by rw [hsum]
        _ = 1 := div_self (pow_ne_zero 2 hr_pos.ne')
    have h2 : ‖w i‖ ^ 2 = 1 := by rw [Complex.sq_norm, hnormSq]
    exact (sq_eq_one_iff.mp h2).resolve_right (by linarith [norm_nonneg (w i)])
  have hw_xyz (i : Fin 8) : X i = xyz (r * (w i).re) (r * (w i).im) ((X i).ofLp 2) := by
    ext a
    rcases a with ⟨_ | _ | _ | _, ha⟩
    · simp [xyz, w, mul_div_cancel₀ _ hr_pos.ne']
    · simp [xyz, w, mul_div_cancel₀ _ hr_pos.ne']
    · simp [xyz]
    · omega
  let ep : Fin 4 ≃ Sp := (Fintype.equivFinOfCardEq (by simpa using hSp_card)).symm
  let em : Fin 4 ≃ Sm := (Fintype.equivFinOfCardEq (by simpa using hSm_card)).symm
  let u : Fin 4 → ℂ := fun k => w (ep k).1
  let v : Fin 4 → ℂ := fun k => w (em k).1
  have hu1 : u 0 + u 1 + u 2 + u 3 = 0 := by
    rw [← Fin.sum_univ_four]
    have heq := Equiv.sum_comp ep (fun x : Sp => w x.1)
    rw [heq, Finset.sum_coe_sort Sp (fun i => w i)]
    exact hSp1
  have hv1 : v 0 + v 1 + v 2 + v 3 = 0 := by
    rw [← Fin.sum_univ_four]
    have heq := Equiv.sum_comp em (fun x : Sm => w x.1)
    rw [heq, Finset.sum_coe_sort Sm (fun i => w i)]
    exact hSm1
  have hu2 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = 0 := by
    rw [← Fin.sum_univ_four (fun k => u k ^ 2)]
    have heq := Equiv.sum_comp ep (fun x : Sp => w x.1 ^ 2)
    rw [heq, Finset.sum_coe_sort Sp (fun i => w i ^ 2)]
    exact hSp2
  have hv2 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 0 := by
    rw [← Fin.sum_univ_four (fun k => v k ^ 2)]
    have heq := Equiv.sum_comp em (fun x : Sm => w x.1 ^ 2)
    rw [heq, Finset.sum_coe_sort Sm (fun i => w i ^ 2)]
    exact hSm2
  have hu_mem := unit_quartic_mem u (fun k => hw_norm (ep k).1) hu1 hu2
  have hv_mem := unit_quartic_mem v (fun k => hw_norm (em k).1) hv1 hv2
  have hu0_norm : ‖u 0‖ = 1 := hw_norm (ep 0).1
  have hv0_norm : ‖v 0‖ = 1 := hw_norm (em 0).1
  have hu0_sq : (u 0).re ^ 2 + (u 0).im ^ 2 = 1 := by
    have h2 : Complex.normSq (u 0) = 1 := by rw [← Complex.sq_norm, hu0_norm, one_pow]
    simpa [Complex.normSq_apply, sq] using h2
  let w_rel : ℂ := v 0 * starRingEnd ℂ (u 0)
  have hw_rel_norm : ‖w_rel‖ = 1 := by
    rw [norm_mul, Complex.norm_conj, hv0_norm, hu0_norm, mul_one]
  obtain ⟨ζ0, hζ0, hw1_re, hw1_im⟩ := quadrant_shift w_rel
  let w1 : ℂ := w_rel * ζ0
  have hw1_norm : ‖w1‖ = 1 := by
    have hζ0_norm : ‖ζ0‖ = 1 := by
      rcases hζ0 with rfl | rfl | rfl | rfl <;> simp
    rw [norm_mul, hw_rel_norm, hζ0_norm, mul_one]
  have hw_rel_mul : u 0 * w_rel = v 0 := by
    have hu0_mul : u 0 * starRingEnd ℂ (u 0) = 1 := by
      rw [Complex.mul_conj]
      have h2 : Complex.normSq (u 0) = 1 := by rw [← Complex.sq_norm, hu0_norm, one_pow]
      rw [h2]; simp
    calc u 0 * (v 0 * starRingEnd ℂ (u 0)) = v 0 * (u 0 * starRingEnd ℂ (u 0)) := by ring
      _ = v 0 * 1 := by rw [hu0_mul]
      _ = v 0 := mul_one _
  have hw_top (i : Fin 8) (hi : i ∈ Sp) :
      ∃ ζ : ℂ, (ζ = 1 ∨ ζ = Complex.I ∨ ζ = -1 ∨ ζ = -Complex.I) ∧ w i = u 0 * ζ := by
    let k := ep.symm ⟨i, hi⟩
    have hk : (ep k).1 = i := congrArg Subtype.val (ep.apply_symm_apply ⟨i, hi⟩)
    rcases hu_mem k with h | h | h | h
    · exact ⟨1, Or.inl rfl, by rw [← hk]; exact h⟩
    · exact ⟨Complex.I, Or.inr (Or.inl rfl), by rw [← hk]; exact h⟩
    · exact ⟨-1, Or.inr (Or.inr (Or.inl rfl)), by rw [← hk]; exact h⟩
    · exact ⟨-Complex.I, Or.inr (Or.inr (Or.inr rfl)), by rw [← hk]; exact h⟩
  have hζ0_conj : starRingEnd ℂ ζ0 = 1 ∨ starRingEnd ℂ ζ0 = Complex.I ∨
      starRingEnd ℂ ζ0 = -1 ∨ starRingEnd ℂ ζ0 = -Complex.I := root4_conj_mem ζ0 hζ0
  have hζ0_inv : ζ0 * starRingEnd ℂ ζ0 = 1 := by
    rw [Complex.mul_conj]
    have hζ0_norm : ‖ζ0‖ = 1 := by
      rcases hζ0 with rfl | rfl | rfl | rfl <;> simp
    have h2 : Complex.normSq ζ0 = 1 := by rw [← Complex.sq_norm, hζ0_norm, one_pow]
    rw [h2]; simp
  have hw_bot (i : Fin 8) (hi : i ∈ Sm) :
      ∃ ζ : ℂ, (ζ = 1 ∨ ζ = Complex.I ∨ ζ = -1 ∨ ζ = -Complex.I) ∧ w i = u 0 * (w1 * ζ) := by
    let k := em.symm ⟨i, hi⟩
    have hk : (em k).1 = i := congrArg Subtype.val (em.apply_symm_apply ⟨i, hi⟩)
    have hvk : ∃ μ : ℂ, (μ = 1 ∨ μ = Complex.I ∨ μ = -1 ∨ μ = -Complex.I) ∧ v k = v 0 * μ := by
      rcases hv_mem k with h | h | h | h
      · exact ⟨1, Or.inl rfl, h⟩
      · exact ⟨Complex.I, Or.inr (Or.inl rfl), h⟩
      · exact ⟨-1, Or.inr (Or.inr (Or.inl rfl)), h⟩
      · exact ⟨-Complex.I, Or.inr (Or.inr (Or.inr rfl)), h⟩
    obtain ⟨μ, hμ, hvk_eq⟩ := hvk
    refine ⟨starRingEnd ℂ ζ0 * μ, root4_mul_mem _ _ hζ0_conj hμ, ?_⟩
    rw [← hk]
    calc w (em k).1 = v k := rfl
      _ = v 0 * μ := hvk_eq
      _ = (u 0 * w_rel) * μ := by rw [hw_rel_mul]
      _ = u 0 * ((w_rel * ζ0) * (starRingEnd ℂ ζ0 * μ)) := by
          calc (u 0 * w_rel) * μ = u 0 * (w_rel * (ζ0 * starRingEnd ℂ ζ0) * μ) := by
                rw [hζ0_inv, mul_one, mul_assoc]
            _ = u 0 * ((w_rel * ζ0) * (starRingEnd ℂ ζ0 * μ)) := by ring
  let θ0 := Real.arccos w1.re
  obtain ⟨hθ0_0, hθ0_pi2, hcos0, hsin0⟩ := cos_sin_arccos_pair w1 hw1_norm hw1_re hw1_im
  have hw1_eq : w1 = ⟨Real.cos θ0, Real.sin θ0⟩ := Complex.ext hcos0.symm hsin0.symm
  have hr_top : Real.sqrt (1 - s ^ 2) = r := by rw [hs_sq]
  have hr_bot : Real.sqrt (1 - (-s) ^ 2) = r := by rw [neg_sq, hs_sq]
  let Qrot : O := mkRotOrth (u 0).re (u 0).im hu0_sq
  have hQrot (z : ℝ) (ξ : ℂ) : Qrot (xyz (r * ξ.re) (r * ξ.im) z) =
      xyz (r * (u 0 * ξ).re) (r * (u 0 * ξ).im) z := mkRotOrth_apply_cplx (u 0) hu0_norm r z ξ
  have finish_of_range (θ : ℝ) (h0 : 0 ≤ θ) (hpi4 : θ ≤ Real.pi / 4) (Q : O)
      (hreach : ∀ i : Fin 8, ∃ j : Fin 8, Q (squarePair h θ j) = X i) :
      ∃ θ' : ℝ, 0 ≤ θ' ∧ θ' ≤ Real.pi / 4 ∧ shape X = shape (squarePair h θ') := by
    let f : Fin 8 → Fin 8 := fun i => Classical.choose (hreach i)
    have hf_spec (i : Fin 8) : Q (squarePair h θ (f i)) = X i := Classical.choose_spec (hreach i)
    have hf_inj : Function.Injective f := by
      intro i j hij
      apply hinjX
      rw [← hf_spec i, ← hf_spec j, hij]
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩
    let σ : Equiv.Perm (Fin 8) := Equiv.ofBijective f hf_bij
    refine ⟨θ, h0, hpi4, (Sphere.shape_eq_iff X (squarePair h θ)).mpr ⟨Q, σ, fun i => ?_⟩⟩
    exact (hf_spec i).symm
  by_cases hθ : θ0 ≤ Real.pi / 4
  · refine finish_of_range θ0 hθ0_0 hθ Qrot fun i => ?_
    rcases hcover i with hi | hi
    · obtain ⟨ζ, hζ, hwi⟩ := hw_top i hi
      obtain ⟨m, hcosm, hsinm⟩ := root4_to_fin4 ζ hζ
      refine ⟨⟨m.1, by omega⟩, ?_⟩
      have hj_lt : (⟨m.1, by omega⟩ : Fin 8).1 < 4 := m.isLt
      have hsp : squarePair h θ0 ⟨m.1, by omega⟩ = xyz (r * ζ.re) (r * ζ.im) s := by
        simp only [squarePair, hj_lt, ↓reduceIte, polar]
        rw [hr_top]
        change xyz (r * Real.cos ((m.1 : ℝ) * (Real.pi / 2)))
            (r * Real.sin ((m.1 : ℝ) * (Real.pi / 2))) s = xyz (r * ζ.re) (r * ζ.im) s
        rw [hcosm, hsinm]
      have his : (X i).ofLp 2 = s := (Finset.mem_filter.mp hi).2
      rw [hsp, hQrot s ζ, ← hwi, ← his, ← hw_xyz i]
    · obtain ⟨ζ, hζ, hwi⟩ := hw_bot i hi
      obtain ⟨m, hcosm, hsinm⟩ := root4_to_fin4 ζ hζ
      refine ⟨⟨m.1 + 4, by omega⟩, ?_⟩
      have hj_lt : ¬(⟨m.1 + 4, by omega⟩ : Fin 8).1 < 4 := by dsimp; omega
      have hsub : ((((⟨m.1 + 4, by omega⟩ : Fin 8) : ℕ) : ℝ) - 4) = (m.1 : ℝ) := by
        dsimp; push_cast; ring
      have hsp : squarePair h θ0 ⟨m.1 + 4, by omega⟩ =
          xyz (r * (w1 * ζ).re) (r * (w1 * ζ).im) (-s) := by
        simp only [squarePair, hj_lt, ↓reduceIte]
        rw [hsub, add_comm ((m.1 : ℝ) * (Real.pi / 2)) θ0, polar_add_angle, hr_bot]
        have hζ_eq : (⟨Real.cos ((m.1 : ℝ) * (Real.pi / 2)), Real.sin ((m.1 : ℝ) * (Real.pi / 2))⟩ : ℂ) = ζ :=
          Complex.ext hcosm hsinm
        rw [← hw1_eq, hζ_eq]
      have his : (X i).ofLp 2 = -s := (Finset.mem_filter.mp hi).2
      rw [hsp, hQrot (-s) (w1 * ζ), ← hwi, ← his, ← hw_xyz i]
  · let θ1 := Real.pi / 2 - θ0
    have hθ1_0 : 0 ≤ θ1 := by dsimp only [θ1, θ0]; linarith [hθ0_pi2]
    have hθ1_pi4 : θ1 ≤ Real.pi / 4 := by dsimp only [θ1]; linarith
    let Q := mkFlipOrth.trans Qrot
    refine finish_of_range θ1 hθ1_0 hθ1_pi4 Q fun i => ?_
    have hI2 : -(Complex.I * Complex.I) = 1 := by rw [← sq, Complex.I_sq]; ring
    rcases hcover i with hi | hi
    · obtain ⟨ζ, hζ, hwi⟩ := hw_top i hi
      let α := Complex.I * starRingEnd ℂ ζ
      have hα : α = 1 ∨ α = Complex.I ∨ α = -1 ∨ α = -Complex.I :=
        root4_mul_mem _ _ (Or.inr (Or.inl rfl)) (root4_conj_mem ζ hζ)
      obtain ⟨m, hcosm, hsinm⟩ := root4_to_fin4 α hα
      refine ⟨⟨m.1, by omega⟩, ?_⟩
      have hj_lt : (⟨m.1, by omega⟩ : Fin 8).1 < 4 := m.isLt
      have hsp : squarePair h θ1 ⟨m.1, by omega⟩ = xyz (r * α.re) (r * α.im) s := by
        simp only [squarePair, hj_lt, ↓reduceIte, polar]
        rw [hr_top]
        change xyz (r * Real.cos ((m.1 : ℝ) * (Real.pi / 2)))
            (r * Real.sin ((m.1 : ℝ) * (Real.pi / 2))) s = xyz (r * α.re) (r * α.im) s
        rw [hcosm, hsinm]
      have hIα : Complex.I * starRingEnd ℂ α = ζ := by
        calc Complex.I * starRingEnd ℂ (Complex.I * starRingEnd ℂ ζ)
            = Complex.I * ((-Complex.I) * ζ) := by
                rw [map_mul, Complex.conj_I, starRingEnd_self_apply]
          _ = (-(Complex.I * Complex.I)) * ζ := by ring
          _ = 1 * ζ := by rw [hI2]
          _ = ζ := one_mul ζ
      change Qrot (mkFlipOrth (squarePair h θ1 ⟨m.1, by omega⟩)) = X i
      have his : (X i).ofLp 2 = s := (Finset.mem_filter.mp hi).2
      rw [hsp, mkFlipOrth_apply_cplx r s α, hIα, hQrot s ζ, ← hwi, ← his, ← hw_xyz i]
    · obtain ⟨ζ, hζ, hwi⟩ := hw_bot i hi
      let α := starRingEnd ℂ ζ
      have hα : α = 1 ∨ α = Complex.I ∨ α = -1 ∨ α = -Complex.I := root4_conj_mem ζ hζ
      obtain ⟨m, hcosm, hsinm⟩ := root4_to_fin4 α hα
      refine ⟨⟨m.1 + 4, by omega⟩, ?_⟩
      have hj_lt : ¬(⟨m.1 + 4, by omega⟩ : Fin 8).1 < 4 := by dsimp; omega
      have hsub : ((((⟨m.1 + 4, by omega⟩ : Fin 8) : ℕ) : ℝ) - 4) = (m.1 : ℝ) := by
        dsimp; push_cast; ring
      have hw1_rot : (⟨Real.cos θ1, Real.sin θ1⟩ : ℂ) = Complex.I * starRingEnd ℂ w1 := by
        apply Complex.ext
        · change Real.cos (Real.pi / 2 - θ0) = (Complex.I * starRingEnd ℂ w1).re
          rw [Real.cos_pi_div_two_sub, hsin0, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.conj_im]
          ring
        · change Real.sin (Real.pi / 2 - θ0) = (Complex.I * starRingEnd ℂ w1).im
          rw [Real.sin_pi_div_two_sub, hcos0, Complex.mul_im, Complex.I_re, Complex.I_im,
            Complex.conj_re]
          ring
      have hsp : squarePair h θ1 ⟨m.1 + 4, by omega⟩ =
          xyz (r * ((Complex.I * starRingEnd ℂ w1) * α).re)
              (r * ((Complex.I * starRingEnd ℂ w1) * α).im) (-s) := by
        simp only [squarePair, hj_lt, ↓reduceIte]
        rw [hsub, add_comm ((m.1 : ℝ) * (Real.pi / 2)) θ1, polar_add_angle, hr_bot]
        have hα_eq : (⟨Real.cos ((m.1 : ℝ) * (Real.pi / 2)), Real.sin ((m.1 : ℝ) * (Real.pi / 2))⟩ : ℂ) = α :=
          Complex.ext hcosm hsinm
        rw [hw1_rot, hα_eq]
      have hIbw : Complex.I * starRingEnd ℂ ((Complex.I * starRingEnd ℂ w1) * α) = w1 * ζ := by
        calc Complex.I * starRingEnd ℂ ((Complex.I * starRingEnd ℂ w1) * starRingEnd ℂ ζ)
            = Complex.I * ((-Complex.I * w1) * ζ) := by
                rw [map_mul, map_mul, Complex.conj_I, starRingEnd_self_apply, starRingEnd_self_apply]
          _ = (-(Complex.I * Complex.I)) * (w1 * ζ) := by ring
          _ = 1 * (w1 * ζ) := by rw [hI2]
          _ = w1 * ζ := one_mul _
      change Qrot (mkFlipOrth (squarePair h θ1 ⟨m.1 + 4, by omega⟩)) = X i
      have his : (X i).ofLp 2 = -s := (Finset.mem_filter.mp hi).2
      rw [hsp, mkFlipOrth_apply_cplx r (-s) ((Complex.I * starRingEnd ℂ w1) * α), hIbw,
        hQrot (-s) (w1 * ζ), ← hwi, ← his, ← hw_xyz i]

end Sphere.Proofs