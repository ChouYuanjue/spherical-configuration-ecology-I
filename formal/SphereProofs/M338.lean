import SphereTasks.Part3

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

namespace M338Work

private lemma inner_eq_sum_fin3 (x y : E) : ⟪x, y⟫ = ∑ a : Fin 3, x a * y a := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma norm_sq_eq_sum_fin3 (x : E) : ‖x‖ ^ 2 = ∑ a : Fin 3, x a * x a := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_fin3]

private lemma expansion_eq4 (Y : Points 4) (i : Fin 4) :
    Y i = center4 Y + ∑ a : Fin 3, signs4 i a • axis4 Y a := by
  unfold center4 axis4
  simp only [Fin.sum_univ_three, Fin.sum_univ_four, signs4, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  fin_cases i <;> ext d <;> simp <;> ring

private lemma pair_sum_eq4 (Y : Points 4) (i j : Fin 4) (a : Fin 3)
    (hij : i ≠ j) (hs : signs4 i a = signs4 j a) :
    Y i + Y j = (2 : ℝ) • (center4 Y + signs4 i a • axis4 Y a) := by
  unfold center4 axis4
  fin_cases i <;> fin_cases j <;> fin_cases a <;>
    (try exact absurd rfl hij) <;>
    dsimp [signs4] at hs ⊢ <;>
    (try (exfalso; norm_num at hs; done)) <;>
    (ext d; simp [Fin.sum_univ_four]; ring)

private lemma signs4_pos (a : Fin 3) :
    ∃ i j : Fin 4, i ≠ j ∧ signs4 i a = 1 ∧ signs4 j a = 1 := by
  fin_cases a
  · exact ⟨0, 1, by decide, by norm_num [signs4], by norm_num [signs4]⟩
  · exact ⟨0, 2, by decide, by norm_num [signs4], by norm_num [signs4]⟩
  · exact ⟨0, 3, by decide, by norm_num [signs4], by norm_num [signs4]⟩

private lemma signs4_neg (a : Fin 3) :
    ∃ i j : Fin 4, i ≠ j ∧ signs4 i a = -1 ∧ signs4 j a = -1 := by
  fin_cases a
  · exact ⟨2, 3, by decide, by norm_num [signs4], by norm_num [signs4]⟩
  · exact ⟨1, 3, by decide, by norm_num [signs4], by norm_num [signs4]⟩
  · exact ⟨1, 2, by decide, by norm_num [signs4], by norm_num [signs4]⟩

private lemma design2_inner_sq (X : Points 8) (hD : Design2 X) (w : E) :
    ∑ i : Fin 8, ⟪w, X i⟫ ^ 2 = (8 / 3 : ℝ) * ‖w‖ ^ 2 := by
  have hframe := hD.2
  have hw : ∀ i : Fin 8, ⟪w, X i⟫ = ∑ a : Fin 3, w a * X i a := by
    intro i; exact inner_eq_sum_fin3 w (X i)
  simp_rw [hw]
  calc
    ∑ i : Fin 8, (∑ a : Fin 3, w a * X i a) ^ 2
        = ∑ i : Fin 8, ∑ a : Fin 3, ∑ b : Fin 3,
            (w a * X i a) * (w b * X i b) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
    _ = ∑ a : Fin 3, ∑ b : Fin 3,
            w a * w b * (∑ i : Fin 8, X i a * X i b) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
    _ = ∑ a : Fin 3, ∑ b : Fin 3,
            w a * w b * (if a = b then (8 / 3 : ℝ) else 0) := by
          simp_rw [hframe]
    _ = (8 / 3 : ℝ) * ∑ a : Fin 3, (w a * w a) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single a]
          · simp only [↓reduceIte]; ring
          · intro b _ hba; simp [hba.symm]
          · intro ha; exact absurd (Finset.mem_univ a) ha
    _ = (8 / 3 : ℝ) * ‖w‖ ^ 2 := by
          rw [norm_sq_eq_sum_fin3]

private lemma layer_inner_sq (Y : Points 4) (w : E) :
    ∑ i : Fin 4, ⟪w, Y i⟫ ^ 2
      = 4 * ⟪w, center4 Y⟫ ^ 2 + 4 * ∑ a : Fin 3, ⟪w, axis4 Y a⟫ ^ 2 := by
  have hinner : ∀ i : Fin 4, ⟪w, Y i⟫ =
      ⟪w, center4 Y⟫ + ∑ a : Fin 3, signs4 i a * ⟪w, axis4 Y a⟫ := by
    intro i
    rw [expansion_eq4 Y i]
    simp [inner_add_right, inner_sum, inner_smul_right]
  simp_rw [hinner]
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, signs4,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, pow_two]
  ring

private lemma layer_axes_sum (hM307 : M307) (Y : Points 4) (r : ℝ)
    (hY : ∀ i, ‖Y i‖ = r) :
    ∑ a : Fin 3, aLen Y a = r ^ 2 - ‖center4 Y‖ ^ 2 := by
  have hm := hM307 Y r hY
  have hns := hm.2.1
  simp only [aLen]
  linarith

private lemma axes_gram_sum (hM307 : M307) (Y : Points 4) (r : ℝ)
    (hY : ∀ i, ‖Y i‖ = r) :
    ∑ a : Fin 3, ∑ b : Fin 3, (⟪axis4 Y a, axis4 Y b⟫) ^ 2
      = ∑ a : Fin 3, (aLen Y a) ^ 2 + 2 * betaSum Y := by
  have hm := hM307 Y r hY
  have h01 : ⟪axis4 Y 0, axis4 Y 1⟫ = -beta4 Y 2 := by
    have h := hm.2.2.1 2 0 1 (by decide) (by decide) (by decide)
    simpa [beta4] using h
  have h02 : ⟪axis4 Y 0, axis4 Y 2⟫ = -beta4 Y 1 := by
    have h := hm.2.2.1 1 0 2 (by decide) (by decide) (by decide)
    simpa [beta4] using h
  have h12 : ⟪axis4 Y 1, axis4 Y 2⟫ = -beta4 Y 0 := by
    have h := hm.2.2.1 0 1 2 (by decide) (by decide) (by decide)
    simpa [beta4] using h
  have h10 : ⟪axis4 Y 1, axis4 Y 0⟫ = -beta4 Y 2 := by
    rw [real_inner_comm, h01]
  have h20 : ⟪axis4 Y 2, axis4 Y 0⟫ = -beta4 Y 1 := by
    rw [real_inner_comm, h02]
  have h21 : ⟪axis4 Y 2, axis4 Y 1⟫ = -beta4 Y 0 := by
    rw [real_inner_comm, h12]
  have hdiag : ∀ a : Fin 3, ⟪axis4 Y a, axis4 Y a⟫ = aLen Y a := by
    intro a
    rw [real_inner_self_eq_norm_sq]
    rfl
  simp only [Fin.sum_univ_three]
  rw [hdiag 0, hdiag 1, hdiag 2, h01, h10, h02, h20, h12, h21]
  simp only [betaSum, Fin.sum_univ_three]
  ring

private lemma sum_fin8_split (f : Fin 8 → ℝ) :
    ∑ i : Fin 8, f i =
      (∑ i : Fin 4, f (Fin.castAdd 4 i)) + (∑ i : Fin 4, f (Fin.natAdd 4 i)) := by
  simp [Fin.sum_univ_eight, Fin.sum_univ_four]
  ring

private lemma scaled_layer_inner_sq (X : Points 8) (Y : Points 4)
    (σ : Equiv.Perm (Fin 8))
    (hσ : ∀ i : Fin 4, Y i = Real.sqrt 3 • X (σ (Fin.castAdd 4 i))) (w : E) :
    ∑ i : Fin 4, ⟪w, Y i⟫ ^ 2 =
      3 * ∑ i : Fin 4, ⟪w, X (σ (Fin.castAdd 4 i))⟫ ^ 2 := by
  have hterm : ∀ i : Fin 4, ⟪w, Y i⟫ ^ 2 =
      3 * ⟪w, X (σ (Fin.castAdd 4 i))⟫ ^ 2 := by
    intro i
    rw [hσ i, inner_smul_right, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  simp_rw [hterm]
  rw [Finset.mul_sum]

private lemma scaled_layer_inner_sq_nat (X : Points 8) (Z : Points 4)
    (σ : Equiv.Perm (Fin 8))
    (hσ : ∀ i : Fin 4, Z i = Real.sqrt 3 • X (σ (Fin.natAdd 4 i))) (w : E) :
    ∑ i : Fin 4, ⟪w, Z i⟫ ^ 2 =
      3 * ∑ i : Fin 4, ⟪w, X (σ (Fin.natAdd 4 i))⟫ ^ 2 := by
  have hterm : ∀ i : Fin 4, ⟪w, Z i⟫ ^ 2 =
      3 * ⟪w, X (σ (Fin.natAdd 4 i))⟫ ^ 2 := by
    intro i
    rw [hσ i, inner_smul_right, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  simp_rw [hterm]
  rw [Finset.mul_sum]

private lemma frame_identity (X : Points 8) (Y Z : Points 4) (h : ℝ)
    (hcap : capped8 X) (hnorm4 : normalizedFour X Y Z h) (w : E) :
    2 * ⟪w, center4 Y⟫ ^ 2 + (∑ a : Fin 3, ⟪w, axis4 Y a⟫ ^ 2) +
      (∑ b : Fin 3, ⟪w, axis4 Z b⟫ ^ 2) = 2 * ‖w‖ ^ 2 := by
  rcases hnorm4 with ⟨⟨σ, hσY, hσZ⟩, hcY, hcZ⟩
  have hD : Design2 X := hcap.1.2
  have hdesign := design2_inner_sq X hD w
  have hY := scaled_layer_inner_sq X Y σ hσY w
  have hZ := scaled_layer_inner_sq_nat X Z σ hσZ w
  have htot : ∑ i : Fin 8, ⟪w, X i⟫ ^ 2 =
      (∑ i : Fin 4, ⟪w, X (σ (Fin.castAdd 4 i))⟫ ^ 2) +
        (∑ i : Fin 4, ⟪w, X (σ (Fin.natAdd 4 i))⟫ ^ 2) := by
    calc
      ∑ i : Fin 8, ⟪w, X i⟫ ^ 2
          = ∑ i : Fin 8, ⟪w, X (σ i)⟫ ^ 2 := by
            simpa using (Equiv.sum_comp σ (fun i : Fin 8 => ⟪w, X i⟫ ^ 2)).symm
      _ = _ := sum_fin8_split (fun i : Fin 8 => ⟪w, X (σ i)⟫ ^ 2)
  have hYl := layer_inner_sq Y w
  have hZl := layer_inner_sq Z w
  have hZc : ⟪w, center4 Z⟫ = -⟪w, center4 Y⟫ := by
    rw [hcZ, inner_neg_right]
  have hsum : (∑ i : Fin 4, ⟪w, Y i⟫ ^ 2) + (∑ i : Fin 4, ⟪w, Z i⟫ ^ 2)
      = 8 * ‖w‖ ^ 2 := by
    calc
      (∑ i : Fin 4, ⟪w, Y i⟫ ^ 2) + (∑ i : Fin 4, ⟪w, Z i⟫ ^ 2)
          = 3 * (∑ i : Fin 4, ⟪w, X (σ (Fin.castAdd 4 i))⟫ ^ 2)
              + 3 * (∑ i : Fin 4, ⟪w, X (σ (Fin.natAdd 4 i))⟫ ^ 2) := by
            rw [hY, hZ]
      _ = 3 * ((∑ i : Fin 4, ⟪w, X (σ (Fin.castAdd 4 i))⟫ ^ 2)
              + (∑ i : Fin 4, ⟪w, X (σ (Fin.natAdd 4 i))⟫ ^ 2)) := by ring
      _ = 3 * (∑ i : Fin 8, ⟪w, X i⟫ ^ 2) := by rw [← htot]
      _ = 8 * ‖w‖ ^ 2 := by
            rw [hdesign]; ring
  have hZl' : ∑ i : Fin 4, ⟪w, Z i⟫ ^ 2 =
      4 * ⟪w, center4 Y⟫ ^ 2 + 4 * ∑ b : Fin 3, ⟪w, axis4 Z b⟫ ^ 2 := by
    rw [hZl, hZc]
    ring
  nlinarith [hsum, hYl, hZl']

private lemma betaSum_total (X : Points 8) (Y Z : Points 4) (h : ℝ)
    (hcap : capped8 X) (hnorm4 : normalizedFour X Y Z h) :
    betaSum Y + betaSum Z = 2 * (1 - h) * h := by
  rcases hnorm4 with ⟨⟨σ, hσY, hσZ⟩, hcY, hcZ⟩
  have hf := frame_identity X Y Z h hcap ⟨⟨σ, hσY, hσZ⟩, hcY, hcZ⟩ (center4 Y)
  have hbY : (∑ a : Fin 3, ⟪center4 Y, axis4 Y a⟫ ^ 2) = betaSum Y := rfl
  have hbZ : (∑ b : Fin 3, ⟪center4 Y, axis4 Z b⟫ ^ 2) = betaSum Z := by
    unfold betaSum beta4
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hcZ, inner_neg_left]
    ring
  have hcc : ⟪center4 Y, center4 Y⟫ = h := by
    rw [real_inner_self_eq_norm_sq, hcY]
  rw [hbY, hbZ, hcc] at hf
  nlinarith [hf]

private lemma cross_sq_sum_Y (hM307 : M307) (X : Points 8) (Y Z : Points 4) (h : ℝ)
    (hcap : capped8 X) (hnorm4 : normalizedFour X Y Z h)
    (hYnorm : ∀ i, ‖Y i‖ = Real.sqrt 3) :
    (∑ a : Fin 3, ∑ b : Fin 3, ⟪axis4 Y a, axis4 Z b⟫ ^ 2)
      = 2 * (∑ a : Fin 3, aLen Y a) - (∑ a : Fin 3, (aLen Y a) ^ 2)
        - 4 * betaSum Y := by
  rcases hnorm4 with ⟨⟨σ, hσY, hσZ⟩, hcY, hcZ⟩
  have hf_unfold : ∀ a : Fin 3,
      ∑ b : Fin 3, ⟪axis4 Y a, axis4 Z b⟫ ^ 2
        = 2 * aLen Y a - 2 * beta4 Y a ^ 2
          - ∑ a' : Fin 3, ⟪axis4 Y a, axis4 Y a'⟫ ^ 2 := by
    intro a
    have hf := frame_identity X Y Z h hcap ⟨⟨σ, hσY, hσZ⟩, hcY, hcZ⟩ (axis4 Y a)
    have hu : ⟪axis4 Y a, center4 Y⟫ = beta4 Y a := by
      rw [real_inner_comm]
      rfl
    have hlen : ‖axis4 Y a‖ ^ 2 = aLen Y a := rfl
    rw [hu, hlen] at hf
    linarith
  have hgram := axes_gram_sum hM307 Y (Real.sqrt 3) hYnorm
  calc
    (∑ a : Fin 3, ∑ b : Fin 3, ⟪axis4 Y a, axis4 Z b⟫ ^ 2)
        = ∑ a : Fin 3, (2 * aLen Y a - 2 * beta4 Y a ^ 2
            - ∑ a' : Fin 3, ⟪axis4 Y a, axis4 Y a'⟫ ^ 2) := by
          exact Finset.sum_congr rfl fun a _ => hf_unfold a
    _ = (∑ a : Fin 3, (2 * aLen Y a - 2 * beta4 Y a ^ 2))
          - (∑ a : Fin 3, ∑ a' : Fin 3, ⟪axis4 Y a, axis4 Y a'⟫ ^ 2) := by
          rw [Finset.sum_sub_distrib]
    _ = 2 * (∑ a : Fin 3, aLen Y a) - 2 * betaSum Y
          - (∑ a : Fin 3, (aLen Y a) ^ 2 + 2 * betaSum Y) := by
          rw [hgram]
          congr 1
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          rfl
    _ = 2 * (∑ a : Fin 3, aLen Y a) - (∑ a : Fin 3, (aLen Y a) ^ 2)
          - 4 * betaSum Y := by ring

private lemma cross_sq_sum_Z (hM307 : M307) (X : Points 8) (Y Z : Points 4) (h : ℝ)
    (hcap : capped8 X) (hnorm4 : normalizedFour X Y Z h)
    (hZnorm : ∀ i, ‖Z i‖ = Real.sqrt 3) :
    (∑ b : Fin 3, ∑ a : Fin 3, ⟪axis4 Z b, axis4 Y a⟫ ^ 2)
      = 2 * (∑ b : Fin 3, aLen Z b) - (∑ b : Fin 3, (aLen Z b) ^ 2)
        - 4 * betaSum Z := by
  rcases hnorm4 with ⟨⟨σ, hσY, hσZ⟩, hcY, hcZ⟩
  have hf_unfold : ∀ b : Fin 3,
      ∑ a : Fin 3, ⟪axis4 Z b, axis4 Y a⟫ ^ 2
        = 2 * aLen Z b - 2 * beta4 Z b ^ 2
          - ∑ b' : Fin 3, ⟪axis4 Z b, axis4 Z b'⟫ ^ 2 := by
    intro b
    have hf := frame_identity X Y Z h hcap ⟨⟨σ, hσY, hσZ⟩, hcY, hcZ⟩ (axis4 Z b)
    have hu : ⟪axis4 Z b, center4 Y⟫ = -beta4 Z b := by
      rw [real_inner_comm]
      unfold beta4
      rw [hcZ, inner_neg_left]
      ring
    have hlen : ‖axis4 Z b‖ ^ 2 = aLen Z b := rfl
    rw [hu, hlen] at hf
    have hsq : (-beta4 Z b) ^ 2 = beta4 Z b ^ 2 := by ring
    rw [hsq] at hf
    linarith
  have hgram := axes_gram_sum hM307 Z (Real.sqrt 3) hZnorm
  calc
    (∑ b : Fin 3, ∑ a : Fin 3, ⟪axis4 Z b, axis4 Y a⟫ ^ 2)
        = ∑ b : Fin 3, (2 * aLen Z b - 2 * beta4 Z b ^ 2
            - ∑ b' : Fin 3, ⟪axis4 Z b, axis4 Z b'⟫ ^ 2) := by
          exact Finset.sum_congr rfl fun b _ => hf_unfold b
    _ = (∑ b : Fin 3, (2 * aLen Z b - 2 * beta4 Z b ^ 2))
          - (∑ b : Fin 3, ∑ b' : Fin 3, ⟪axis4 Z b, axis4 Z b'⟫ ^ 2) := by
          rw [Finset.sum_sub_distrib]
    _ = 2 * (∑ b : Fin 3, aLen Z b) - 2 * betaSum Z
          - (∑ b : Fin 3, (aLen Z b) ^ 2 + 2 * betaSum Z) := by
          rw [hgram]
          congr 1
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          rfl
    _ = 2 * (∑ b : Fin 3, aLen Z b) - (∑ b : Fin 3, (aLen Z b) ^ 2)
          - 4 * betaSum Z := by ring

private lemma lengthDeviation_eq (Y : Points 4) (h : ℝ)
    (hsum : ∑ i : Fin 3, aLen Y i = 3 - h) :
    lengthDeviation Y h 2 = (∑ i : Fin 3, (aLen Y i) ^ 2) - (3 - h) ^ 2 / 3 := by
  unfold lengthDeviation
  simp only [Fin.sum_univ_three]
  have hsum' : aLen Y 0 + aLen Y 1 + aLen Y 2 = 3 - h := by
    simpa [Fin.sum_univ_three] using hsum
  calc
    (aLen Y 0 - (3 - h) / 3) ^ 2 + (aLen Y 1 - (3 - h) / 3) ^ 2 +
        (aLen Y 2 - (3 - h) / 3) ^ 2
      = (aLen Y 0 ^ 2 + aLen Y 1 ^ 2 + aLen Y 2 ^ 2)
        - 2 * ((3 - h) / 3) * (aLen Y 0 + aLen Y 1 + aLen Y 2)
        + 3 * ((3 - h) / 3) ^ 2 := by ring
    _ = (aLen Y 0 ^ 2 + aLen Y 1 ^ 2 + aLen Y 2 ^ 2) - (3 - h) ^ 2 / 3 := by
      rw [hsum']; field_simp; ring

private lemma lengthDeviation_identity (hM307 : M307) (X : Points 8) (Y Z : Points 4) (h : ℝ)
    (hcap : capped8 X) (hnorm4 : normalizedFour X Y Z h)
    (hYnorm : ∀ i, ‖Y i‖ = Real.sqrt 3)
    (hZnorm : ∀ i, ‖Z i‖ = Real.sqrt 3) :
    lengthDeviation Y h 2 + 4 * betaSum Y =
      lengthDeviation Z h 2 + 4 * betaSum Z := by
  rcases hnorm4 with ⟨⟨σ, hσY, hσZ⟩, hcY, hcZ⟩
  have hnorm4' : normalizedFour X Y Z h := ⟨⟨σ, hσY, hσZ⟩, hcY, hcZ⟩
  have hsumY := layer_axes_sum hM307 Y (Real.sqrt 3) hYnorm
  have hsumZ := layer_axes_sum hM307 Z (Real.sqrt 3) hZnorm
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hcY] at hsumY
  have hcZn : ‖center4 Z‖ ^ 2 = h := by
    rw [hcZ, norm_neg, hcY]
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hcZn] at hsumZ
  have hSY := cross_sq_sum_Y hM307 X Y Z h hcap hnorm4' hYnorm
  have hSZ := cross_sq_sum_Z hM307 X Y Z h hcap hnorm4' hZnorm
  have hcomm : (∑ a : Fin 3, ∑ b : Fin 3, ⟪axis4 Y a, axis4 Z b⟫ ^ 2)
      = (∑ b : Fin 3, ∑ a : Fin 3, ⟪axis4 Z b, axis4 Y a⟫ ^ 2) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [real_inner_comm]
  have heq : 2 * (∑ a : Fin 3, aLen Y a) - (∑ a : Fin 3, (aLen Y a) ^ 2)
        - 4 * betaSum Y
      = 2 * (∑ b : Fin 3, aLen Z b) - (∑ b : Fin 3, (aLen Z b) ^ 2)
        - 4 * betaSum Z := by
    rw [← hSY, ← hSZ, hcomm]
  rw [lengthDeviation_eq Y h hsumY, lengthDeviation_eq Z h hsumZ]
  nlinarith [heq, hsumY, hsumZ]

private def mixEmb (p q r s : Fin 4) : Fin 4 → Fin 8 :=
  ![Fin.castAdd 4 p, Fin.castAdd 4 q, Fin.natAdd 4 r, Fin.natAdd 4 s]

private lemma mixEmb_injective {p q r s : Fin 4} (hpq : p ≠ q) (hrs : r ≠ s) :
    Function.Injective (mixEmb p q r s) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp [mixEmb] at hij ⊢ <;>
    try (have hv := congrArg Fin.val hij <;> simp [Fin.castAdd, Fin.natAdd, Fin.val_natAdd,
      Fin.val_castAdd] at hv)
  all_goals first
    | exact absurd hij (by decide)
    | (apply Fin.castAdd_inj.mp hij)
    | (apply Fin.natAdd_inj.mp hij)
    | omega

private lemma mixed_height_le (X : Points 8) (Y Z : Points 4) (h : ℝ)
    (hbest : bestLayers X Y Z h)
    (i j : Fin 3) (p q r s : Fin 4) (hpq : p ≠ q) (hrs : r ≠ s)
    (hspq : signs4 p i = signs4 q i) (hsrs : signs4 r j = signs4 s j) :
    (1 / 4 : ℝ) * ‖signs4 p i • axis4 Y i + signs4 r j • axis4 Z j‖ ^ 2 ≤ h := by
  rcases hbest with ⟨hcap, hbh, hnorm4, hsY, hsZ⟩
  rcases hnorm4 with ⟨⟨σ, hσY, hσZ⟩, hcY, hcZ⟩
  let I : Finset (Fin 8) :=
    Finset.univ.image (σ ∘ mixEmb p q r s)
  have hinj : Function.Injective (σ ∘ mixEmb p q r s) :=
    σ.injective.comp (mixEmb_injective hpq hrs)
  have hI : I ∈ fourSubsets := by
    rw [fourSubsets, Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    dsimp [I]
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hsumX : ∑ t ∈ I, X t =
      X (σ (Fin.castAdd 4 p)) + X (σ (Fin.castAdd 4 q)) +
        X (σ (Fin.natAdd 4 r)) + X (σ (Fin.natAdd 4 s)) := by
    dsimp [I]
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    simp [mixEmb, Function.comp_apply, Fin.sum_univ_four]
  have hpY := pair_sum_eq4 Y p q i hpq hspq
  have hpZ := pair_sum_eq4 Z r s j hrs hsrs
  have hvec : Y p + Y q + Z r + Z s =
      (2 : ℝ) • (signs4 p i • axis4 Y i + signs4 r j • axis4 Z j) := by
    calc
      Y p + Y q + Z r + Z s = (Y p + Y q) + (Z r + Z s) := by abel
      _ = (2 : ℝ) • (center4 Y + signs4 p i • axis4 Y i) +
            (2 : ℝ) • (center4 Z + signs4 r j • axis4 Z j) := by rw [hpY, hpZ]
      _ = (2 : ℝ) • ((center4 Y + signs4 p i • axis4 Y i) +
            (center4 Z + signs4 r j • axis4 Z j)) := by rw [← smul_add]
      _ = (2 : ℝ) • (signs4 p i • axis4 Y i + signs4 r j • axis4 Z j) := by
            rw [hcZ]; abel
  have hsumYZ : Y p + Y q + Z r + Z s = Real.sqrt 3 • (∑ t ∈ I, X t) := by
    rw [hsumX]
    simp only [hσY p, hσY q, hσZ r, hσZ s, smul_add]
  have hnorm1 : ‖Y p + Y q + Z r + Z s‖ ^ 2 = 3 * ‖∑ t ∈ I, X t‖ ^ 2 := by
    rw [hsumYZ, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 3),
      mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hnorm2 : ‖Y p + Y q + Z r + Z s‖ ^ 2 =
      4 * ‖signs4 p i • axis4 Y i + signs4 r j • axis4 Z j‖ ^ 2 := by
    rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
    ring
  have hsumXsq : ‖∑ t ∈ I, X t‖ ^ 2 =
      (4 / 3 : ℝ) * ‖signs4 p i • axis4 Y i + signs4 r j • axis4 Z j‖ ^ 2 := by
    nlinarith [hnorm1, hnorm2]
  have hfour : fourHeight X I =
      (1 / 4 : ℝ) * ‖signs4 p i • axis4 Y i + signs4 r j • axis4 Z j‖ ^ 2 := by
    unfold fourHeight
    rw [hsumXsq]
    ring
  have hle := hbh.2 I hI
  rwa [hfour] at hle

private lemma cross_axis_bound (X : Points 8) (Y Z : Points 4) (h : ℝ)
    (hbest : bestLayers X Y Z h) :
    ∀ i j : Fin 3,
      |⟪axis4 Y i, axis4 Z j⟫| ≤ 2 * h - (aLen Y i + aLen Z j) / 2 := by
  intro i j
  obtain ⟨p, q, hpq, hsp, hsq⟩ := signs4_pos i
  obtain ⟨r, s, hrs, hsr, hss⟩ := signs4_pos j
  have hplus_le := mixed_height_le X Y Z h hbest i j p q r s hpq hrs
    (by rw [hsp, hsq]) (by rw [hsr, hss])
  have hplus : ⟪axis4 Y i, axis4 Z j⟫ ≤
      2 * h - (aLen Y i + aLen Z j) / 2 := by
    simp only [hsp, hsr, one_smul] at hplus_le
    rw [norm_add_sq_real] at hplus_le
    simp only [aLen] at hplus_le ⊢
    linarith
  obtain ⟨r', s', hr's', hsr', hss'⟩ := signs4_neg j
  have hminus_le := mixed_height_le X Y Z h hbest i j p q r' s' hpq hr's'
    (by rw [hsp, hsq]) (by rw [hsr', hss'])
  have hminus : -⟪axis4 Y i, axis4 Z j⟫ ≤
      2 * h - (aLen Y i + aLen Z j) / 2 := by
    simp only [hsp, hsr', one_smul, neg_smul, one_smul] at hminus_le
    have hsub : axis4 Y i + -axis4 Z j = axis4 Y i - axis4 Z j := by abel
    rw [hsub, norm_sub_sq_real] at hminus_le
    simp only [aLen] at hminus_le ⊢
    linarith
  refine abs_le.mpr ⟨?_, hplus⟩
  linarith

private lemma sum_Y_eq (Y : Points 4) :
    ∑ k : Fin 4, Y k = (4 : ℝ) • center4 Y := by
  unfold center4
  rw [smul_smul]
  norm_num

private def swapEmb (i j : Fin 4) : Fin 4 → Fin 8 :=
  fun k => if k = i then Fin.natAdd 4 j else Fin.castAdd 4 k

private lemma swapEmb_injective (i j : Fin 4) : Function.Injective (swapEmb i j) := by
  intro k l hkl
  by_cases hk : k = i <;> by_cases hl : l = i
  · rw [hk, hl]
  · exfalso
    have hv := congrArg Fin.val hkl
    simp [swapEmb, hk, hl, Fin.castAdd, Fin.natAdd, Fin.val_natAdd] at hv
    omega
  · exfalso
    have hv := congrArg Fin.val hkl
    simp [swapEmb, hk, hl, Fin.castAdd, Fin.natAdd, Fin.val_natAdd] at hv
    omega
  · simp [swapEmb, hk, hl] at hkl
    exact Fin.castAdd_inj.mp hkl

private lemma swap_height_le (X : Points 8) (Y Z : Points 4) (h : ℝ)
    (hbest : bestLayers X Y Z h) (i j : Fin 4) :
    ‖(4 : ℝ) • center4 Y - Y i + Z j‖ ^ 2 ≤ 16 * h := by
  rcases hbest with ⟨hcap, hbh, hnorm4, hsY, hsZ⟩
  rcases hnorm4 with ⟨⟨σ, hσY, hσZ⟩, hcY, hcZ⟩
  let I : Finset (Fin 8) := Finset.univ.image (σ ∘ swapEmb i j)
  have hinj : Function.Injective (σ ∘ swapEmb i j) :=
    σ.injective.comp (swapEmb_injective i j)
  have hI : I ∈ fourSubsets := by
    rw [fourSubsets, Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    dsimp [I]
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hsumX : ∑ t ∈ I, X t = ∑ k : Fin 4, X (σ (swapEmb i j k)) := by
    dsimp [I]
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    simp [Function.comp_apply]
  have hterm : ∀ k : Fin 4, Real.sqrt 3 • X (σ (swapEmb i j k)) =
      (if k = i then Z j else Y k) := by
    intro k
    by_cases hk : k = i
    · subst hk
      simp only [↓reduceIte, swapEmb, if_true]
      exact (hσZ j).symm
    · simp only [hk, ↓reduceIte]
      have hs : swapEmb i j k = Fin.castAdd 4 k := by
        simp [swapEmb, hk]
      rw [hs]
      exact (hσY k).symm
  have hsumYZ : Real.sqrt 3 • (∑ t ∈ I, X t) =
      ∑ k : Fin 4, (if k = i then Z j else Y k) := by
    rw [hsumX, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => hterm k
  have h1 : ∑ k : Fin 4, (if k = i then Z j else Y k)
      = (∑ k ∈ Finset.univ.erase i, Y k) + Z j := by
    rw [← Finset.sum_erase_add (s := Finset.univ)
      (f := fun k : Fin 4 => if k = i then Z j else Y k) (a := i) (Finset.mem_univ i)]
    have hleft : (∑ k ∈ Finset.univ.erase i, (if k = i then Z j else Y k))
        = ∑ k ∈ Finset.univ.erase i, Y k := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' : x ≠ i := by simpa using hx
      simp [hx']
    rw [hleft]
    simp
  have hite : ∑ k : Fin 4, (if k = i then Z j else Y k) =
      (4 : ℝ) • center4 Y - Y i + Z j := by
    rw [h1, Finset.sum_erase_eq_sub (Finset.mem_univ i), sum_Y_eq]
  have hsum_eq : Real.sqrt 3 • (∑ t ∈ I, X t) =
      (4 : ℝ) • center4 Y - Y i + Z j := by
    rw [hsumYZ, hite]
  have hnorm : ‖(4 : ℝ) • center4 Y - Y i + Z j‖ ^ 2 =
      3 * ‖∑ t ∈ I, X t‖ ^ 2 := by
    rw [← hsum_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 3),
      mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hfour : fourHeight X I =
      ‖(4 : ℝ) • center4 Y - Y i + Z j‖ ^ 2 / 16 := by
    unfold fourHeight
    have hsq : ‖∑ t ∈ I, X t‖ ^ 2 =
        ‖(4 : ℝ) • center4 Y - Y i + Z j‖ ^ 2 / 3 := by
      linarith [hnorm]
    rw [hsq]
    ring
  have hle := hbh.2 I hI
  rw [hfour] at hle
  linarith

private lemma norm_swap_sq (c y z : E) :
    ‖(4 : ℝ) • c - y + z‖ ^ 2 =
      16 * ‖c‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2
        - 8 * ⟪c, y⟫ + 8 * ⟪c, z⟫ - 2 * ⟪y, z⟫ := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
    mul_pow, inner_smul_left, inner_smul_right, conj_trivial, inner_sub_left,
    inner_add_left, inner_add_right, inner_sub_right]
  ring

private lemma inner_YZ_le_one (X : Points 8) (Y Z : Points 4) (h : ℝ)
    (hbest : bestLayers X Y Z h) (i j : Fin 4) :
    ⟪Y i, Z j⟫ ≤ 1 := by
  rcases hbest with ⟨hcap, hbh, hnorm4, hsY, hsZ⟩
  rcases hnorm4 with ⟨⟨σ, hσY, hσZ⟩, hcY, hcZ⟩
  have hmax := hcap.2
  have ha_ne : σ (Fin.castAdd 4 i) ≠ σ (Fin.natAdd 4 j) := by
    intro hEq
    have h' := σ.injective hEq
    have hv := congrArg Fin.val h'
    simp [Fin.castAdd, Fin.natAdd, Fin.val_natAdd] at hv
    omega
  have hX : ⟪X (σ (Fin.castAdd 4 i)), X (σ (Fin.natAdd 4 j))⟫ ≤ 1 / 3 := by
    rcases lt_or_gt_of_ne ha_ne with hlt | hgt
    · exact hmax _ _ hlt
    · rw [real_inner_comm]
      exact hmax _ _ hgt
  rw [hσY i, hσZ j]
  simp only [inner_smul_left, inner_smul_right, conj_trivial]
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := by
    rw [← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [← mul_assoc, hs]
  linarith

private lemma swap_lower_bound (X : Points 8) (Y Z : Points 4) (h : ℝ)
    (hbest : bestLayers X Y Z h) :
    ∀ i j : Fin 4, 4 ≤ 8 * (⟪center4 Y, Y i⟫ + ⟪center4 Z, Z j⟫) := by
  intro i j
  rcases hbest with ⟨hcap, hbh, hnorm4, hsY, hsZ⟩
  rcases hnorm4 with ⟨⟨σ, hσY, hσZ⟩, hcY, hcZ⟩
  have hbest' : bestLayers X Y Z h := ⟨hcap, hbh, ⟨⟨σ, hσY, hσZ⟩, hcY, hcZ⟩, hsY, hsZ⟩
  have hle := swap_height_le X Y Z h hbest' i j
  have hns := norm_swap_sq (center4 Y) (Y i) (Z j)
  have hunit : UnitPoints X := hcap.1.1.2
  have hYi : ‖Y i‖ ^ 2 = 3 := by
    rw [hσY i, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 3),
      mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hunit _, one_pow, mul_one]
  have hZj : ‖Z j‖ ^ 2 = 3 := by
    rw [hσZ j, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 3),
      mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hunit _, one_pow, mul_one]
  have hinner := inner_YZ_le_one X Y Z h hbest' i j
  have hkey : 6 - 2 * ⟪Y i, Z j⟫ ≤
      8 * (⟪center4 Y, Y i⟫ + ⟪center4 Z, Z j⟫) := by
    rw [hcZ, inner_neg_left]
    nlinarith [hle, hns, hcY, hYi, hZj]
  have hdist : 4 ≤ 6 - 2 * ⟪Y i, Z j⟫ := by linarith
  linarith

end M338Work
open M338Work

theorem verifiedM338 (hM307 : M307) : M338 := by
  intro X Y Z h hbest
  rcases hbest with ⟨hcap, hbh, hnorm4, hsY, hsZ⟩
  rcases hnorm4 with ⟨⟨σ, hσY, hσZ⟩, hcY, hcZ⟩
  have hnorm4' : normalizedFour X Y Z h := ⟨⟨σ, hσY, hσZ⟩, hcY, hcZ⟩
  have hbest' : bestLayers X Y Z h := ⟨hcap, hbh, hnorm4', hsY, hsZ⟩
  have hunit : UnitPoints X := hcap.1.1.2
  have hYnorm : ∀ i : Fin 4, ‖Y i‖ = Real.sqrt 3 := by
    intro i
    rw [hσY i, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 3),
      hunit _, mul_one]
  have hZnorm : ∀ i : Fin 4, ‖Z i‖ = Real.sqrt 3 := by
    intro i
    rw [hσZ i, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 3),
      hunit _, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact betaSum_total X Y Z h hcap hnorm4'
  · exact lengthDeviation_identity hM307 X Y Z h hcap hnorm4' hYnorm hZnorm
  · exact cross_axis_bound X Y Z h hbest'
  · exact swap_lower_bound X Y Z h hbest'

end Sphere.Proofs

