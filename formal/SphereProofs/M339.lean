import SphereTasks.Part3

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

set_option maxHeartbeats 800000

namespace M339Work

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

private lemma axis_cross_eq (Y : Points 4) (r : ℝ) (hY : ∀ i, ‖Y i‖ = r)
    (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    ⟪axis4 Y j, axis4 Y k⟫ = -beta4 Y i := by
  have hnormsq (l : Fin 4) : ⟪Y l, Y l⟫ = r ^ 2 := by
    rw [real_inner_self_eq_norm_sq, hY l]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    (try (exfalso; first | exact hij (by decide) | exact hjk (by decide) | exact hki (by decide))) <;>
    (dsimp [center4, axis4, signs4, beta4]
     simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
       Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
       inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
       one_smul, neg_smul, inner_neg_left, inner_neg_right,
       hnormsq 0, hnormsq 1, hnormsq 2, hnormsq 3,
       real_inner_comm (Y 1) (Y 0), real_inner_comm (Y 2) (Y 0), real_inner_comm (Y 3) (Y 0),
       real_inner_comm (Y 2) (Y 1), real_inner_comm (Y 3) (Y 1), real_inner_comm (Y 3) (Y 2)]
     ring)

private lemma axes_gram_sum (Y : Points 4) (r : ℝ) (hY : ∀ i, ‖Y i‖ = r) :
    ∑ a : Fin 3, ∑ b : Fin 3, (⟪axis4 Y a, axis4 Y b⟫) ^ 2
      = ∑ a : Fin 3, (aLen Y a) ^ 2 + 2 * betaSum Y := by
  have h01 : ⟪axis4 Y 0, axis4 Y 1⟫ = -beta4 Y 2 :=
    axis_cross_eq Y r hY 2 0 1 (by decide) (by decide) (by decide)
  have h02 : ⟪axis4 Y 0, axis4 Y 2⟫ = -beta4 Y 1 :=
    axis_cross_eq Y r hY 1 0 2 (by decide) (by decide) (by decide)
  have h12 : ⟪axis4 Y 1, axis4 Y 2⟫ = -beta4 Y 0 :=
    axis_cross_eq Y r hY 0 1 2 (by decide) (by decide) (by decide)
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

private lemma scaled_layer_inner_sq (W : Points 8) (Y : Points 4) (hY : ∀ i : Fin 4, Y i = Real.sqrt 3 • W (Fin.castAdd 4 i)) (w : E) :
    ∑ i : Fin 4, ⟪w, Y i⟫ ^ 2 =
      3 * ∑ i : Fin 4, ⟪w, W (Fin.castAdd 4 i)⟫ ^ 2 := by
  have hterm : ∀ i : Fin 4, ⟪w, Y i⟫ ^ 2 =
      3 * ⟪w, W (Fin.castAdd 4 i)⟫ ^ 2 := by
    intro i
    rw [hY i, inner_smul_right, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  simp_rw [hterm]
  rw [Finset.mul_sum]

private lemma scaled_layer_inner_sq_nat (W : Points 8) (Z : Points 4) (hZ : ∀ i : Fin 4, Z i = Real.sqrt 3 • W (Fin.natAdd 4 i)) (w : E) :
    ∑ i : Fin 4, ⟪w, Z i⟫ ^ 2 =
      3 * ∑ i : Fin 4, ⟪w, W (Fin.natAdd 4 i)⟫ ^ 2 := by
  have hterm : ∀ i : Fin 4, ⟪w, Z i⟫ ^ 2 =
      3 * ⟪w, W (Fin.natAdd 4 i)⟫ ^ 2 := by
    intro i
    rw [hZ i, inner_smul_right, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  simp_rw [hterm]
  rw [Finset.mul_sum]

private lemma frame_identity (W : Points 8) (Y Z : Points 4) (h : ℝ)
    (hD : Design2 W)
    (hY : ∀ i : Fin 4, Y i = Real.sqrt 3 • W (Fin.castAdd 4 i))
    (hZ : ∀ i : Fin 4, Z i = Real.sqrt 3 • W (Fin.natAdd 4 i))
    (hcZ : center4 Z = -center4 Y) (w : E) :
    2 * ⟪w, center4 Y⟫ ^ 2 + (∑ a : Fin 3, ⟪w, axis4 Y a⟫ ^ 2) +
      (∑ b : Fin 3, ⟪w, axis4 Z b⟫ ^ 2) = 2 * ‖w‖ ^ 2 := by
  have hdesign := design2_inner_sq W hD w
  have hY' := scaled_layer_inner_sq W Y hY w
  have hZ' := scaled_layer_inner_sq_nat W Z hZ w
  have htot : ∑ i : Fin 8, ⟪w, W i⟫ ^ 2 =
      (∑ i : Fin 4, ⟪w, W (Fin.castAdd 4 i)⟫ ^ 2) +
        (∑ i : Fin 4, ⟪w, W (Fin.natAdd 4 i)⟫ ^ 2) :=
    sum_fin8_split (fun i => ⟪w, W i⟫ ^ 2)
  have hYl := layer_inner_sq Y w
  have hZl := layer_inner_sq Z w
  have hZc : ⟪w, center4 Z⟫ = -⟪w, center4 Y⟫ := by
    rw [hcZ, inner_neg_right]
  have hsum : (∑ i : Fin 4, ⟪w, Y i⟫ ^ 2) + (∑ i : Fin 4, ⟪w, Z i⟫ ^ 2)
      = 8 * ‖w‖ ^ 2 := by
    calc
      (∑ i : Fin 4, ⟪w, Y i⟫ ^ 2) + (∑ i : Fin 4, ⟪w, Z i⟫ ^ 2)
          = 3 * (∑ i : Fin 4, ⟪w, W (Fin.castAdd 4 i)⟫ ^ 2)
              + 3 * (∑ i : Fin 4, ⟪w, W (Fin.natAdd 4 i)⟫ ^ 2) := by
            rw [hY', hZ']
      _ = 3 * ((∑ i : Fin 4, ⟪w, W (Fin.castAdd 4 i)⟫ ^ 2)
              + (∑ i : Fin 4, ⟪w, W (Fin.natAdd 4 i)⟫ ^ 2)) := by ring
      _ = 3 * (∑ i : Fin 8, ⟪w, W i⟫ ^ 2) := by rw [← htot]
      _ = 8 * ‖w‖ ^ 2 := by
            rw [hdesign]; ring
  have hZl' : ∑ i : Fin 4, ⟪w, Z i⟫ ^ 2 =
      4 * ⟪w, center4 Y⟫ ^ 2 + 4 * ∑ b : Fin 3, ⟪w, axis4 Z b⟫ ^ 2 := by
    rw [hZl, hZc]
    ring
  nlinarith [hsum, hYl, hZl']

private lemma layer_axes_sum (Y : Points 4) (r : ℝ) (hY : ∀ i, ‖Y i‖ = r) :
    ‖center4 Y‖ ^ 2 + ∑ a : Fin 3, aLen Y a = r ^ 2 := by
  have hnormsq (k : Fin 4) : ⟪Y k, Y k⟫ = r ^ 2 := by
    rw [real_inner_self_eq_norm_sq, hY k]
  change ‖center4 Y‖ ^ 2 + ∑ a : Fin 3, ‖axis4 Y a‖ ^ 2 = r ^ 2
  rw [← real_inner_self_eq_norm_sq (center4 Y)]
  simp_rw [← real_inner_self_eq_norm_sq (axis4 Y _)]
  dsimp [center4, axis4, signs4]
  simp only [Fin.sum_univ_three, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons,
    inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, conj_trivial,
    hnormsq 0, hnormsq 1, hnormsq 2, hnormsq 3,
    real_inner_comm (Y 1) (Y 0), real_inner_comm (Y 2) (Y 0), real_inner_comm (Y 3) (Y 0),
    real_inner_comm (Y 2) (Y 1), real_inner_comm (Y 3) (Y 1), real_inner_comm (Y 3) (Y 2)]
  ring

private lemma axes_gram_row (Y : Points 4) (r : ℝ) (hY : ∀ i, ‖Y i‖ = r) (i : Fin 3) :
    ∑ a : Fin 3, (⟪axis4 Y i, axis4 Y a⟫) ^ 2
      = (aLen Y i) ^ 2 + (betaSum Y - beta4 Y i ^ 2) := by
  have h01 : ⟪axis4 Y 0, axis4 Y 1⟫ = -beta4 Y 2 :=
    axis_cross_eq Y r hY 2 0 1 (by decide) (by decide) (by decide)
  have h02 : ⟪axis4 Y 0, axis4 Y 2⟫ = -beta4 Y 1 :=
    axis_cross_eq Y r hY 1 0 2 (by decide) (by decide) (by decide)
  have h12 : ⟪axis4 Y 1, axis4 Y 2⟫ = -beta4 Y 0 :=
    axis_cross_eq Y r hY 0 1 2 (by decide) (by decide) (by decide)
  have h10 : ⟪axis4 Y 1, axis4 Y 0⟫ = -beta4 Y 2 := by rw [real_inner_comm, h01]
  have h20 : ⟪axis4 Y 2, axis4 Y 0⟫ = -beta4 Y 1 := by rw [real_inner_comm, h02]
  have h21 : ⟪axis4 Y 2, axis4 Y 1⟫ = -beta4 Y 0 := by rw [real_inner_comm, h12]
  have hdiag : ∀ a : Fin 3, ⟪axis4 Y a, axis4 Y a⟫ = aLen Y a := by
    intro a; rw [real_inner_self_eq_norm_sq]; rfl
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    (simp only [Fin.sum_univ_three, hdiag, h01, h10, h02, h20, h12, h21, betaSum]; ring)

private lemma cross_row_Y (W : Points 8) (Y Z : Points 4) (h : ℝ)
    (hD : Design2 W)
    (hYeq : ∀ i : Fin 4, Y i = Real.sqrt 3 • W (Fin.castAdd 4 i))
    (hZeq : ∀ i : Fin 4, Z i = Real.sqrt 3 • W (Fin.natAdd 4 i))
    (hcZ : center4 Z = -center4 Y)
    (hYnorm : ∀ i, ‖Y i‖ = Real.sqrt 3) (i : Fin 3) :
    ∑ b : Fin 3, (⟪axis4 Y i, axis4 Z b⟫) ^ 2
      = 2 * aLen Y i - (aLen Y i) ^ 2 - betaSum Y - beta4 Y i ^ 2 := by
  have hf := frame_identity W Y Z h hD hYeq hZeq hcZ (axis4 Y i)
  have hu : ⟪axis4 Y i, center4 Y⟫ = beta4 Y i := by
    rw [real_inner_comm]; rfl
  have hlen : ‖axis4 Y i‖ ^ 2 = aLen Y i := rfl
  rw [hu, hlen] at hf
  have hrow := axes_gram_row Y (Real.sqrt 3) hYnorm i
  linarith

private lemma cross_row_Z (W : Points 8) (Y Z : Points 4) (h : ℝ)
    (hD : Design2 W)
    (hYeq : ∀ i : Fin 4, Y i = Real.sqrt 3 • W (Fin.castAdd 4 i))
    (hZeq : ∀ i : Fin 4, Z i = Real.sqrt 3 • W (Fin.natAdd 4 i))
    (hcZ : center4 Z = -center4 Y)
    (hZnorm : ∀ i, ‖Z i‖ = Real.sqrt 3) (j : Fin 3) :
    ∑ i : Fin 3, (⟪axis4 Y i, axis4 Z j⟫) ^ 2
      = 2 * aLen Z j - (aLen Z j) ^ 2 - betaSum Z - beta4 Z j ^ 2 := by
  have hf := frame_identity W Y Z h hD hYeq hZeq hcZ (axis4 Z j)
  have hu : ⟪axis4 Z j, center4 Y⟫ = -beta4 Z j := by
    rw [real_inner_comm]
    unfold beta4
    rw [hcZ, inner_neg_left]
    ring
  have hlen : ‖axis4 Z j‖ ^ 2 = aLen Z j := rfl
  rw [hu, hlen] at hf
  have hsq : (-beta4 Z j) ^ 2 = beta4 Z j ^ 2 := by ring
  rw [hsq] at hf
  have hrow := axes_gram_row Z (Real.sqrt 3) hZnorm j
  have hcomm : (∑ i : Fin 3, (⟪axis4 Y i, axis4 Z j⟫) ^ 2)
      = ∑ a : Fin 3, (⟪axis4 Z j, axis4 Y a⟫) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm]
  rw [hcomm]
  linarith

private lemma lengthDev_eq2 (A : Fin 3 → ℝ) (s : ℝ) (hA : ∑ i, A i = s) :
    ∑ i : Fin 3, (A i - s / 3) ^ 2 = (∑ i : Fin 3, (A i) ^ 2) - s ^ 2 / 3 := by
  simp only [Fin.sum_univ_three] at hA ⊢
  rw [← hA]
  ring

private lemma lengthDev_eq3 (A : Fin 3 → ℝ) (s : ℝ) (hA : ∑ i, A i = s) :
    ∑ i : Fin 3, (A i - s / 3) ^ 3
      = (∑ i : Fin 3, (A i) ^ 3) - s * (∑ i : Fin 3, (A i) ^ 2) + 2 * s ^ 3 / 9 := by
  simp only [Fin.sum_univ_three] at hA ⊢
  rw [← hA]
  ring

private lemma sum_fin3_fin3_add (a b : Fin 3 → ℝ) :
    ∑ i : Fin 3, ∑ j : Fin 3, (a i + b j)
      = 3 * (∑ i, a i) + 3 * (∑ j, b j) := by
  simp only [Fin.sum_univ_three]
  ring

private lemma sum_fin3_fin3_add_sq (a b : Fin 3 → ℝ) :
    ∑ i : Fin 3, ∑ j : Fin 3, (a i + b j) ^ 2
      = 3 * (∑ i, (a i) ^ 2) + 3 * (∑ j, (b j) ^ 2)
        + 2 * (∑ i, a i) * (∑ j, b j) := by
  simp only [Fin.sum_univ_three]
  ring

private lemma sum_fin3_fin3_add_cube (a b : Fin 3 → ℝ) :
    ∑ i : Fin 3, ∑ j : Fin 3, (a i + b j) ^ 3
      = 3 * (∑ i, (a i) ^ 3) + 3 * (∑ j, (b j) ^ 3)
        + 3 * (∑ i, (a i) ^ 2) * (∑ j, b j)
        + 3 * (∑ i, a i) * (∑ j, (b j) ^ 2) := by
  simp only [Fin.sum_univ_three]
  ring

private lemma sum_D_mul_Ksq (a b : Fin 3 → ℝ) (K : Fin 3 → Fin 3 → ℝ) :
    ∑ i : Fin 3, ∑ j : Fin 3, (a i + b j) * K i j ^ 2
      = (∑ i : Fin 3, a i * (∑ j : Fin 3, K i j ^ 2))
        + (∑ j : Fin 3, b j * (∑ i : Fin 3, K i j ^ 2)) := by
  calc
    ∑ i : Fin 3, ∑ j : Fin 3, (a i + b j) * K i j ^ 2
        = ∑ i : Fin 3, (∑ j : Fin 3, a i * K i j ^ 2
            + ∑ j : Fin 3, b j * K i j ^ 2) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
    _ = (∑ i : Fin 3, ∑ j : Fin 3, a i * K i j ^ 2)
          + (∑ i : Fin 3, ∑ j : Fin 3, b j * K i j ^ 2) := by
          rw [Finset.sum_add_distrib]
    _ = (∑ i : Fin 3, a i * (∑ j : Fin 3, K i j ^ 2))
          + (∑ j : Fin 3, b j * (∑ i : Fin 3, K i j ^ 2)) := by
          congr 1
          · refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]

private lemma zpm1 (D K : ℝ) :
    (D + 2 * K) / 4 + (D - 2 * K) / 4 = D / 2 := by ring
private lemma zpm2 (D K : ℝ) :
    ((D + 2 * K) / 4) ^ 2 + ((D - 2 * K) / 4) ^ 2
      = (D ^ 2 + 4 * K ^ 2) / 8 := by ring
private lemma zpm3 (D K : ℝ) :
    ((D + 2 * K) / 4) ^ 3 + ((D - 2 * K) / 4) ^ 3
      = (D ^ 3 + 12 * D * K ^ 2) / 32 := by ring

private lemma wlog_perm_aux (X : Points 8) (σ : Equiv.Perm (Fin 8)) :
    (∀ i, ‖X i‖ = 1) → (∑ i, X i = 0) →
    (∀ a b : Fin 3, (∑ i, X i a * X i b) = if a = b then (8:ℝ)/3 else 0) →
    (∀ i, ‖X (σ i)‖ = 1) ∧ (∑ i, X (σ i) = 0) ∧
    (∀ a b : Fin 3, (∑ i, X (σ i) a * X (σ i) b) = if a = b then (8:ℝ)/3 else 0) := by
  intro hunit hcent hframe
  refine ⟨fun i => hunit (σ i), ?_, ?_⟩
  · calc ∑ i, X (σ i) = ∑ i, X i := Equiv.sum_comp σ (fun i => X i)
      _ = 0 := hcent
  · intro a b
    calc ∑ i, X (σ i) a * X (σ i) b = ∑ i, X i a * X i b :=
          Equiv.sum_comp σ (fun i => X i a * X i b)
      _ = if a = b then (8:ℝ)/3 else 0 := hframe a b

private def sign2 : Fin 2 → ℝ := ![1, -1]

private def pairFinset : Fin 3 → Fin 2 → Finset (Fin 4) :=
  ![![{0, 1}, {2, 3}], ![{0, 2}, {1, 3}], ![{0, 3}, {1, 2}]]

private lemma pairFinset_card (i : Fin 3) (b : Fin 2) :
    (pairFinset i b).card = 2 := by
  fin_cases i <;> fin_cases b <;> decide

private lemma mem_pairFinset (i : Fin 3) (b : Fin 2) (p : Fin 4) :
    p ∈ pairFinset i b ↔ signs4 p i = sign2 b := by
  fin_cases i <;> fin_cases b <;> fin_cases p <;>
    norm_num [pairFinset, sign2, signs4]

private lemma sum_signs_pairFinset (i : Fin 3) (b : Fin 2) (a : Fin 3) :
    ∑ p ∈ pairFinset i b, signs4 p a = if a = i then 2 * sign2 b else 0 := by
  fin_cases i <;> fin_cases b <;> fin_cases a <;>
    norm_num [pairFinset, sign2, signs4, Fin.sum_univ_four]

private lemma pairFinset_injective :
    Function.Injective (fun ib : Fin 3 × Fin 2 => pairFinset ib.1 ib.2) := by
  intro a b h
  fin_cases a <;> fin_cases b <;>
    first | rfl | exact absurd h (by decide)

private lemma pairFinset_surjective (P : Finset (Fin 4)) (hP : P.card = 2) :
    ∃ ib : Fin 3 × Fin 2, P = pairFinset ib.1 ib.2 := by
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hP
  fin_cases p <;> fin_cases q <;>
    (try exact absurd rfl hpq) <;> decide

private def cast4 : Fin 4 → Fin 8 := Fin.castAdd 4
private def nat4 : Fin 4 → Fin 8 := Fin.natAdd 4

private lemma cast4_inj : Function.Injective cast4 := fun _ _ h => Fin.castAdd_inj.mp h
private lemma nat4_inj : Function.Injective nat4 := fun _ _ h => (Fin.natAdd_inj 4).mp h

private def I0 : Finset (Fin 8) := Finset.univ.image cast4
private def J0 : Finset (Fin 8) := Finset.univ.image nat4

private lemma card_I0 : I0.card = 4 := by
  unfold I0
  rw [Finset.card_image_of_injective]
  · simp
  · exact cast4_inj

private lemma card_J0 : J0.card = 4 := by
  unfold J0
  rw [Finset.card_image_of_injective]
  · simp
  · exact nat4_inj

private lemma mem_I0_iff (i : Fin 8) : i ∈ I0 ↔ i.val < 4 := by
  unfold I0
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, rfl⟩; simp [cast4, Fin.castAdd]
  · intro hi
    refine ⟨⟨i.val, hi⟩, ?_⟩
    ext; simp [cast4, Fin.castAdd]

private lemma mem_J0_iff (i : Fin 8) : i ∈ J0 ↔ 4 ≤ i.val := by
  unfold J0
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, rfl⟩; simp [nat4, Fin.natAdd]
  · intro hi
    refine ⟨⟨i.val - 4, by omega⟩, ?_⟩
    ext; simp [nat4, Fin.natAdd]; omega

private def swapSubset (p q : Fin 4) : Finset (Fin 8) :=
  insert (nat4 q) (I0.erase (cast4 p))

private lemma mem_swapSubset (p q : Fin 4) (x : Fin 8) :
    x ∈ swapSubset p q ↔
      (x ∈ I0 ∧ x ≠ cast4 p) ∨ x = nat4 q := by
  unfold swapSubset
  rw [Finset.mem_insert, Finset.mem_erase]
  tauto

private lemma swapSubset_card (p q : Fin 4) : (swapSubset p q).card = 4 := by
  unfold swapSubset
  have hnot : nat4 q ∉ I0.erase (cast4 p) := by
    intro hx
    rw [Finset.mem_erase] at hx
    have hI := (mem_I0_iff _).mp hx.2
    simp [nat4, Fin.natAdd] at hI
  rw [Finset.card_insert_of_notMem hnot]
  rw [Finset.card_erase_of_mem]
  · rw [card_I0]
  · exact (mem_I0_iff _).mpr (by simp [cast4, Fin.castAdd])

private lemma swapSubset_mem_fourSubsets (p q : Fin 4) :
    swapSubset p q ∈ fourSubsets := by
  rw [fourSubsets, Finset.mem_powersetCard]
  exact ⟨Finset.subset_univ _, swapSubset_card p q⟩

private def doubleSubset (i : Fin 3) (b : Fin 2) (j : Fin 3) (c : Fin 2) : Finset (Fin 8) :=
  ((pairFinset i b).image (cast4)) ∪
    ((pairFinset j c).image (nat4))

private lemma doubleSubset_card (i : Fin 3) (b : Fin 2) (j : Fin 3) (c : Fin 2) :
    (doubleSubset i b j c).card = 4 := by
  unfold doubleSubset
  have hdisj : Disjoint ((pairFinset i b).image (cast4))
      ((pairFinset j c).image (nat4)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨q, hq, hqeq⟩
    have hv := congrArg Fin.val hqeq
    simp [cast4, nat4, Fin.castAdd, Fin.natAdd] at hv
    omega
  rw [Finset.card_union_of_disjoint hdisj]
  rw [Finset.card_image_of_injective _ cast4_inj]
  rw [Finset.card_image_of_injective _ nat4_inj]
  rw [pairFinset_card, pairFinset_card]

private lemma doubleSubset_mem_fourSubsets (i : Fin 3) (b : Fin 2) (j : Fin 3) (c : Fin 2) :
    doubleSubset i b j c ∈ fourSubsets := by
  rw [fourSubsets, Finset.mem_powersetCard]
  exact ⟨Finset.subset_univ _, doubleSubset_card i b j c⟩

private lemma doubleSubset_inter_I0 (i : Fin 3) (b : Fin 2) (j : Fin 3) (c : Fin 2) :
    (doubleSubset i b j c) ∩ I0 = (pairFinset i b).image (cast4) := by
  ext x
  unfold doubleSubset
  simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨h | h, hI⟩
    · exact h
    · rcases h with ⟨q, hq, rfl⟩
      have : ¬ (nat4 q).val < 4 := by simp [nat4, Fin.natAdd]
      exact absurd ((mem_I0_iff _).mp hI) this
  · rintro ⟨p, hp, rfl⟩
    refine ⟨Or.inl ⟨p, hp, rfl⟩, ?_⟩
    exact (mem_I0_iff _).mpr (by simp [cast4, Fin.castAdd])

private lemma doubleSubset_inter_J0 (i : Fin 3) (b : Fin 2) (j : Fin 3) (c : Fin 2) :
    (doubleSubset i b j c) ∩ J0 = (pairFinset j c).image (nat4) := by
  ext x
  unfold doubleSubset
  simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨h | h, hJ⟩
    · rcases h with ⟨p, hp, rfl⟩
      have : ¬ 4 ≤ (cast4 p).val := by simp [cast4, Fin.castAdd]
      exact absurd ((mem_J0_iff _).mp hJ) this
    · exact h
  · rintro ⟨q, hq, rfl⟩
    refine ⟨Or.inr ⟨q, hq, rfl⟩, ?_⟩
    exact (mem_J0_iff _).mpr (by simp [nat4, Fin.natAdd])

private lemma card_inter_I0 (I : Finset (Fin 8)) (hI : I ∈ fourSubsets) :
    (I ∩ I0).card + (I ∩ J0).card = 4 := by
  have hsub : I ⊆ I0 ∪ J0 := by
    intro x hx
    by_cases h : x.val < 4
    · exact Finset.mem_union.mpr (Or.inl ((mem_I0_iff x).mpr h))
    · exact Finset.mem_union.mpr (Or.inr ((mem_J0_iff x).mpr (by omega)))
  have hcardI : I.card = 4 := by simpa [fourSubsets] using hI
  have hdisj : Disjoint I0 J0 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (mem_I0_iff x).mp hx1
    have h2 := (mem_J0_iff x).mp hx2
    omega
  have hunion : (I ∩ I0) ∪ (I ∩ J0) = I := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hx
      have hx' := hsub hx
      rcases Finset.mem_union.mp hx' with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  have hdisj' : Disjoint (I ∩ I0) (I ∩ J0) :=
    hdisj.mono (Finset.inter_subset_right) (Finset.inter_subset_right)
  have hc := Finset.card_union_of_disjoint hdisj'
  rw [hunion, hcardI] at hc
  omega

private lemma compl_mem_fourSubsets (I : Finset (Fin 8)) (hI : I ∈ fourSubsets) :
    Iᶜ ∈ fourSubsets := by
  rw [fourSubsets, Finset.mem_powersetCard] at hI ⊢
  have hcard : I.card = 4 := hI.2
  refine ⟨Finset.subset_univ _, ?_⟩
  rw [Finset.card_compl, Fintype.card_fin, hcard]

private lemma fourHeight_compl (W : Points 8) (hcent : ∑ i, W i = 0)
    (I : Finset (Fin 8)) :
    fourHeight W Iᶜ = fourHeight W I := by
  unfold fourHeight
  have hsum : ∑ i ∈ Iᶜ, W i = -(∑ i ∈ I, W i) := by
    have htot : (∑ i ∈ Iᶜ, W i) + (∑ i ∈ I, W i) = ∑ i : Fin 8, W i := by
      rw [Finset.sum_compl_add_sum]
    rw [hcent] at htot
    exact eq_neg_of_add_eq_zero_left htot
  rw [hsum, norm_neg]

private lemma I0_compl_eq_J0 : I0ᶜ = J0 := by
  ext x
  simp only [Finset.mem_compl, mem_I0_iff, mem_J0_iff]
  omega

private lemma disjoint_I0_J0 : Disjoint I0 J0 := by
  rw [Finset.disjoint_left]
  intro x h1 h2
  have := (mem_I0_iff x).mp h1
  have := (mem_J0_iff x).mp h2
  omega

private lemma mem_I0_fourSubsets : I0 ∈ fourSubsets := by
  rw [fourSubsets, Finset.mem_powersetCard]
  exact ⟨Finset.subset_univ _, card_I0⟩

private lemma mem_J0_fourSubsets : J0 ∈ fourSubsets := by
  rw [← I0_compl_eq_J0]
  exact compl_mem_fourSubsets I0 mem_I0_fourSubsets

private lemma swapSubset_inter_I0 (p q : Fin 4) :
    swapSubset p q ∩ I0 = I0.erase (cast4 p) := by
  ext x
  rw [Finset.mem_inter, mem_swapSubset]
  constructor
  · rintro ⟨h | h, hI⟩
    · rw [Finset.mem_erase]; exact ⟨h.2, h.1⟩
    · exfalso
      rw [h] at hI
      have hx := (mem_I0_iff _).mp hI
      simp [nat4, Fin.natAdd] at hx
  · intro hx
    rw [Finset.mem_erase] at hx
    exact ⟨Or.inl ⟨hx.2, hx.1⟩, hx.2⟩

private lemma swapSubset_inter_J0 (p q : Fin 4) :
    swapSubset p q ∩ J0 = {nat4 q} := by
  ext x
  rw [Finset.mem_inter, mem_swapSubset]
  simp only [Finset.mem_singleton]
  constructor
  · rintro ⟨h | h, hJ⟩
    · exfalso
      have h1 := (mem_I0_iff x).mp h.1
      have h2 := (mem_J0_iff x).mp hJ
      omega
    · exact h
  · intro hx
    subst hx
    refine ⟨Or.inr rfl, ?_⟩
    exact (mem_J0_iff _).mpr (by simp [nat4, Fin.natAdd])

private lemma card_swap_inter_I0 (p q : Fin 4) : (swapSubset p q ∩ I0).card = 3 := by
  rw [swapSubset_inter_I0]
  rw [Finset.card_erase_of_mem]
  · rw [card_I0]
  · exact (mem_I0_iff _).mpr (by simp [cast4, Fin.castAdd])

private lemma card_compl_swap_inter_I0 (p q : Fin 4) : ((swapSubset p q)ᶜ ∩ I0).card = 1 := by
  have heq : (swapSubset p q)ᶜ ∩ I0 = I0 \ (swapSubset p q ∩ I0) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_compl, Finset.mem_sdiff]
    tauto
  rw [heq, Finset.card_sdiff, Finset.inter_assoc, Finset.inter_self, card_swap_inter_I0, card_I0]

private lemma doubleSubset_inter_I0_card (i : Fin 3) (b : Fin 2) (j : Fin 3) (c : Fin 2) :
    (doubleSubset i b j c ∩ I0).card = 2 := by
  rw [doubleSubset_inter_I0]
  rw [Finset.card_image_of_injective _ cast4_inj]
  exact pairFinset_card i b

private lemma doubleSubset_inter_J0_card (i : Fin 3) (b : Fin 2) (j : Fin 3) (c : Fin 2) :
    (doubleSubset i b j c ∩ J0).card = 2 := by
  rw [doubleSubset_inter_J0]
  rw [Finset.card_image_of_injective _ nat4_inj]
  exact pairFinset_card j c

private lemma card_I0_compl_inter_I0 : I0ᶜ ∩ I0 = ∅ := by
  ext x
  simp

private lemma swapSubset_injective {p p' q q' : Fin 4}
    (h : swapSubset p q = swapSubset p' q') : p = p' ∧ q = q' := by
  constructor
  · have hI := congrArg (fun S => S ∩ I0) h
    simp only [swapSubset_inter_I0] at hI
    by_contra hne
    have hmem : cast4 p ∈ I0.erase (cast4 p) := by
      rw [hI, Finset.mem_erase]
      exact ⟨fun hc => hne (cast4_inj hc), (mem_I0_iff _).mpr (by simp [cast4, Fin.castAdd])⟩
    rw [Finset.mem_erase] at hmem
    exact hmem.1 rfl
  · have hJ := congrArg (fun S => S ∩ J0) h
    simp only [swapSubset_inter_J0] at hJ
    have hmem : nat4 q = nat4 q' := by
      have h1 : nat4 q ∈ ({nat4 q'} : Finset (Fin 8)) := by
        rw [← hJ]; simp
      simpa using h1
    exact nat4_inj hmem

private lemma doubleSubset_injective {i i' : Fin 3} {b b' : Fin 2} {j j' : Fin 3} {c c' : Fin 2}
    (h : doubleSubset i b j c = doubleSubset i' b' j' c') :
    i = i' ∧ b = b' ∧ j = j' ∧ c = c' := by
  have hI := congrArg (fun S => S ∩ I0) h
  rw [doubleSubset_inter_I0, doubleSubset_inter_I0] at hI
  have hpair : pairFinset i b = pairFinset i' b' := by
    ext p
    have hm := Finset.ext_iff.mp hI (cast4 p)
    simpa [Finset.mem_image, cast4_inj.eq_iff] using hm
  have hJ := congrArg (fun S => S ∩ J0) h
  rw [doubleSubset_inter_J0, doubleSubset_inter_J0] at hJ
  have hpairJ : pairFinset j c = pairFinset j' c' := by
    ext p
    have hm := Finset.ext_iff.mp hJ (nat4 p)
    simpa [Finset.mem_image, nat4_inj.eq_iff] using hm
  have h1 : (i, b) = (i', b') := pairFinset_injective hpair
  have h2 : (j, c) = (j', c') := pairFinset_injective hpairJ
  exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1, congrArg Prod.fst h2, congrArg Prod.snd h2⟩

private abbrev EnumDom :=
  Unit ⊕ (Unit ⊕ ((Fin 4 × Fin 4) ⊕ ((Fin 4 × Fin 4) ⊕ (Fin 3 × Fin 2 × Fin 3 × Fin 2))))

private def enumSubset : EnumDom → Finset (Fin 8)
  | Sum.inl _ => I0
  | Sum.inr (Sum.inl _) => I0ᶜ
  | Sum.inr (Sum.inr (Sum.inl (p, q))) => swapSubset p q
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, q)))) => (swapSubset p q)ᶜ
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, b, j, c)))) => doubleSubset i b j c

private def kEnum : EnumDom → ℕ
  | Sum.inl _ => 4
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr (Sum.inl _)) => 3
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => 2

private lemma enumSubset_k (x : EnumDom) :
    (enumSubset x ∩ I0).card = kEnum x := by
  rcases x with u | x1
  · cases u; simp [enumSubset, kEnum, card_I0]
  rcases x1 with u | x2
  · cases u
    simp only [enumSubset, kEnum]
    rw [card_I0_compl_inter_I0, Finset.card_empty]
  rcases x2 with pq | x3
  · simp [enumSubset, kEnum, card_swap_inter_I0]
  rcases x3 with pq | ibjc
  · simp [enumSubset, kEnum, card_compl_swap_inter_I0]
  · simp [enumSubset, kEnum, doubleSubset_inter_I0_card]

private lemma enumSubset_mem (x : EnumDom) : enumSubset x ∈ fourSubsets := by
  rcases x with u | x1
  · cases u; exact mem_I0_fourSubsets
  rcases x1 with u | x2
  · cases u
    simp only [enumSubset]
    rw [I0_compl_eq_J0]
    exact mem_J0_fourSubsets
  rcases x2 with pq | x3
  · exact swapSubset_mem_fourSubsets pq.1 pq.2
  rcases x3 with pq | ibjc
  · exact compl_mem_fourSubsets _ (swapSubset_mem_fourSubsets pq.1 pq.2)
  · exact doubleSubset_mem_fourSubsets ibjc.1 ibjc.2.1 ibjc.2.2.1 ibjc.2.2.2

private lemma enumSubset_injective : Function.Injective enumSubset := by
  intro x y hxy
  have hk : kEnum x = kEnum y := by
    rw [← enumSubset_k x, ← enumSubset_k y, hxy]
  rcases x with u | x1
  · cases u
    rcases y with v | y1
    · cases v; rfl
    · rcases y1 with v | y2
      · cases v; simp [kEnum] at hk
      · rcases y2 with pq | y3
        · simp [kEnum] at hk
        · rcases y3 with pq | ibjc
          · simp [kEnum] at hk
          · simp [kEnum] at hk
  rcases x1 with u | x2
  · cases u
    rcases y with v | y1
    · cases v; simp [kEnum] at hk
    · rcases y1 with v | y2
      · cases v; rfl
      · rcases y2 with pq | y3
        · simp [kEnum] at hk
        · rcases y3 with pq | ibjc
          · simp [kEnum] at hk
          · simp [kEnum] at hk
  rcases x2 with pq | x3
  · rcases y with v | y1
    · cases v; simp [kEnum] at hk
    · rcases y1 with v | y2
      · cases v; simp [kEnum] at hk
      · rcases y2 with pq' | y3
        · simp only [enumSubset] at hxy
          have hpq := swapSubset_injective hxy
          have hpqeq : pq = pq' := Prod.ext hpq.1 hpq.2
          rw [hpqeq]
        · rcases y3 with pq' | ibjc
          · simp [kEnum] at hk
          · simp [kEnum] at hk
  rcases x3 with pq | ibjc
  · rcases y with v | y1
    · cases v; simp [kEnum] at hk
    · rcases y1 with v | y2
      · cases v; simp [kEnum] at hk
      · rcases y2 with pq' | y3
        · simp [kEnum] at hk
        · rcases y3 with pq' | ibjc
          · simp only [enumSubset] at hxy
            have hswap : swapSubset pq.1 pq.2 = swapSubset pq'.1 pq'.2 := by
              have hc := congrArg (fun S : Finset (Fin 8) => Sᶜ) hxy
              simpa using hc
            have hpq := swapSubset_injective hswap
            have hpqeq : pq = pq' := Prod.ext hpq.1 hpq.2
            rw [hpqeq]
          · simp [kEnum] at hk
  · rcases y with v | y1
    · cases v; simp [kEnum] at hk
    · rcases y1 with v | y2
      · cases v; simp [kEnum] at hk
      · rcases y2 with pq | y3
        · simp [kEnum] at hk
        · rcases y3 with pq | ibjc'
          · simp [kEnum] at hk
          · simp only [enumSubset] at hxy
            rcases ibjc with ⟨i, b, j, c⟩
            rcases ibjc' with ⟨i', b', j', c'⟩
            have hd := doubleSubset_injective hxy
            rcases hd with ⟨rfl, rfl, rfl, rfl⟩
            rfl

private lemma enumSubset_image : Finset.univ.image enumSubset = fourSubsets := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
    exact enumSubset_mem a
  · rw [Finset.card_image_of_injective _ enumSubset_injective]
    unfold fourSubsets
    rw [Finset.card_powersetCard]
    simp [EnumDom, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    norm_num [Nat.choose]

private lemma subset_sum_decomp (f : Finset (Fin 8) → ℝ) (hcomp : ∀ I, f Iᶜ = f I) :
    ∑ I ∈ fourSubsets, f I =
      2 * f I0
      + 2 * (∑ p : Fin 4, ∑ q : Fin 4, f (swapSubset p q))
      + ∑ i : Fin 3, ∑ b : Fin 2, ∑ j : Fin 3, ∑ c : Fin 2, f (doubleSubset i b j c) := by
  have h1 : ∑ I ∈ fourSubsets, f I = ∑ x : EnumDom, f (enumSubset x) := by
    conv_lhs => rw [← enumSubset_image]
    rw [Finset.sum_image (f := f) (g := enumSubset) (s := Finset.univ)
      (fun a _ b _ h => enumSubset_injective h)]
  rw [h1]
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, enumSubset]
  simp only [Fintype.sum_unique]
  rw [hcomp I0]
  have hsumcomp : (∑ p : Fin 4, ∑ q : Fin 4, f ((swapSubset p q)ᶜ))
      = ∑ p : Fin 4, ∑ q : Fin 4, f (swapSubset p q) := by
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    exact hcomp (swapSubset p q)
  rw [hsumcomp]
  ring_nf

private lemma fourHeight_comp_perm (X : Points 8) (σ : Equiv.Perm (Fin 8)) (I : Finset (Fin 8)) :
    fourHeight (fun i => X (σ i)) I = fourHeight X (I.image σ) := by
  unfold fourHeight
  congr 1
  rw [Finset.sum_image (f := X) (g := σ) (fun a _ b _ h => σ.injective h)]

private lemma bestHeight_comp_perm (X : Points 8) (σ : Equiv.Perm (Fin 8)) {h : ℝ}
    (hbh : bestHeight X h) : bestHeight (fun i => X (σ i)) h := by
  rcases hbh with ⟨⟨I, hI, hIh⟩, hle⟩
  constructor
  · refine ⟨I.image σ.symm, ?_, ?_⟩
    · rw [fourSubsets, Finset.mem_powersetCard] at hI ⊢
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_image_of_injective _ σ.symm.injective, hI.2]
    · rw [fourHeight_comp_perm]
      have himage : (I.image σ.symm).image σ = I := by
        rw [Finset.image_image]
        simp
      rw [himage, hIh]
  · intro J hJ
    rw [fourHeight_comp_perm]
    apply hle
    rw [fourSubsets, Finset.mem_powersetCard] at hJ ⊢
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ σ.injective, hJ.2]

private lemma design8_comp_perm (X : Points 8) (σ : Equiv.Perm (Fin 8))
    (hX : design8 X) : design8 (fun i => X (σ i)) := by
  rcases hX with ⟨hconf, hD⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j hij
    exact σ.injective (hconf.1 hij)
  · intro i; exact hconf.2 (σ i)
  · rcases wlog_perm_aux X σ hconf.2 hD.1 hD.2 with ⟨_, hc, hf⟩
    exact ⟨hc, hf⟩

private lemma capped8_comp_perm (X : Points 8) (σ : Equiv.Perm (Fin 8))
    (hX : capped8 X) : capped8 (fun i => X (σ i)) := by
  refine ⟨design8_comp_perm X σ hX.1, ?_⟩
  intro i j hij
  have hne : σ i ≠ σ j := fun h => (ne_of_lt hij) (σ.injective h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hX.2 (σ i) (σ j) hlt
  · rw [real_inner_comm]
    exact hX.2 (σ j) (σ i) hgt

private lemma sum_I0_eq (W : Points 8) (Y : Points 4)
    (hYeq : ∀ i : Fin 4, Y i = Real.sqrt 3 • W (cast4 i)) :
    Real.sqrt 3 • (∑ i ∈ I0, W i) = (4 : ℝ) • center4 Y := by
  unfold I0
  rw [Finset.sum_image (f := W) (g := cast4) (fun a _ b _ h => cast4_inj h)]
  rw [Finset.smul_sum]
  have hterm : ∀ p : Fin 4, Real.sqrt 3 • W (cast4 p) = Y p := by
    intro p; rw [hYeq p]
  simp_rw [hterm]
  unfold center4
  rw [smul_smul]
  norm_num

private lemma sum_J0_eq (W : Points 8) (Z : Points 4)
    (hZeq : ∀ i : Fin 4, Z i = Real.sqrt 3 • W (nat4 i)) :
    Real.sqrt 3 • (∑ i ∈ J0, W i) = (4 : ℝ) • center4 Z := by
  unfold J0
  rw [Finset.sum_image (f := W) (g := nat4) (fun a _ b _ h => nat4_inj h)]
  rw [Finset.smul_sum]
  have hterm : ∀ p : Fin 4, Real.sqrt 3 • W (nat4 p) = Z p := by
    intro p; rw [hZeq p]
  simp_rw [hterm]
  unfold center4
  rw [smul_smul]
  norm_num

private lemma fourHeight_I0 (W : Points 8) (Y : Points 4) (h : ℝ)
    (hYeq : ∀ i : Fin 4, Y i = Real.sqrt 3 • W (cast4 i))
    (hcY : ‖center4 Y‖ ^ 2 = h) :
    fourHeight W I0 = h := by
  unfold fourHeight
  have hs := sum_I0_eq W Y hYeq
  have hnorm : ‖∑ i ∈ I0, W i‖ ^ 2 = 16 * h / 3 := by
    have hsq : ‖Real.sqrt 3 • (∑ i ∈ I0, W i)‖ ^ 2 = ‖(4 : ℝ) • center4 Y‖ ^ 2 := by
      rw [hs]
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 3),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      mul_pow] at hsq
    rw [hcY] at hsq
    linarith
  rw [hnorm]
  ring

private lemma swap_height_le (W : Points 8) (Y Z : Points 4) (h : ℝ)
    (hbh : bestHeight W h)
    (hYeq : ∀ i : Fin 4, Y i = Real.sqrt 3 • W (cast4 i))
    (hZeq : ∀ i : Fin 4, Z i = Real.sqrt 3 • W (nat4 i))
    (hcZ : center4 Z = -center4 Y)
    (p q : Fin 4) :
    fourHeight W (swapSubset p q) ≤ h := by
  have hmem := swapSubset_mem_fourSubsets p q
  have hle := hbh.2 (swapSubset p q) hmem
  suffices hEq : fourHeight W (swapSubset p q) = ‖(4 : ℝ) • center4 Y - Y p + Z q‖ ^ 2 / 16 by
    simpa [hEq] using hle
  unfold fourHeight
  have hs : ∑ i ∈ swapSubset p q, W i =
      (∑ i ∈ I0, W i) - W (cast4 p) + W (nat4 q) := by
    have hnot : nat4 q ∉ I0.erase (cast4 p) := by
      intro hx
      rw [Finset.mem_erase] at hx
      have hI := (mem_I0_iff _).mp hx.2
      simp [nat4, Fin.natAdd] at hI
    have hmemI : cast4 p ∈ I0 := (mem_I0_iff _).mpr (by simp [cast4, Fin.castAdd])
    unfold swapSubset
    rw [Finset.sum_insert hnot, Finset.sum_erase_eq_sub hmemI]
    abel
  have hmul : Real.sqrt 3 • (∑ i ∈ swapSubset p q, W i) =
      (4 : ℝ) • center4 Y - Y p + Z q := by
    rw [hs, smul_add, smul_sub, sum_I0_eq W Y hYeq]
    have hp : Real.sqrt 3 • W (cast4 p) = Y p := by rw [hYeq p]
    have hq : Real.sqrt 3 • W (nat4 q) = Z q := by rw [hZeq q]
    rw [hp, hq]
  have hnorm : ‖(4 : ℝ) • center4 Y - Y p + Z q‖ ^ 2 =
      3 * ‖∑ i ∈ swapSubset p q, W i‖ ^ 2 := by
    rw [← hmul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 3),
      mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [hnorm]

private lemma pair_sum_Y (Y : Points 4) (i : Fin 3) (b : Fin 2) :
    ∑ p ∈ pairFinset i b, Y p = (2 : ℝ) • (center4 Y + sign2 b • axis4 Y i) := by
  obtain ⟨p, q, hpq, hPeq⟩ := Finset.card_eq_two.mp (pairFinset_card i b)
  have hpP : p ∈ pairFinset i b := by rw [hPeq]; simp
  have hqP : q ∈ pairFinset i b := by rw [hPeq]; simp
  have hsp : signs4 p i = sign2 b := (mem_pairFinset i b p).mp hpP
  have hsq : signs4 q i = sign2 b := (mem_pairFinset i b q).mp hqP
  rw [hPeq, Finset.sum_pair hpq]
  rw [pair_sum_eq4 Y p q i hpq (by rw [hsp, hsq]), hsp]

private lemma double_height_eq (W : Points 8) (Y Z : Points 4) (h : ℝ)
    (hYeq : ∀ i : Fin 4, Y i = Real.sqrt 3 • W (cast4 i))
    (hZeq : ∀ i : Fin 4, Z i = Real.sqrt 3 • W (nat4 i))
    (hcZ : center4 Z = -center4 Y)
    (i : Fin 3) (b : Fin 2) (j : Fin 3) (c : Fin 2) :
    fourHeight W (doubleSubset i b j c) =
      (aLen Y i + aLen Z j + 2 * (sign2 b * sign2 c) * ⟪axis4 Y i, axis4 Z j⟫) / 4 := by
  unfold fourHeight
  have hsum : ∑ x ∈ doubleSubset i b j c, W x =
      (∑ p ∈ pairFinset i b, W (cast4 p)) + (∑ q ∈ pairFinset j c, W (nat4 q)) := by
    unfold doubleSubset
    rw [Finset.sum_union]
    · congr 1
      · rw [Finset.sum_image (f := W) (g := cast4) (fun a _ b _ h => cast4_inj h)]
      · rw [Finset.sum_image (f := W) (g := nat4) (fun a _ b _ h => nat4_inj h)]
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨q, hq, hqeq⟩
      have hv := congrArg Fin.val hqeq
      simp [cast4, nat4, Fin.castAdd, Fin.natAdd] at hv
      omega
  have hsqrt3 : Real.sqrt 3 ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))
  have hYsum : ∑ p ∈ pairFinset i b, W (cast4 p) =
      (1 / Real.sqrt 3) • ∑ p ∈ pairFinset i b, Y p := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hYeq p, smul_smul, one_div, inv_mul_cancel₀ hsqrt3, one_smul]
  have hZsum : ∑ q ∈ pairFinset j c, W (nat4 q) =
      (1 / Real.sqrt 3) • ∑ q ∈ pairFinset j c, Z q := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hZeq q, smul_smul, one_div, inv_mul_cancel₀ hsqrt3, one_smul]
  have hsumYZ : ∑ x ∈ doubleSubset i b j c, W x =
      (1 / Real.sqrt 3) • ((2 : ℝ) • (center4 Y + sign2 b • axis4 Y i)
        + (2 : ℝ) • (center4 Z + sign2 c • axis4 Z j)) := by
    rw [hsum, hYsum, hZsum, ← smul_add, pair_sum_Y Y i b, pair_sum_Y Z j c]
  have hvec : (2 : ℝ) • (center4 Y + sign2 b • axis4 Y i)
        + (2 : ℝ) • (center4 Z + sign2 c • axis4 Z j)
      = (2 : ℝ) • (sign2 b • axis4 Y i + sign2 c • axis4 Z j) := by
    rw [hcZ]
    simp only [smul_add, smul_neg]
    abel
  have hnorm : ‖∑ x ∈ doubleSubset i b j c, W x‖ ^ 2 =
      (4 / 3) * ‖sign2 b • axis4 Y i + sign2 c • axis4 Z j‖ ^ 2 := by
    rw [hsumYZ, hvec, norm_smul]
    have h13 : ‖(1 : ℝ) / Real.sqrt 3‖ = 1 / Real.sqrt 3 := by
      rw [Real.norm_eq_abs]
      exact abs_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg 3))
    rw [h13, norm_smul]
    have h2 : ‖(2 : ℝ)‖ = 2 := by
      rw [Real.norm_eq_abs]; norm_num
    rw [h2, mul_pow, mul_pow]
    rw [show (1 / Real.sqrt 3) ^ 2 = 1 / 3 by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]]
    ring
  rw [hnorm]
  have hexp : ‖sign2 b • axis4 Y i + sign2 c • axis4 Z j‖ ^ 2 =
      (sign2 b) ^ 2 * aLen Y i + (sign2 c) ^ 2 * aLen Z j
        + 2 * (sign2 b * sign2 c) * ⟪axis4 Y i, axis4 Z j⟫ := by
    rw [norm_add_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_left, inner_smul_right,
      conj_trivial, aLen]
    ring
  have hs2 : ∀ b : Fin 2, (sign2 b) ^ 2 = 1 := by
    intro b; fin_cases b <;> norm_num [sign2]
  rw [hexp, hs2 b, hs2 c]
  ring

private lemma sum_sign2_prod (g : ℝ → ℝ) :
    ∑ b : Fin 2, ∑ c : Fin 2, g (sign2 b * sign2 c) = 2 * (g 1 + g (-1)) := by
  simp only [Fin.sum_univ_two, sign2, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num
  ring

private lemma double_subset_sum (W : Points 8) (Y Z : Points 4) (h : ℝ)
    (hYeq : ∀ i : Fin 4, Y i = Real.sqrt 3 • W (cast4 i))
    (hZeq : ∀ i : Fin 4, Z i = Real.sqrt 3 • W (nat4 i))
    (hcZ : center4 Z = -center4 Y) (m : ℕ) :
    ∑ i : Fin 3, ∑ b : Fin 2, ∑ j : Fin 3, ∑ c : Fin 2,
        (fourHeight W (doubleSubset i b j c)) ^ m
      = 2 * (∑ i : Fin 3, ∑ j : Fin 3,
          (((aLen Y i + aLen Z j + 2 * ⟪axis4 Y i, axis4 Z j⟫) / 4) ^ m
            + ((aLen Y i + aLen Z j - 2 * ⟪axis4 Y i, axis4 Z j⟫) / 4) ^ m)) := by
  have hheight : ∀ (i : Fin 3) (b : Fin 2) (j : Fin 3) (c : Fin 2),
      fourHeight W (doubleSubset i b j c) =
        (aLen Y i + aLen Z j + 2 * (sign2 b * sign2 c) * ⟪axis4 Y i, axis4 Z j⟫) / 4 :=
    fun i b j c => double_height_eq W Y Z h hYeq hZeq hcZ i b j c
  calc
    (∑ i : Fin 3, ∑ b : Fin 2, ∑ j : Fin 3, ∑ c : Fin 2,
        (fourHeight W (doubleSubset i b j c)) ^ m)
        = ∑ i : Fin 3, ∑ b : Fin 2, ∑ j : Fin 3, ∑ c : Fin 2,
            ((aLen Y i + aLen Z j + 2 * (sign2 b * sign2 c) * ⟪axis4 Y i, axis4 Z j⟫) / 4) ^ m := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => ?_
          rw [hheight i b j c]
    _ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ b : Fin 2, ∑ c : Fin 2,
            ((aLen Y i + aLen Z j + 2 * (sign2 b * sign2 c) * ⟪axis4 Y i, axis4 Z j⟫) / 4) ^ m := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
    _ = ∑ i : Fin 3, ∑ j : Fin 3, 2 *
          (((aLen Y i + aLen Z j + 2 * 1 * ⟪axis4 Y i, axis4 Z j⟫) / 4) ^ m
            + ((aLen Y i + aLen Z j + 2 * (-1) * ⟪axis4 Y i, axis4 Z j⟫) / 4) ^ m) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          exact sum_sign2_prod (fun s =>
            ((aLen Y i + aLen Z j + 2 * s * ⟪axis4 Y i, axis4 Z j⟫) / 4) ^ m)
    _ = 2 * (∑ i : Fin 3, ∑ j : Fin 3,
          (((aLen Y i + aLen Z j + 2 * ⟪axis4 Y i, axis4 Z j⟫) / 4) ^ m
            + ((aLen Y i + aLen Z j - 2 * ⟪axis4 Y i, axis4 Z j⟫) / 4) ^ m)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring

private lemma fourMoment_decomp (W : Points 8) (Y Z : Points 4) (h : ℝ)
    (hcent : ∑ i, W i = 0)
    (hYeq : ∀ i : Fin 4, Y i = Real.sqrt 3 • W (cast4 i))
    (hZeq : ∀ i : Fin 4, Z i = Real.sqrt 3 • W (nat4 i))
    (hcZ : center4 Z = -center4 Y) (m : ℕ) :
    fourMoment W m = (fourHeight W I0) ^ m
      + (∑ p : Fin 4, ∑ q : Fin 4, (fourHeight W (swapSubset p q)) ^ m)
      + ∑ i : Fin 3, ∑ j : Fin 3,
          (((aLen Y i + aLen Z j + 2 * ⟪axis4 Y i, axis4 Z j⟫) / 4) ^ m
            + ((aLen Y i + aLen Z j - 2 * ⟪axis4 Y i, axis4 Z j⟫) / 4) ^ m) := by
  let f : Finset (Fin 8) → ℝ := fun I => (fourHeight W I) ^ m
  have hcomp : ∀ I, f Iᶜ = f I := by
    intro I; unfold f; rw [fourHeight_compl W hcent I]
  have hdec := subset_sum_decomp f hcomp
  have hdbl := double_subset_sum W Y Z h hYeq hZeq hcZ m
  unfold fourMoment
  rw [hdec, hdbl]
  unfold f
  ring


private def edgeSet : Finset (Fin 8 × Fin 8) :=
  (Finset.univ : Finset (Fin 8 × Fin 8)).filter (fun p => p.1 < p.2)

private lemma sum_lt_eq_edgeSet (f : Fin 8 → Fin 8 → ℝ) :
    (∑ i : Fin 8, ∑ j : Fin 8, if i < j then f i j else 0)
      = ∑ p ∈ edgeSet, f p.1 p.2 := by
  rw [← Fintype.sum_prod_type' (fun i j => if i < j then f i j else 0)]
  unfold edgeSet
  rw [Finset.sum_filter]

private lemma sum_offdiag_eq_total_sub_diag (f : Fin 8 → Fin 8 → ℝ) :
    (∑ i : Fin 8, ∑ j : Fin 8, if i ≠ j then f i j else 0)
      = (∑ i : Fin 8, ∑ j : Fin 8, f i j) - ∑ i : Fin 8, f i i := by
  have hrow (i : Fin 8) :
      (∑ j : Fin 8, if i ≠ j then f i j else 0)
        = (∑ j : Fin 8, f i j) - f i i := by
    have h := Finset.sum_erase_eq_sub (s := (Finset.univ : Finset (Fin 8)))
      (f := fun j => f i j) (a := i) (Finset.mem_univ i)
    rw [← h, ← Finset.sum_filter]
    congr 1
    ext j
    simp [eq_comm]
  calc
    (∑ i : Fin 8, ∑ j : Fin 8, if i ≠ j then f i j else 0)
        = ∑ i : Fin 8, ((∑ j : Fin 8, f i j) - f i i) := by
          refine Finset.sum_congr rfl fun i _ => hrow i
    _ = (∑ i : Fin 8, ∑ j : Fin 8, f i j) - ∑ i : Fin 8, f i i := by
          rw [Finset.sum_sub_distrib]

private lemma sum_offdiag_eq_two_edge (f : Fin 8 → Fin 8 → ℝ)
    (hfsym : ∀ i j, f i j = f j i) :
    (∑ i : Fin 8, ∑ j : Fin 8, if i ≠ j then f i j else 0)
      = 2 * (∑ p ∈ edgeSet, f p.1 p.2) := by
  have hsym_sum : (∑ i : Fin 8, ∑ j : Fin 8, if i < j then f i j else 0)
      = (∑ i : Fin 8, ∑ j : Fin 8, if j < i then f i j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · have hji : ¬ j < i := not_lt.mpr hij.le
      simp [hij, hji]
    · by_cases hji : j < i
      · simp [hij, hji, hfsym i j]
      · simp [hij, hji]
  have hpt : ∀ i j : Fin 8,
      (if i ≠ j then f i j else 0)
        = (if i < j then f i j else 0) + (if j < i then f i j else 0) := by
    intro i j
    by_cases hij : i < j
    · have hji : ¬ j < i := not_lt.mpr hij.le
      have hne : i ≠ j := ne_of_lt hij
      simp [hij, hji, hne]
    · by_cases hji : j < i
      · have hne : i ≠ j := ne_of_gt hji
        simp [hij, hji, hne]
      · have heq : i = j := le_antisymm (not_lt.mp hji) (not_lt.mp hij)
        simp [hij, hji, heq]
  calc
    (∑ i : Fin 8, ∑ j : Fin 8, if i ≠ j then f i j else 0)
        = ∑ i : Fin 8, ∑ j : Fin 8,
            ((if i < j then f i j else 0) + (if j < i then f i j else 0)) := by
          simp_rw [hpt]
    _ = (∑ i : Fin 8, ∑ j : Fin 8, if i < j then f i j else 0)
          + (∑ i : Fin 8, ∑ j : Fin 8, if j < i then f i j else 0) := by
          simp_rw [Finset.sum_add_distrib]
    _ = 2 * (∑ i : Fin 8, ∑ j : Fin 8, if i < j then f i j else 0) := by
          rw [hsym_sum]; ring
    _ = 2 * (∑ p ∈ edgeSet, f p.1 p.2) := by
          rw [sum_lt_eq_edgeSet]

private noncomputable def tW (W : Points 8) (p : Fin 8 × Fin 8) : ℝ := 3 * dGram W p.1 p.2

private lemma tW_sym (W : Points 8) (i j : Fin 8) : tW W (i, j) = tW W (j, i) := by
  unfold tW dGram
  rw [real_inner_comm]

private lemma tW_row_sum (W : Points 8) (hD : Design2 W) (i : Fin 8) :
    ∑ j : Fin 8, tW W (i, j) = 0 := by
  unfold tW dGram
  rw [← Finset.mul_sum]
  have hin : (∑ j : Fin 8, ⟪W i, W j⟫) = 0 := by
    rw [← inner_sum]
    simp [hD.1]
  rw [hin, mul_zero]

private lemma tW_self_sq (W : Points 8) (hD : Design2 W) (hunit : UnitPoints W) (i : Fin 8) :
    ∑ j : Fin 8, (tW W (i, j)) ^ 2 = 24 := by
  unfold tW dGram
  have h : (∑ j : Fin 8, (3 * ⟪W i, W j⟫) ^ 2)
      = 9 * ∑ j : Fin 8, ⟪W i, W j⟫ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h]
  have h2 := design2_inner_sq W hD (W i)
  rw [h2, hunit i]
  norm_num

private lemma tW_self (W : Points 8) (hunit : UnitPoints W) (i : Fin 8) :
    tW W (i, i) = 3 := by
  unfold tW dGram
  rw [real_inner_self_eq_norm_sq, hunit i]
  norm_num

private lemma edge_sum_t (W : Points 8) (hD : Design2 W) (hunit : UnitPoints W) :
    ∑ p ∈ edgeSet, tW W p = -12 := by
  have hsym : ∀ i j : Fin 8, tW W (i, j) = tW W (j, i) := tW_sym W
  have hrow := tW_row_sum W hD
  have hdiag := tW_self W hunit
  have h1 := sum_offdiag_eq_two_edge (fun i j => tW W (i, j)) hsym
  have h2 := sum_offdiag_eq_total_sub_diag (fun i j => tW W (i, j))
  have htot : (∑ i : Fin 8, ∑ j : Fin 8, tW W (i, j)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => hrow i
  have hdiag_sum : (∑ i : Fin 8, tW W (i, i)) = 24 := by
    calc
      (∑ i : Fin 8, tW W (i, i)) = ∑ _i : Fin 8, (3 : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => hdiag i
      _ = 24 := by norm_num
  rw [h2, htot, hdiag_sum] at h1
  linarith

private lemma edge_sum_t_sq (W : Points 8) (hD : Design2 W) (hunit : UnitPoints W) :
    ∑ p ∈ edgeSet, (tW W p) ^ 2 = 60 := by
  have hsym : ∀ i j : Fin 8, (tW W (i, j)) ^ 2 = (tW W (j, i)) ^ 2 := by
    intro i j; rw [tW_sym]
  have hself := tW_self_sq W hD hunit
  have hdiag := tW_self W hunit
  have h1 := sum_offdiag_eq_two_edge (fun i j => (tW W (i, j)) ^ 2) hsym
  have h2 := sum_offdiag_eq_total_sub_diag (fun i j => (tW W (i, j)) ^ 2)
  have htot : (∑ i : Fin 8, ∑ j : Fin 8, (tW W (i, j)) ^ 2) = 192 := by
    calc
      (∑ i : Fin 8, ∑ j : Fin 8, (tW W (i, j)) ^ 2) = ∑ _i : Fin 8, (24 : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => hself i
      _ = 192 := by norm_num
  have hdiag_sum : (∑ i : Fin 8, (tW W (i, i)) ^ 2) = 72 := by
    calc
      (∑ i : Fin 8, (tW W (i, i)) ^ 2) = ∑ _i : Fin 8, ((3 : ℝ) ^ 2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hdiag i]
      _ = 72 := by norm_num
  rw [h2, htot, hdiag_sum] at h1
  linarith

private lemma edgeSet_card : edgeSet.card = 28 := by
  unfold edgeSet
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_eight]
  norm_num

private lemma moment_eq_edge (W : Points 8) :
    moment W 3 = ∑ p ∈ edgeSet, (dGram W p.1 p.2) ^ 3 := by
  unfold moment Energy dot dGram
  have hfilter : ∀ i : Fin 8,
      (∑ j ∈ Finset.univ.filter (fun j => i < j), (⟪W i, W j⟫) ^ 3)
        = ∑ j : Fin 8, if i < j then (⟪W i, W j⟫) ^ 3 else 0 := by
    intro i
    rw [Finset.sum_filter]
  simp_rw [hfilter]
  rw [sum_lt_eq_edgeSet (fun i j => (⟪W i, W j⟫) ^ 3)]

private lemma fourMoment_three_edge (W : Points 8) (hM335 : M335) (hcap : capped8 W) :
    fourMoment W 3 = 63 / 10 +
      (1 / 512 : ℝ) * ∑ p ∈ edgeSet, (1 - tW W p) * (tW W p + 9 / 5) ^ 2 := by
  have h := (hM335 W hcap).1
  have hD := hcap.1.2
  have hunit := hcap.1.1.2
  have hmom := moment_eq_edge W
  have hsum1 := edge_sum_t W hD hunit
  have hsum2 := edge_sum_t_sq W hD hunit
  have hcard := edgeSet_card
  -- prove polynomial sum identity
  have hpoly : (∑ p ∈ edgeSet, (1 - tW W p) * (tW W p + 9 / 5) ^ 2)
      = -348 / 5 - ∑ p ∈ edgeSet, (tW W p) ^ 3 := by
    have hpt : ∀ p : Fin 8 × Fin 8,
        (1 - tW W p) * (tW W p + 9 / 5) ^ 2
          = -(tW W p) ^ 3 - (13 / 5) * (tW W p) ^ 2
            + (9 / 25) * tW W p + 81 / 25 := by
      intro p; ring
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsum1, hsum2]
    have hconst : (∑ p ∈ edgeSet, (81 / 25 : ℝ)) = 81 / 25 * edgeSet.card := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hconst, hcard]
    ring
  have htcube : (∑ p ∈ edgeSet, (tW W p) ^ 3) = 27 * moment W 3 := by
    rw [hmom]
    unfold tW
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [h, hpoly, htcube]
  norm_num
  ring


private lemma sum_unordered_pairs_fin4 (g : Fin 4 → Fin 4 → ℝ)
    (hsym : ∀ p q, g p q = g q p) :
    (∑ p : Fin 4, ∑ q : Fin 4, if p < q then g p q else 0)
      = ∑ i : Fin 3, ∑ b : Fin 2,
          (1 / 2) * ∑ p ∈ pairFinset i b, ∑ q ∈ pairFinset i b,
            if p ≠ q then g p q else 0 := by
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_four, pairFinset,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num
  ring_nf
  simp only [hsym]
  ring

private lemma tW_of_scaled (W : Points 8) (L : Points 4) (e : Fin 4 → Fin 8)
    (hLeq : ∀ i : Fin 4, L i = Real.sqrt 3 • W (e i)) (p q : Fin 4) :
    tW W (e p, e q) = ⟪L p, L q⟫ := by
  unfold tW dGram
  rw [hLeq p, hLeq q]
  simp only [inner_smul_left, inner_smul_right, conj_trivial]
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := by
    rw [← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [← mul_assoc, hs]

private lemma layer_tW_formula (W : Points 8) (L : Points 4) (e : Fin 4 → Fin 8) (h : ℝ)
    (hLeq : ∀ i : Fin 4, L i = Real.sqrt 3 • W (e i))
    (hLnorm : ∀ i, ‖L i‖ = Real.sqrt 3)
    (hcL : ‖center4 L‖ ^ 2 = h)
    (p q : Fin 4) (hpq : p ≠ q) (i : Fin 3)
    (hsp : signs4 p i = signs4 q i) :
    tW W (e p, e q) =
      1 - 2 * (1 + (1 - h) - aLen L i - 2 * (signs4 p i) * beta4 L i) := by
  have hinner := tW_of_scaled W L e hLeq p q
  have hpair := pair_sum_eq4 L p q i hpq hsp
  have hnorm_pq : ‖L p + L q‖ ^ 2 = 6 + 2 * ⟪L p, L q⟫ := by
    rw [norm_add_sq_real]
    have hp2 : ‖L p‖ ^ 2 = 3 := by rw [hLnorm p, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    have hq2 : ‖L q‖ ^ 2 = 3 := by rw [hLnorm q, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    rw [hp2, hq2]
    ring
  have hnorm_pair : ‖L p + L q‖ ^ 2 =
      4 * (h + aLen L i + 2 * (signs4 p i) * beta4 L i) := by
    rw [hpair, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    rw [mul_pow, norm_add_sq_real]
    have hu : ⟪center4 L, axis4 L i⟫ = beta4 L i := rfl
    have ha : ‖axis4 L i‖ ^ 2 = aLen L i := rfl
    have hs2 : (signs4 p i) ^ 2 = 1 := by
      fin_cases p <;> fin_cases i <;> norm_num [signs4]
    simp only [norm_smul, Real.norm_eq_abs, inner_smul_left, inner_smul_right,
      conj_trivial, hcL, hu]
    have hsabs : |signs4 p i| ^ 2 = 1 := by rw [sq_abs, hs2]
    rw [mul_pow, hsabs, ha]
    norm_num
    ring
  rw [hinner]
  have : 6 + 2 * ⟪L p, L q⟫ = 4 * (h + aLen L i + 2 * (signs4 p i) * beta4 L i) := by
    rw [← hnorm_pq, hnorm_pair]
  linarith

private lemma term_lam (lam : ℝ) :
    (1 - (1 - 2 * lam)) * ((1 - 2 * lam) + 9 / 5) ^ 2
      = 8 * (lam * (7 / 5 - lam) ^ 2) := by ring


private noncomputable def edgeLambda (A bb : Fin 3 → ℝ) (h : ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ b : Fin 2,
    let lam := 1 + (1 - h) - A i - 2 * sign2 b * bb i
    lam * (7 / 5 - lam) ^ 2

private lemma layer_edge_sum (W : Points 8) (L : Points 4) (e : Fin 4 → Fin 8) (h : ℝ)
    (hLeq : ∀ i : Fin 4, L i = Real.sqrt 3 • W (e i))
    (hLnorm : ∀ i, ‖L i‖ = Real.sqrt 3)
    (hcL : ‖center4 L‖ ^ 2 = h) :
    (∑ p : Fin 4, ∑ q : Fin 4,
        if p < q then (1 - tW W (e p, e q)) * (tW W (e p, e q) + 9 / 5) ^ 2 else 0)
      = 8 * edgeLambda (aLen L) (beta4 L) h := by
  let g : Fin 4 → Fin 4 → ℝ := fun p q =>
    (1 - tW W (e p, e q)) * (tW W (e p, e q) + 9 / 5) ^ 2
  have hsymg : ∀ p q, g p q = g q p := by
    intro p q
    unfold g
    rw [tW_sym]
  rw [show (∑ p : Fin 4, ∑ q : Fin 4,
        if p < q then (1 - tW W (e p, e q)) * (tW W (e p, e q) + 9 / 5) ^ 2 else 0)
      = ∑ p : Fin 4, ∑ q : Fin 4, if p < q then g p q else 0 from rfl]
  rw [sum_unordered_pairs_fin4 g hsymg]
  unfold edgeLambda
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  obtain ⟨p, q, hpq, hPeq⟩ := Finset.card_eq_two.mp (pairFinset_card i b)
  have hpP : p ∈ pairFinset i b := by rw [hPeq]; simp
  have hqP : q ∈ pairFinset i b := by rw [hPeq]; simp
  have hsp : signs4 p i = sign2 b := (mem_pairFinset i b p).mp hpP
  have hsq : signs4 q i = sign2 b := (mem_pairFinset i b q).mp hqP
  have hspq : signs4 p i = signs4 q i := by rw [hsp, hsq]
  have ht := layer_tW_formula W L e h hLeq hLnorm hcL p q hpq i hspq
  have hlam : 1 + (1 - h) - aLen L i - 2 * (signs4 p i) * beta4 L i
      = 1 + (1 - h) - aLen L i - 2 * sign2 b * beta4 L i := by rw [hsp]
  have hgpq : g p q =
      8 * ((1 + (1 - h) - aLen L i - 2 * sign2 b * beta4 L i)
        * (7 / 5 - (1 + (1 - h) - aLen L i - 2 * sign2 b * beta4 L i)) ^ 2) := by
    unfold g
    rw [ht, hlam]
    exact term_lam _
  have hord : (∑ p' ∈ pairFinset i b, ∑ q' ∈ pairFinset i b,
      if p' ≠ q' then g p' q' else 0) = 2 * g p q := by
    rw [hPeq, Finset.sum_pair hpq, Finset.sum_pair hpq, Finset.sum_pair hpq]
    simp [hsymg p q, hpq, hpq.symm]
    ring
  rw [hord, hgpq]
  ring


private lemma sum_edge_I0 (f : Fin 8 × Fin 8 → ℝ) :
    (∑ p ∈ edgeSet, if p.1 ∈ I0 ∧ p.2 ∈ I0 then f p else 0)
      = ∑ p : Fin 4, ∑ q : Fin 4, if p < q then f (cast4 p, cast4 q) else 0 := by
  rw [← sum_lt_eq_edgeSet (fun i j => if i ∈ I0 ∧ j ∈ I0 then f (i, j) else 0)]
  simp only [Fin.sum_univ_eight, Fin.sum_univ_four, mem_I0_iff, cast4, Fin.castAdd]
  norm_num
  rfl

private lemma sum_edge_J0 (f : Fin 8 × Fin 8 → ℝ) :
    (∑ p ∈ edgeSet, if p.1 ∈ J0 ∧ p.2 ∈ J0 then f p else 0)
      = ∑ p : Fin 4, ∑ q : Fin 4, if p < q then f (nat4 p, nat4 q) else 0 := by
  rw [← sum_lt_eq_edgeSet (fun i j => if i ∈ J0 ∧ j ∈ J0 then f (i, j) else 0)]
  simp only [Fin.sum_univ_eight, Fin.sum_univ_four, mem_J0_iff, nat4, Fin.natAdd]
  norm_num

private lemma edge_sum_split (f : Fin 8 × Fin 8 → ℝ) :
    (∑ p ∈ edgeSet, f p)
      = (∑ p ∈ edgeSet, if p.1 ∈ I0 ∧ p.2 ∈ I0 then f p else 0)
        + (∑ p ∈ edgeSet, if p.1 ∈ J0 ∧ p.2 ∈ J0 then f p else 0)
        + (∑ p ∈ edgeSet,
            if ¬((p.1 ∈ I0 ∧ p.2 ∈ I0) ∨ (p.1 ∈ J0 ∧ p.2 ∈ J0)) then f p else 0) := by
  have hI0J0 : ∀ x : Fin 8, ¬(x ∈ I0 ∧ x ∈ J0) := by
    intro x h
    have h1 := (mem_I0_iff x).mp h.1
    have h2 := (mem_J0_iff x).mp h.2
    omega
  have hpt : ∀ p : Fin 8 × Fin 8,
      f p = (if p.1 ∈ I0 ∧ p.2 ∈ I0 then f p else 0)
        + (if p.1 ∈ J0 ∧ p.2 ∈ J0 then f p else 0)
        + (if ¬((p.1 ∈ I0 ∧ p.2 ∈ I0) ∨ (p.1 ∈ J0 ∧ p.2 ∈ J0)) then f p else 0) := by
    intro p
    by_cases h1 : p.1 ∈ I0 ∧ p.2 ∈ I0
    · have h2 : ¬(p.1 ∈ J0 ∧ p.2 ∈ J0) := fun h => hI0J0 p.1 ⟨h1.1, h.1⟩
      have h3 : ((p.1 ∈ I0 ∧ p.2 ∈ I0) ∨ (p.1 ∈ J0 ∧ p.2 ∈ J0)) := Or.inl h1
      simp [h1, h2, h3]
    · by_cases h2 : p.1 ∈ J0 ∧ p.2 ∈ J0
      · have h3 : ((p.1 ∈ I0 ∧ p.2 ∈ I0) ∨ (p.1 ∈ J0 ∧ p.2 ∈ J0)) := Or.inr h2
        simp [h1, h2, h3]
      · have h3 : ¬((p.1 ∈ I0 ∧ p.2 ∈ I0) ∨ (p.1 ∈ J0 ∧ p.2 ∈ J0)) := by tauto
        simp [h1, h2, h3]
  calc
    (∑ p ∈ edgeSet, f p)
        = ∑ p ∈ edgeSet, ((if p.1 ∈ I0 ∧ p.2 ∈ I0 then f p else 0)
            + (if p.1 ∈ J0 ∧ p.2 ∈ J0 then f p else 0)
            + (if ¬((p.1 ∈ I0 ∧ p.2 ∈ I0) ∨ (p.1 ∈ J0 ∧ p.2 ∈ J0)) then f p else 0)) := by
          exact Finset.sum_congr rfl fun p _ => hpt p
    _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]


private noncomputable def Fpoly (x : ℝ) : ℝ := x * (7 / 5 - x) ^ 2

private lemma edgeLambda_eq (A bb : Fin 3 → ℝ) (h : ℝ) :
    edgeLambda A bb h =
      ∑ i : Fin 3, (Fpoly (1 + (1 - h) - A i + 2 * bb i)
        + Fpoly (1 + (1 - h) - A i - 2 * bb i)) := by
  unfold edgeLambda
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fin.sum_univ_two, sign2, Matrix.cons_val_zero, Matrix.cons_val_one]
  unfold Fpoly
  ring

private lemma pair_expansion (u z b : ℝ) :
    Fpoly (u - z + 2 * b) + Fpoly (u - z - 2 * b) =
      2 * (Fpoly u - (3 * u ^ 2 - 28 / 5 * u + 49 / 25) * z
        + (3 * u - 14 / 5) * z ^ 2 - z ^ 3
        + 4 * (3 * (u - z) - 14 / 5) * b ^ 2) := by
  unfold Fpoly; ring

private noncomputable def edgeSum (d E C B : ℝ) : ℝ :=
  let s := 2 + d
  let u := (1 + 2 * d) / 3
  2 * (6 * Fpoly u + (3 * u - 14 / 5) * E - C
    + 4 * ((3 * u + s - 14 / 5 - 3 / 4) * 2 * d * (1 - d) - 3 * B))

private noncomputable def rhs (d E C B : ℝ) : ℝ :=
  499 / 75 - 1897 / 1200 * d - 647 / 240 * d ^ 2 + 37 / 12 * d ^ 3
    + ((32 / 5 - 2 * d) * E - 9 * C - 12 * B) / 32

private noncomputable def G (d E C : ℝ) : ℝ :=
  8 * (254 - 1347 * d - 3090 * d ^ 2 + 3400 * d ^ 3) / 225
    + (41 / 5 - 4 * d) * E - 8 * C

private lemma cancel (d E C B : ℝ) :
    32 * (rhs d E C B - (63 / 10 + edgeSum d E C B / 64)) = G d E C := by
  unfold rhs edgeSum G Fpoly
  ring

private lemma necessary (d E C B : ℝ)
    (h : 63 / 10 + edgeSum d E C B / 64 ≤ rhs d E C B) : 0 ≤ G d E C := by
  rw [← cancel d E C B]
  linarith

private lemma edgeSum_identity
    (A₁ A₂ β₁ β₂ : Fin 3 → ℝ) (d : ℝ)
    (hA₁ : ∑ i, A₁ i = 2 + d) (hA₂ : ∑ i, A₂ i = 2 + d)
    (hβ : (∑ i, β₁ i ^ 2) + (∑ i, β₂ i ^ 2) = 2 * d * (1 - d)) :
    (∑ i, (Fpoly (1 + d - A₁ i + 2 * β₁ i) + Fpoly (1 + d - A₁ i - 2 * β₁ i)))
      + (∑ i, (Fpoly (1 + d - A₂ i + 2 * β₂ i) + Fpoly (1 + d - A₂ i - 2 * β₂ i)))
    = let s := 2 + d
      let u := (1 + 2 * d) / 3
      let E := (∑ i, (A₁ i - s / 3) ^ 2) + (∑ i, (A₂ i - s / 3) ^ 2)
      let C := (∑ i, (A₁ i - s / 3) ^ 3) + (∑ i, (A₂ i - s / 3) ^ 3)
      let B := (∑ i, (A₁ i - 1 / 4) * β₁ i ^ 2)
             + (∑ i, (A₂ i - 1 / 4) * β₂ i ^ 2)
      2 * (6 * Fpoly u + (3 * u - 14 / 5) * E - C
        + 4 * ((3 * u + s - 14 / 5 - 3 / 4) * 2 * d * (1 - d) - 3 * B)) := by
  classical
  set s := 2 + d
  set u := (1 + 2 * d) / 3
  set E := (∑ i, (A₁ i - s / 3) ^ 2) + (∑ i, (A₂ i - s / 3) ^ 2)
  set C := (∑ i, (A₁ i - s / 3) ^ 3) + (∑ i, (A₂ i - s / 3) ^ 3)
  set B := (∑ i, (A₁ i - 1 / 4) * β₁ i ^ 2)
         + (∑ i, (A₂ i - 1 / 4) * β₂ i ^ 2)
  have hpair : ∀ (A β : Fin 3 → ℝ) (i : Fin 3),
      Fpoly (1 + d - A i + 2 * β i) + Fpoly (1 + d - A i - 2 * β i)
        = 2 * (Fpoly u - (3 * u ^ 2 - 28 / 5 * u + 49 / 25) * (A i - s / 3)
          + (3 * u - 14 / 5) * (A i - s / 3) ^ 2 - (A i - s / 3) ^ 3
          + 4 * (3 * (1 + d - A i) - 14 / 5) * β i ^ 2) := by
    intro A β i
    have h1 : 1 + d - A i = u - (A i - s / 3) := by
      dsimp [u, s]; ring
    rw [h1]
    exact pair_expansion u (A i - s / 3) (β i)
  have hlayer : ∀ (A β : Fin 3 → ℝ), (∑ i, A i = s) →
      (∑ i, (Fpoly (1 + d - A i + 2 * β i) + Fpoly (1 + d - A i - 2 * β i)))
        = 2 * (3 * Fpoly u - (3 * u ^ 2 - 28 / 5 * u + 49 / 25)
              * (∑ i, (A i - s / 3))
            + (3 * u - 14 / 5) * (∑ i, (A i - s / 3) ^ 2)
            - (∑ i, (A i - s / 3) ^ 3)
            + 4 * ((3 * u - 14 / 5) * (∑ i, β i ^ 2)
                   - 3 * (∑ i, (A i - s / 3) * β i ^ 2))) := by
    intro A β hA
    have hβpoint : ∀ i, 3 * (1 + d - A i) - 14 / 5
        = 3 * u - 14 / 5 - 3 * (A i - s / 3) := by
      intro i
      have h1 : 1 + d - A i = u - (A i - s / 3) := by dsimp [u, s]; ring
      rw [h1]; ring
    simp_rw [hpair, hβpoint]
    rw [← Finset.mul_sum]
    have hlinz : (∑ i, (A i - s / 3)) = 0 := by
      rw [Finset.sum_sub_distrib, hA, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      norm_num; ring
    have hcollect : (∑ i, (Fpoly u - (3 * u ^ 2 - 28 / 5 * u + 49 / 25) * (A i - s / 3)
          + (3 * u - 14 / 5) * (A i - s / 3) ^ 2 - (A i - s / 3) ^ 3
          + 4 * (3 * u - 14 / 5 - 3 * (A i - s / 3)) * β i ^ 2))
        = 3 * Fpoly u - (3 * u ^ 2 - 28 / 5 * u + 49 / 25) * (∑ i, (A i - s / 3))
            + (3 * u - 14 / 5) * (∑ i, (A i - s / 3) ^ 2)
            - (∑ i, (A i - s / 3) ^ 3)
            + 4 * ((3 * u - 14 / 5) * (∑ i, β i ^ 2)
                - 3 * (∑ i, (A i - s / 3) * β i ^ 2)) := by
      have hpt : ∀ i, Fpoly u - (3 * u ^ 2 - 28 / 5 * u + 49 / 25) * (A i - s / 3)
          + (3 * u - 14 / 5) * (A i - s / 3) ^ 2 - (A i - s / 3) ^ 3
          + 4 * (3 * u - 14 / 5 - 3 * (A i - s / 3)) * β i ^ 2
          = Fpoly u - (3 * u ^ 2 - 28 / 5 * u + 49 / 25) * (A i - s / 3)
            + (3 * u - 14 / 5) * (A i - s / 3) ^ 2 - (A i - s / 3) ^ 3
            + 4 * ((3 * u - 14 / 5) * β i ^ 2
                - 3 * (A i - s / 3) * β i ^ 2) := by intro i; ring
      simp_rw [hpt]
      simp only [Fin.sum_univ_three]
      ring
    rw [hcollect, hlinz]
  have hsumA1' : (∑ i, A₁ i) = s := hA₁
  have hsumA2' : (∑ i, A₂ i) = s := hA₂
  rw [hlayer A₁ β₁ hsumA1', hlayer A₂ β₂ hsumA2']
  have hBrel : (∑ i, (A₁ i - s / 3) * β₁ i ^ 2)
        + (∑ i, (A₂ i - s / 3) * β₂ i ^ 2)
      = B + (1 / 4 - s / 3) * ((∑ i, β₁ i ^ 2) + (∑ i, β₂ i ^ 2)) := by
    dsimp [B]
    have hpt1 : ∀ i, (A₁ i - s / 3) * β₁ i ^ 2
        = (A₁ i - 1 / 4) * β₁ i ^ 2 + (1 / 4 - s / 3) * β₁ i ^ 2 := by intro i; ring
    have hpt2 : ∀ i, (A₂ i - s / 3) * β₂ i ^ 2
        = (A₂ i - 1 / 4) * β₂ i ^ 2 + (1 / 4 - s / 3) * β₂ i ^ 2 := by intro i; ring
    simp_rw [hpt1, hpt2]
    simp_rw [Finset.sum_add_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hz1 : (∑ i, (A₁ i - s / 3)) = 0 := by
    rw [Finset.sum_sub_distrib, hA₁, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num; ring
  have hz2 : (∑ i, (A₂ i - s / 3)) = 0 := by
    rw [Finset.sum_sub_distrib, hA₂, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num; ring
  dsimp [E, C]
  rw [hz1, hz2]
  linear_combination -24 * hBrel + (-24 * (1 / 4 - s / 3) + 8 * (3 * u - 14 / 5)) * hβ


private noncomputable def Jfun (W : Points 8) (m : ℕ) : ℝ :=
  ∑ p : Fin 4, ∑ q : Fin 4, (fourHeight W (swapSubset p q)) ^ m

private noncomputable def Nfun (Y Z : Points 4) (m : ℕ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    (((aLen Y i + aLen Z j + 2 * ⟪axis4 Y i, axis4 Z j⟫) / 4) ^ m
      + ((aLen Y i + aLen Z j - 2 * ⟪axis4 Y i, axis4 Z j⟫) / 4) ^ m)

private lemma cube_le_of_le {h t : ℝ} (ht : t ≤ h) :
    t ^ 3 ≤ (h + 2 / 5) * t ^ 2 + (-2 * h / 5 - 1 / 25) * t + h / 25 := by
  have hd : (h + 2 / 5) * t ^ 2 + (-2 * h / 5 - 1 / 25) * t + h / 25 - t ^ 3
      = (h - t) * (t - 1 / 5) ^ 2 := by ring
  have hnonneg : 0 ≤ (h - t) * (t - 1 / 5) ^ 2 :=
    mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg _)
  linarith


theorem verifiedM339_aux (hM334 : M334) (hM335 : M335) (hM337 : M337) (hM338 : M338) : M339 := by
  intro X Y Z h hbest
  rcases hbest with ⟨hcap, hbh, hnorm4, hsY, hsZ⟩
  rcases hnorm4 with ⟨⟨σ, hσY, hσZ⟩, hcY, hcZ⟩
  let W : Points 8 := fun i => X (σ i)
  have hYeq : ∀ i : Fin 4, Y i = Real.sqrt 3 • W (cast4 i) := by
    intro i; simpa [W, cast4] using hσY i
  have hZeq : ∀ i : Fin 4, Z i = Real.sqrt 3 • W (nat4 i) := by
    intro i; simpa [W, nat4] using hσZ i
  have hdesignX : design8 X := hcap.1
  have hdesignW : design8 W := design8_comp_perm X σ hdesignX
  have hcapW : capped8 W := capped8_comp_perm X σ hcap
  have hbhW : bestHeight W h := bestHeight_comp_perm X σ hbh
  have hcentW : ∑ i, W i = 0 := hdesignW.2.1
  have hunitW : ∀ i, ‖W i‖ = 1 := hdesignW.1.2
  have hDW : Design2 W := hdesignW.2
  have hYnorm : ∀ i : Fin 4, ‖Y i‖ = Real.sqrt 3 := by
    intro i
    rw [hYeq i, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 3), hunitW, mul_one]
  have hZnorm : ∀ i : Fin 4, ‖Z i‖ = Real.sqrt 3 := by
    intro i
    rw [hZeq i, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 3), hunitW, mul_one]
  have hcZn : ‖center4 Z‖ ^ 2 = h := by
    rw [hcZ, norm_neg]; exact hcY
  have hsumAY0 : ∑ i : Fin 3, aLen Y i = 3 - h := by
    have hh := layer_axes_sum Y (Real.sqrt 3) hYnorm
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hh
    linarith
  have hsumAZ0 : ∑ i : Fin 3, aLen Z i = 3 - h := by
    have hh := layer_axes_sum Z (Real.sqrt 3) hZnorm
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hh
    linarith
  have h338 : bestLayers X Y Z h := ⟨hcap, hbh, ⟨⟨σ, hσY, hσZ⟩, hcY, hcZ⟩, hsY, hsZ⟩
  have h338c := hM338 X Y Z h h338
  have hBsum : betaSum Y + betaSum Z = 2 * (1 - h) * h := h338c.1
  have hLD_eq : lengthDeviation Y h 2 + 4 * betaSum Y
      = lengthDeviation Z h 2 + 4 * betaSum Z := h338c.2.1

  set d : ℝ := 1 - h with hd
  set s : ℝ := 3 - h with hs
  set AY : Fin 3 → ℝ := aLen Y with hAY
  set AZ : Fin 3 → ℝ := aLen Z with hAZ
  set bY : Fin 3 → ℝ := beta4 Y with hbY
  set bZ : Fin 3 → ℝ := beta4 Z with hbZ
  set LY : ℝ := betaSum Y with hLY
  set LZ : ℝ := betaSum Z with hLZ
  set E : ℝ := lengthDeviation Y h 2 + lengthDeviation Z h 2 with hE
  set C : ℝ := lengthDeviation Y h 3 + lengthDeviation Z h 3 with hC
  set B : ℝ := (∑ i : Fin 3, (AY i - 1 / 4) * (bY i) ^ 2)
      + (∑ j : Fin 3, (AZ j - 1 / 4) * (bZ j) ^ 2) with hB
  have hsumAY : ∑ i : Fin 3, AY i = s := by
    simpa [hAY, hs] using hsumAY0
  have hsumAZ : ∑ i : Fin 3, AZ i = s := by
    simpa [hAZ, hs] using hsumAZ0
  have hLYsum : LY = ∑ i : Fin 3, (bY i) ^ 2 := by
    simp [hLY, hbY, betaSum]
  have hLZsum : LZ = ∑ i : Fin 3, (bZ i) ^ 2 := by
    simp [hLZ, hbZ, betaSum]
  have hLsum : LY + LZ = 2 * d * h := hBsum
  have hE2Y : lengthDeviation Y h 2 = (∑ i : Fin 3, (AY i) ^ 2) - s ^ 2 / 3 := by
    have hh := lengthDev_eq2 AY s hsumAY
    simpa [lengthDeviation, hAY, hs] using hh
  have hE2Z : lengthDeviation Z h 2 = (∑ i : Fin 3, (AZ i) ^ 2) - s ^ 2 / 3 := by
    have hh := lengthDev_eq2 AZ s hsumAZ
    simpa [lengthDeviation, hAZ, hs] using hh
  have hC3Y : lengthDeviation Y h 3 = (∑ i : Fin 3, (AY i) ^ 3)
      - s * (∑ i : Fin 3, (AY i) ^ 2) + 2 * s ^ 3 / 9 := by
    have hh := lengthDev_eq3 AY s hsumAY
    simpa [lengthDeviation, hAY, hs] using hh
  have hC3Z : lengthDeviation Z h 3 = (∑ i : Fin 3, (AZ i) ^ 3)
      - s * (∑ i : Fin 3, (AZ i) ^ 2) + 2 * s ^ 3 / 9 := by
    have hh := lengthDev_eq3 AZ s hsumAZ
    simpa [lengthDeviation, hAZ, hs] using hh
  have hP2 : (∑ i : Fin 3, (AY i) ^ 2) + (∑ i : Fin 3, (AZ i) ^ 2)
      = E + 2 * s ^ 2 / 3 := by
    rw [hE, hE2Y, hE2Z]; ring
  have hP3 : (∑ i : Fin 3, (AY i) ^ 3) + (∑ i : Fin 3, (AZ i) ^ 3)
      = C + s * E + 2 * s ^ 3 / 9 := by
    rw [hC, hC3Y, hC3Z, hE, hE2Y, hE2Z]
    ring

  have hrowY : ∀ i : Fin 3, ∑ j : Fin 3, (⟪axis4 Y i, axis4 Z j⟫) ^ 2
      = 2 * AY i - (AY i) ^ 2 - LY - (bY i) ^ 2 := by
    intro i
    have hh := cross_row_Y W Y Z h hDW hYeq hZeq hcZ hYnorm i
    simpa [hAY, hLY, hbY] using hh
  have hrowZ : ∀ j : Fin 3, ∑ i : Fin 3, (⟪axis4 Y i, axis4 Z j⟫) ^ 2
      = 2 * AZ j - (AZ j) ^ 2 - LZ - (bZ j) ^ 2 := by
    intro j
    have hh := cross_row_Z W Y Z h hDW hYeq hZeq hcZ hZnorm j
    simpa [hAZ, hLZ, hbZ] using hh

  have hKsumY : ∑ i : Fin 3, ∑ j : Fin 3, (⟪axis4 Y i, axis4 Z j⟫) ^ 2
      = 2 * s - (∑ i : Fin 3, (AY i) ^ 2) - 4 * LY := by
    have hstep : ∑ i : Fin 3, ∑ j : Fin 3, (⟪axis4 Y i, axis4 Z j⟫) ^ 2
        = ∑ i : Fin 3, (2 * AY i - (AY i) ^ 2 - LY - (bY i) ^ 2) :=
      Finset.sum_congr rfl fun i _ => hrowY i
    rw [hstep]
    have hsum : ∑ i : Fin 3, (2 * AY i - (AY i) ^ 2 - LY - (bY i) ^ 2)
        = 2 * (∑ i : Fin 3, AY i) - (∑ i : Fin 3, (AY i) ^ 2) - 3 * LY - LY := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← hLYsum]
      norm_num
    rw [hsum, hsumAY]
    ring
  have hKsumZ : ∑ j : Fin 3, ∑ i : Fin 3, (⟪axis4 Y i, axis4 Z j⟫) ^ 2
      = 2 * s - (∑ j : Fin 3, (AZ j) ^ 2) - 4 * LZ := by
    have hstep : ∑ j : Fin 3, ∑ i : Fin 3, (⟪axis4 Y i, axis4 Z j⟫) ^ 2
        = ∑ j : Fin 3, (2 * AZ j - (AZ j) ^ 2 - LZ - (bZ j) ^ 2) :=
      Finset.sum_congr rfl fun j _ => hrowZ j
    rw [hstep]
    have hsum : ∑ j : Fin 3, (2 * AZ j - (AZ j) ^ 2 - LZ - (bZ j) ^ 2)
        = 2 * (∑ j : Fin 3, AZ j) - (∑ j : Fin 3, (AZ j) ^ 2) - 3 * LZ - LZ := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← hLZsum]
      norm_num
    rw [hsum, hsumAZ]
    ring
  have hKsum := hKsumY
  have hKsum' : ∑ i : Fin 3, ∑ j : Fin 3, (⟪axis4 Y i, axis4 Z j⟫) ^ 2
      = 2 * s - ((∑ i : Fin 3, (AY i) ^ 2) + (∑ j : Fin 3, (AZ j) ^ 2)) / 2
        - 4 * d * h := by
    have hcomm : (∑ i : Fin 3, ∑ j : Fin 3, (⟪axis4 Y i, axis4 Z j⟫) ^ 2)
        = ∑ j : Fin 3, ∑ i : Fin 3, (⟪axis4 Y i, axis4 Z j⟫) ^ 2 := Finset.sum_comm
    have hP2eq : (∑ i : Fin 3, (AY i) ^ 2) + 4 * LY
        = (∑ j : Fin 3, (AZ j) ^ 2) + 4 * LZ := by
      have hl := hLD_eq
      rw [hE2Y, hE2Z] at hl
      dsimp [LY, LZ] at hl
      rw [hLY, hLZ]
      linarith
    linarith [hKsumY, hKsumZ, hcomm, hP2eq, hLsum]

  have hDKsum : ∑ i : Fin 3, ∑ j : Fin 3,
      (AY i + AZ j) * (⟪axis4 Y i, axis4 Z j⟫) ^ 2
      = 2 * ((∑ i : Fin 3, (AY i) ^ 2) + (∑ j : Fin 3, (AZ j) ^ 2))
        - ((∑ i : Fin 3, (AY i) ^ 3) + (∑ j : Fin 3, (AZ j) ^ 3))
        - 2 * s * d * h - B - d * h / 2 := by
    have hsplit := sum_D_mul_Ksq AY AZ (fun i j => ⟪axis4 Y i, axis4 Z j⟫)
    rw [hsplit]
    have htermY : ∑ i : Fin 3, AY i * (∑ j : Fin 3, (⟪axis4 Y i, axis4 Z j⟫) ^ 2)
        = 2 * (∑ i : Fin 3, (AY i) ^ 2) - (∑ i : Fin 3, (AY i) ^ 3)
          - LY * s - (∑ i : Fin 3, AY i * (bY i) ^ 2) := by
      have hr : ∑ i : Fin 3, AY i * (∑ j : Fin 3, (⟪axis4 Y i, axis4 Z j⟫) ^ 2)
          = ∑ i : Fin 3, AY i * (2 * AY i - (AY i) ^ 2 - LY - (bY i) ^ 2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hrowY i]
      rw [hr]
      have hsum : ∑ i : Fin 3, AY i * (2 * AY i - (AY i) ^ 2 - LY - (bY i) ^ 2)
          = 2 * (∑ i : Fin 3, (AY i) ^ 2) - (∑ i : Fin 3, (AY i) ^ 3)
            - LY * (∑ i : Fin 3, AY i) - (∑ i : Fin 3, AY i * (bY i) ^ 2) := by
        simp only [Fin.sum_univ_three]
        ring
      rw [hsum, hsumAY]
    have htermZ : ∑ j : Fin 3, AZ j * (∑ i : Fin 3, (⟪axis4 Y i, axis4 Z j⟫) ^ 2)
        = 2 * (∑ j : Fin 3, (AZ j) ^ 2) - (∑ j : Fin 3, (AZ j) ^ 3)
          - LZ * s - (∑ j : Fin 3, AZ j * (bZ j) ^ 2) := by
      have hr : ∑ j : Fin 3, AZ j * (∑ i : Fin 3, (⟪axis4 Y i, axis4 Z j⟫) ^ 2)
          = ∑ j : Fin 3, AZ j * (2 * AZ j - (AZ j) ^ 2 - LZ - (bZ j) ^ 2) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hrowZ j]
      rw [hr]
      have hsum : ∑ j : Fin 3, AZ j * (2 * AZ j - (AZ j) ^ 2 - LZ - (bZ j) ^ 2)
          = 2 * (∑ j : Fin 3, (AZ j) ^ 2) - (∑ j : Fin 3, (AZ j) ^ 3)
            - LZ * (∑ j : Fin 3, AZ j) - (∑ j : Fin 3, AZ j * (bZ j) ^ 2) := by
        simp only [Fin.sum_univ_three]
        ring
      rw [hsum, hsumAZ]
    rw [htermY, htermZ]
    have hbetaA : (∑ i : Fin 3, AY i * (bY i) ^ 2) + (∑ j : Fin 3, AZ j * (bZ j) ^ 2)
        = B + d * h / 2 := by
      have hLs : (∑ i : Fin 3, (bY i) ^ 2) + (∑ j : Fin 3, (bZ j) ^ 2) = 2 * d * h := by
        rw [← hLYsum, ← hLZsum]; exact hLsum
      have hpt1 : ∀ i : Fin 3, AY i * (bY i) ^ 2
          = (AY i - 1 / 4) * (bY i) ^ 2 + (1 / 4) * (bY i) ^ 2 := by intro i; ring
      have hpt2 : ∀ j : Fin 3, AZ j * (bZ j) ^ 2
          = (AZ j - 1 / 4) * (bZ j) ^ 2 + (1 / 4) * (bZ j) ^ 2 := by intro j; ring
      have hdh : d * h / 2 = (1 / 4) * ((∑ i : Fin 3, (bY i) ^ 2) + (∑ j : Fin 3, (bZ j) ^ 2)) := by
        rw [hLs]; ring
      rw [hB, hdh]
      simp_rw [hpt1, hpt2]
      simp only [Fin.sum_univ_three]
      ring
    have hprod : LY * s + LZ * s = 2 * s * d * h := by
      rw [← add_mul, hLsum]; ring
    linarith [hbetaA, hprod]


  have hN1 : Nfun Y Z 1 = 3 * s := by
    unfold Nfun
    simp only [← hAY, ← hAZ]
    have hpt : ∀ i j : Fin 3,
        ((AY i + AZ j + 2 * ⟪axis4 Y i, axis4 Z j⟫) / 4) ^ 1
          + ((AY i + AZ j - 2 * ⟪axis4 Y i, axis4 Z j⟫) / 4) ^ 1
          = (AY i + AZ j) / 2 := by intro i j; ring
    simp_rw [hpt]
    calc
      ∑ i : Fin 3, ∑ j : Fin 3, (AY i + AZ j) / 2
          = (1 / 2) * ∑ i : Fin 3, ∑ j : Fin 3, (AY i + AZ j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
      _ = (1 / 2) * (3 * (∑ i, AY i) + 3 * (∑ j, AZ j)) := by
            rw [sum_fin3_fin3_add]
      _ = 3 * s := by rw [hsumAY, hsumAZ]; ring

  have hN2 : Nfun Y Z 2 = (E + (8 / 3) * s ^ 2 + 8 * s - 16 * d * h) / 8 := by
    unfold Nfun
    simp only [← hAY, ← hAZ]
    have hpt : ∀ i j : Fin 3,
        ((AY i + AZ j + 2 * ⟪axis4 Y i, axis4 Z j⟫) / 4) ^ 2
          + ((AY i + AZ j - 2 * ⟪axis4 Y i, axis4 Z j⟫) / 4) ^ 2
          = ((AY i + AZ j) ^ 2 + 4 * (⟪axis4 Y i, axis4 Z j⟫) ^ 2) / 8 := by
      intro i j; exact zpm2 _ _
    simp_rw [hpt]
    have hsplit : (∑ i : Fin 3, ∑ j : Fin 3,
          ((AY i + AZ j) ^ 2 + 4 * (⟪axis4 Y i, axis4 Z j⟫) ^ 2) / 8)
        = ((∑ i : Fin 3, ∑ j : Fin 3, (AY i + AZ j) ^ 2)
            + 4 * (∑ i : Fin 3, ∑ j : Fin 3, (⟪axis4 Y i, axis4 Z j⟫) ^ 2)) / 8 := by
      simp only [Fin.sum_univ_three]
      ring
    rw [hsplit, sum_fin3_fin3_add_sq, hsumAY, hsumAZ, hKsum']
    nlinarith [hP2]

  have hN3 : Nfun Y Z 3 =
      (-9 * C + (24 - 6 * s) * E + 16 * s ^ 2 - (24 * s + 6) * d * h - 12 * B) / 32 := by
    unfold Nfun
    simp only [← hAY, ← hAZ]
    have hpt : ∀ i j : Fin 3,
        ((AY i + AZ j + 2 * ⟪axis4 Y i, axis4 Z j⟫) / 4) ^ 3
          + ((AY i + AZ j - 2 * ⟪axis4 Y i, axis4 Z j⟫) / 4) ^ 3
          = ((AY i + AZ j) ^ 3
              + 12 * (AY i + AZ j) * (⟪axis4 Y i, axis4 Z j⟫) ^ 2) / 32 := by
      intro i j; exact zpm3 _ _
    simp_rw [hpt]
    have hsplit : (∑ i : Fin 3, ∑ j : Fin 3,
          ((AY i + AZ j) ^ 3 + 12 * (AY i + AZ j) * (⟪axis4 Y i, axis4 Z j⟫) ^ 2) / 32)
        = ((∑ i : Fin 3, ∑ j : Fin 3, (AY i + AZ j) ^ 3)
            + 12 * (∑ i : Fin 3, ∑ j : Fin 3,
                (AY i + AZ j) * (⟪axis4 Y i, axis4 Z j⟫) ^ 2)) / 32 := by
      simp only [Fin.sum_univ_three]
      ring
    rw [hsplit, sum_fin3_fin3_add_cube, hsumAY, hsumAZ, hDKsum, hP3, hP2]
    nlinarith [hP2, hP3]

  have hdecomp (m : ℕ) : fourMoment W m = h ^ m + Jfun W m + Nfun Y Z m := by
    have hh := fourMoment_decomp W Y Z h hcentW hYeq hZeq hcZ m
    rw [hh, fourHeight_I0 W Y h hYeq hcY]
    simp only [Jfun, Nfun, ← hAY, ← hAZ]
  have hM1 : fourMoment W 1 = 15 := (hM334 W hdesignW).1
  have hM2 : fourMoment W 2 = 9 := (hM334 W hdesignW).2.1
  have hJ1 : Jfun W 1 = 15 - h - Nfun Y Z 1 := by
    have hd1 := hdecomp 1
    have hd1' : fourMoment W 1 = h + Jfun W 1 + Nfun Y Z 1 := by simpa using hd1
    linarith [hM1, hd1']
  have hJ2 : Jfun W 2 = 9 - h ^ 2 - Nfun Y Z 2 := by
    have hd2 := hdecomp 2
    have hd2' : fourMoment W 2 = h ^ 2 + Jfun W 2 + Nfun Y Z 2 := by simpa using hd2
    linarith [hM2, hd2']
  have hJ3bound : Jfun W 3 ≤ (h + 2 / 5) * Jfun W 2 + (-2 * h / 5 - 1 / 25) * Jfun W 1 + 16 * h / 25 := by
    unfold Jfun
    calc
      ∑ p : Fin 4, ∑ q : Fin 4, (fourHeight W (swapSubset p q)) ^ 3
          ≤ ∑ p : Fin 4, ∑ q : Fin 4,
              ((h + 2 / 5) * (fourHeight W (swapSubset p q)) ^ 2
                + (-2 * h / 5 - 1 / 25) * (fourHeight W (swapSubset p q)) + h / 25) := by
            refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
            exact cube_le_of_le (swap_height_le W Y Z h hbhW hYeq hZeq hcZ p q)
      _ = (h + 2 / 5) * (∑ p : Fin 4, ∑ q : Fin 4, (fourHeight W (swapSubset p q)) ^ 2)
            + (-2 * h / 5 - 1 / 25) * (∑ p : Fin 4, ∑ q : Fin 4, (fourHeight W (swapSubset p q)) ^ 1)
            + 16 * h / 25 := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            norm_num
            ring

  have hup : fourMoment W 3 ≤ rhs d E C B := by
    have hd3 := hdecomp 3
    have hd3' : fourMoment W 3 = h ^ 3 + Jfun W 3 + Nfun Y Z 3 := by simpa using hd3
    have hstep : fourMoment W 3 ≤ h ^ 3 + Nfun Y Z 3
        + (h + 2 / 5) * Jfun W 2 + (-2 * h / 5 - 1 / 25) * Jfun W 1 + 16 * h / 25 := by
      linarith [hd3', hJ3bound]
    have heq : h ^ 3 + Nfun Y Z 3 + (h + 2 / 5) * Jfun W 2
        + (-2 * h / 5 - 1 / 25) * Jfun W 1 + 16 * h / 25 = rhs d E C B := by
      rw [hJ1, hJ2, hN1, hN2, hN3]
      unfold rhs
      rw [hs, hd]
      ring
    linarith [hstep, heq]

  have hterm_nonneg : ∀ p ∈ edgeSet, 0 ≤ (1 - tW W p) * (tW W p + 9 / 5) ^ 2 := by
    intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hmax : ⟪W p.1, W p.2⟫ ≤ 1 / 3 := hcapW.2 p.1 p.2 hlt
    have ht : tW W p ≤ 1 := by
      unfold tW dGram
      linarith
    exact mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg _)

  let f : Fin 8 × Fin 8 → ℝ := fun p => (1 - tW W p) * (tW W p + 9 / 5) ^ 2
  have hfour := fourMoment_three_edge W hM335 hcapW
  have hsplit := edge_sum_split f
  have hnonneg : 0 ≤ ∑ p ∈ edgeSet,
      if ¬((p.1 ∈ I0 ∧ p.2 ∈ I0) ∨ (p.1 ∈ J0 ∧ p.2 ∈ J0)) then f p else 0 := by
    refine Finset.sum_nonneg fun p hp => ?_
    by_cases h : ((p.1 ∈ I0 ∧ p.2 ∈ I0) ∨ (p.1 ∈ J0 ∧ p.2 ∈ J0))
    · simp [h]
    · simp [h, f, hterm_nonneg p hp]
  have hintraI0 : (∑ p ∈ edgeSet, if p.1 ∈ I0 ∧ p.2 ∈ I0 then f p else 0)
      = 8 * edgeLambda AY bY h := by
    rw [sum_edge_I0 f]
    have hh := layer_edge_sum W Y cast4 h hYeq hYnorm hcY
    simpa [f, hAY, hbY] using hh
  have hintraJ0 : (∑ p ∈ edgeSet, if p.1 ∈ J0 ∧ p.2 ∈ J0 then f p else 0)
      = 8 * edgeLambda AZ bZ h := by
    rw [sum_edge_J0 f]
    have hh := layer_edge_sum W Z nat4 h hZeq hZnorm hcZn
    simpa [f, hAZ, hbZ] using hh

  have hE' : E = (∑ i : Fin 3, (AY i - (2 + d) / 3) ^ 2)
      + (∑ i : Fin 3, (AZ i - (2 + d) / 3) ^ 2) := by
    have hfrac : (3 - h) / 3 = (2 + d) / 3 := by rw [hd]; ring
    rw [hE]
    unfold lengthDeviation
    rw [← hfrac]
  have hC' : C = (∑ i : Fin 3, (AY i - (2 + d) / 3) ^ 3)
      + (∑ i : Fin 3, (AZ i - (2 + d) / 3) ^ 3) := by
    have hfrac : (3 - h) / 3 = (2 + d) / 3 := by rw [hd]; ring
    rw [hC]
    unfold lengthDeviation
    rw [← hfrac]
  have hedgeLambda_sum : edgeLambda AY bY h + edgeLambda AZ bZ h = edgeSum d E C B := by
    have hA1 : ∑ i, AY i = 2 + d := by rw [hsumAY, hs, hd]; ring
    have hA2 : ∑ i, AZ i = 2 + d := by rw [hsumAZ, hs, hd]; ring
    have hβ : (∑ i, (bY i) ^ 2) + (∑ i, (bZ i) ^ 2) = 2 * d * (1 - d) := by
      rw [← hLYsum, ← hLZsum, hLsum, hd]; ring
    have hLHS : edgeLambda AY bY h + edgeLambda AZ bZ h
        = (∑ i, (Fpoly (1 + d - AY i + 2 * bY i)
            + Fpoly (1 + d - AY i - 2 * bY i)))
          + (∑ i, (Fpoly (1 + d - AZ i + 2 * bZ i)
            + Fpoly (1 + d - AZ i - 2 * bZ i))) := by
      rw [edgeLambda_eq AY bY h, edgeLambda_eq AZ bZ h]
    rw [hLHS]
    have hident := edgeSum_identity AY AZ bY bZ d hA1 hA2 hβ
    rw [hident]
    simp only [edgeSum]
    rw [← hE', ← hC', ← hB]

  have hlow : 63 / 10 + edgeSum d E C B / 64 ≤ fourMoment W 3 := by
    have hintra_sum : (∑ p ∈ edgeSet, if p.1 ∈ I0 ∧ p.2 ∈ I0 then f p else 0)
        + (∑ p ∈ edgeSet, if p.1 ∈ J0 ∧ p.2 ∈ J0 then f p else 0)
        = 8 * edgeSum d E C B := by
      rw [hintraI0, hintraJ0, ← mul_add, hedgeLambda_sum]
    have hall_ge : (∑ p ∈ edgeSet, if p.1 ∈ I0 ∧ p.2 ∈ I0 then f p else 0)
        + (∑ p ∈ edgeSet, if p.1 ∈ J0 ∧ p.2 ∈ J0 then f p else 0)
        ≤ ∑ p ∈ edgeSet, f p := by
      linarith [hsplit, hnonneg]
    have hfour' : fourMoment W 3 = 63 / 10 + (1 / 512 : ℝ) * ∑ p ∈ edgeSet, f p := by
      simpa [f] using hfour
    rw [hfour']
    have h8 : 8 * edgeSum d E C B ≤ ∑ p ∈ edgeSet, f p := by
      rw [← hintra_sum]; exact hall_ge
    have h8' : (1 / 512 : ℝ) * (8 * edgeSum d E C B)
        ≤ (1 / 512 : ℝ) * ∑ p ∈ edgeSet, f p :=
      mul_le_mul_of_nonneg_left h8 (by norm_num)
    have hdiv : edgeSum d E C B / 64 = (1 / 512 : ℝ) * (8 * edgeSum d E C B) := by ring
    rw [hdiv]
    linarith [h8']

  have hineq : 63 / 10 + edgeSum d E C B / 64 ≤ rhs d E C B := le_trans hlow hup
  have hG := necessary d E C B hineq
  have hG_eq : G d E C = 8 / 225 * (254 - 1347 * d - 3090 * d ^ 2 + 3400 * d ^ 3)
      + (41 / 5 - 4 * d) * E - 8 * C := by
    unfold G; ring
  rw [hG_eq] at hG
  simpa using hG

end M339Work

open M339Work in
theorem verifiedM339 (hM334 : M334) (hM335 : M335) (hM337 : M337) (hM338 : M338) : M339 :=
  M339Work.verifiedM339_aux hM334 hM335 hM337 hM338

end Sphere.Proofs
