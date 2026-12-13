import SphereTasks.Part1A

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

namespace M101Work

private lemma inner_eq_sum_fin3 (x y : E) : ⟪x, y⟫ = ∑ b : Fin 3, x b * y b := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma xyz0 (a b c : ℝ) : (xyz a b c) 0 = a := rfl
private lemma xyz1 (a b c : ℝ) : (xyz a b c) 1 = b := rfl
private lemma xyz2 (a b c : ℝ) : (xyz a b c) 2 = c := rfl

private lemma ext_fin3 {u v : E} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext ⟨d, hd⟩
  match d with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2

private lemma inner_fin3 (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [inner_eq_sum_fin3, Fin.sum_univ_three]

private def cross (a b : E) : E :=
  xyz (a 1 * b 2 - a 2 * b 1) (a 2 * b 0 - a 0 * b 2) (a 0 * b 1 - a 1 * b 0)

private lemma cross_inner_left (a b : E) : ⟪a, cross a b⟫ = 0 := by
  simp only [inner_fin3, cross, xyz]
  change a 0 * (a 1 * b 2 - a 2 * b 1) + a 1 * (a 2 * b 0 - a 0 * b 2) +
      a 2 * (a 0 * b 1 - a 1 * b 0) = 0
  ring

private lemma cross_inner_right (a b : E) : ⟪b, cross a b⟫ = 0 := by
  simp only [inner_fin3, cross, xyz]
  change b 0 * (a 1 * b 2 - a 2 * b 1) + b 1 * (a 2 * b 0 - a 0 * b 2) +
      b 2 * (a 0 * b 1 - a 1 * b 0) = 0
  ring

private lemma cross_norm_sq (a b : E) :
    ⟪cross a b, cross a b⟫ = ⟪a, a⟫ * ⟪b, b⟫ - ⟪a, b⟫ ^ 2 := by
  simp only [inner_fin3, cross, xyz]
  change (a 1 * b 2 - a 2 * b 1) * (a 1 * b 2 - a 2 * b 1) +
      (a 2 * b 0 - a 0 * b 2) * (a 2 * b 0 - a 0 * b 2) +
      (a 0 * b 1 - a 1 * b 0) * (a 0 * b 1 - a 1 * b 0) =
    (a 0 * a 0 + a 1 * a 1 + a 2 * a 2) * (b 0 * b 0 + b 1 * b 1 + b 2 * b 2) -
      (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) ^ 2
  ring

private lemma lagrange_vec (a b v : E) :
    (⟪a, a⟫ * ⟪b, b⟫ - ⟪a, b⟫ ^ 2) • v =
      (⟪b, b⟫ * ⟪a, v⟫ - ⟪a, b⟫ * ⟪b, v⟫) • a +
      (⟪a, a⟫ * ⟪b, v⟫ - ⟪a, b⟫ * ⟪a, v⟫) • b +
      ⟪cross a b, v⟫ • cross a b := by
  refine ext_fin3 ?_ ?_ ?_ <;>
    (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_fin3, cross, xyz0, xyz1, xyz2]; ring)

private structure OrthoFrame (a₀ a₁ a₂ : E) : Prop where
  n0 : ⟪a₀, a₀⟫ = 1
  n1 : ⟪a₁, a₁⟫ = 1
  n2 : ⟪a₂, a₂⟫ = 1
  o01 : ⟪a₀, a₁⟫ = 0
  o02 : ⟪a₀, a₂⟫ = 0
  o12 : ⟪a₁, a₂⟫ = 0
  parseval : ∀ x y : E,
    ⟪a₀, x⟫ * ⟪a₀, y⟫ + ⟪a₁, x⟫ * ⟪a₁, y⟫ + ⟪a₂, x⟫ * ⟪a₂, y⟫ = ⟪x, y⟫

private lemma frame_decomp {a₀ a₁ a₂ : E} (hf : OrthoFrame a₀ a₁ a₂) (x : E) :
    x = ⟪a₀, x⟫ • a₀ + ⟪a₁, x⟫ • a₁ + ⟪a₂, x⟫ • a₂ := by
  have hsq : ⟪x - (⟪a₀, x⟫ • a₀ + ⟪a₁, x⟫ • a₁ + ⟪a₂, x⟫ • a₂),
      x - (⟪a₀, x⟫ • a₀ + ⟪a₁, x⟫ • a₁ + ⟪a₂, x⟫ • a₂)⟫ = 0 := by
    have ho10 : ⟪a₁, a₀⟫ = 0 := by rw [real_inner_comm, hf.o01]
    have ho20 : ⟪a₂, a₀⟫ = 0 := by rw [real_inner_comm, hf.o02]
    have ho21 : ⟪a₂, a₁⟫ = 0 := by rw [real_inner_comm, hf.o12]
    have hx0 : ⟪x, a₀⟫ = ⟪a₀, x⟫ := (real_inner_comm x a₀).symm
    have hx1 : ⟪x, a₁⟫ = ⟪a₁, x⟫ := (real_inner_comm x a₁).symm
    have hx2 : ⟪x, a₂⟫ = ⟪a₂, x⟫ := (real_inner_comm x a₂).symm
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
      hf.n0, hf.n1, hf.n2, hf.o01, hf.o02, hf.o12, ho10, ho20, ho21, hx0, hx1, hx2]
    have hp := hf.parseval x x
    linarith
  rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hsq
  exact hsq

private lemma complete_from_one (x : E) (hx : ⟪x, x⟫ = 1) :
    ∃ u₁ u₂ : E, OrthoFrame x u₁ u₂ := by
  have hnorm : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
    rw [inner_fin3] at hx; linarith
  by_cases h01 : x 0 ^ 2 + x 1 ^ 2 = 0
  · have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx2 : x 2 ^ 2 = 1 := by linarith
    refine ⟨xyz 1 0 0, xyz 0 1 0, ⟨hx, ?_, ?_, ?_, ?_, ?_, fun y z => ?_⟩⟩
    · simp only [inner_fin3, xyz0, xyz1, xyz2]; ring
    · simp only [inner_fin3, xyz0, xyz1, xyz2]; ring
    · simp only [inner_fin3, xyz0, xyz1, xyz2]; rw [hx0]; ring
    · simp only [inner_fin3, xyz0, xyz1, xyz2]; rw [hx1]; ring
    · simp only [inner_fin3, xyz0, xyz1, xyz2]; ring
    · simp only [inner_fin3, xyz0, xyz1, xyz2]
      rw [hx0, hx1]; ring_nf; rw [hx2]; ring
  · have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h01)
    let r := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hr_sq : r ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt hpos.le
    refine ⟨xyz (-x 1 / r) (x 0 / r) 0, xyz (-x 0 * x 2 / r) (-x 1 * x 2 / r) r,
      ⟨hx, ?_, ?_, ?_, ?_, ?_, fun y z => ?_⟩⟩
    · simp only [inner_fin3, xyz0, xyz1, xyz2]
      field_simp [hr_pos.ne']; linarith [hr_sq]
    · simp only [inner_fin3, xyz0, xyz1, xyz2]
      field_simp [hr_pos.ne']
      ring_nf
      rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr_sq, show x 2 ^ 2 = 1 - x 0 ^ 2 - x 1 ^ 2 by linarith]
      ring
    · simp only [inner_fin3, xyz0, xyz1, xyz2]
      ring
    · simp only [inner_fin3, xyz0, xyz1, xyz2]
      field_simp [hr_pos.ne']; ring_nf; rw [hr_sq]; ring
    · simp only [inner_fin3, xyz0, xyz1, xyz2]
      ring
    · simp only [inner_fin3, xyz0, xyz1, xyz2]
      field_simp [hr_pos.ne']
      ring_nf
      rw [hr_sq]
      ring_nf
      rw [show x 2 ^ 2 = 1 - x 0 ^ 2 - x 1 ^ 2 by linarith]
      rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr_sq]
      ring

private lemma complete_from_two (a₀ a₁ : E) (h0 : ⟪a₀, a₀⟫ = 1) (h1 : ⟪a₁, a₁⟫ = 1)
    (h01 : ⟪a₀, a₁⟫ = 0) :
    OrthoFrame a₀ a₁ (cross a₀ a₁) ∧ OrthoFrame a₀ a₁ (-cross a₀ a₁) := by
  have hnorm : ⟪cross a₀ a₁, cross a₀ a₁⟫ = 1 := by
    rw [cross_norm_sq, h0, h1, h01]; norm_num
  have hp : ∀ x y : E,
      ⟪a₀, x⟫ * ⟪a₀, y⟫ + ⟪a₁, x⟫ * ⟪a₁, y⟫ + ⟪cross a₀ a₁, x⟫ * ⟪cross a₀ a₁, y⟫ = ⟪x, y⟫ := by
    intro x y
    have hlag := lagrange_vec a₀ a₁ x
    rw [h0, h1, h01] at hlag
    simp only [mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      one_smul, zero_mul] at hlag
    have hinner := congrArg (fun z => ⟪z, y⟫) hlag
    rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left] at hinner
    simp only [conj_trivial, one_mul] at hinner
    linarith [hinner]
  refine ⟨⟨h0, h1, hnorm, h01, cross_inner_left a₀ a₁, cross_inner_right a₀ a₁, hp⟩,
    ⟨h0, h1, by rw [inner_neg_left, inner_neg_right, neg_neg, hnorm],
      h01, by rw [inner_neg_right, cross_inner_left, neg_zero],
      by rw [inner_neg_right, cross_inner_right, neg_zero],
      fun x y => by simp only [inner_neg_left, neg_mul, mul_neg, neg_neg, hp]⟩⟩

private noncomputable def iso_of_frames {a₀ a₁ a₂ b₀ b₁ b₂ : E}
    (ha : OrthoFrame a₀ a₁ a₂) (hb : OrthoFrame b₀ b₁ b₂) : O :=
  let L : E →ₗᵢ[ℝ] E :=
    { toLinearMap :=
        { toFun := fun x => ⟪a₀, x⟫ • b₀ + ⟪a₁, x⟫ • b₁ + ⟪a₂, x⟫ • b₂
          map_add' := fun x y => by
            simp only [inner_add_right, add_smul]
            abel
          map_smul' := fun c x => by
            simp only [inner_smul_right, RingHom.id_apply, smul_add, smul_smul] }
      norm_map' := fun x => by
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        have hb10 : ⟪b₁, b₀⟫ = 0 := by rw [real_inner_comm, hb.o01]
        have hb20 : ⟪b₂, b₀⟫ = 0 := by rw [real_inner_comm, hb.o02]
        have hb21 : ⟪b₂, b₁⟫ = 0 := by rw [real_inner_comm, hb.o12]
        simp only [← real_inner_self_eq_norm_sq, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
          hb.n0, hb.n1, hb.n2, hb.o01, hb.o02, hb.o12, hb10, hb20, hb21]
        have hp := ha.parseval x x
        linarith }
  L.toLinearIsometryEquiv rfl

private lemma gram_align {n : ℕ} (X Y : Points n) (hG : ∀ i j, ⟪X i, X j⟫ = ⟪Y i, Y j⟫) :
    ∃ Q : O, ∀ i, X i = Q (Y i) := by
  by_cases hzero : ∀ i, Y i = 0
  · refine ⟨LinearIsometryEquiv.refl ℝ E, fun i => ?_⟩
    have hYi := hzero i
    have hXi : X i = 0 := by
      have hsq : ‖X i‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, hG i i, hYi, inner_zero_left]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    simp [hXi, hYi]
  · push Not at hzero
    obtain ⟨i₀, hi₀⟩ := hzero
    have hny0 : 0 < ‖Y i₀‖ := norm_pos_iff.mpr hi₀
    have hnx0 : ‖X i₀‖ = ‖Y i₀‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hG i₀ i₀]
    let a₀ : E := (1 / ‖Y i₀‖) • Y i₀
    let b₀ : E := (1 / ‖X i₀‖) • X i₀
    have ha₀ : ⟪a₀, a₀⟫ = 1 := by
      rw [inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq]
      field_simp [hny0.ne']
    have hb₀ : ⟪b₀, b₀⟫ = 1 := by
      rw [inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq, hnx0]
      field_simp [hny0.ne']
    have h0_eq (i : Fin n) : ⟪b₀, X i⟫ = ⟪a₀, Y i⟫ := by
      rw [inner_smul_left, inner_smul_left, hnx0, hG i₀ i]
    by_cases hline : ∀ i, ⟪Y i, Y i⟫ - ⟪a₀, Y i⟫ ^ 2 = 0
    · obtain ⟨a₁, a₂, ha⟩ := complete_from_one a₀ ha₀
      obtain ⟨b₁, b₂, hb⟩ := complete_from_one b₀ hb₀
      refine ⟨iso_of_frames ha hb, fun i => ?_⟩
      have ha12 : ⟪a₁, Y i⟫ = 0 ∧ ⟪a₂, Y i⟫ = 0 := by
        have hp := ha.parseval (Y i) (Y i)
        have hli := hline i
        have h1sq : ⟪a₁, Y i⟫ ^ 2 = 0 := by nlinarith [sq_nonneg ⟪a₁, Y i⟫, sq_nonneg ⟪a₂, Y i⟫]
        have h2sq : ⟪a₂, Y i⟫ ^ 2 = 0 := by nlinarith [sq_nonneg ⟪a₁, Y i⟫, sq_nonneg ⟪a₂, Y i⟫]
        exact ⟨sq_eq_zero_iff.mp h1sq, sq_eq_zero_iff.mp h2sq⟩
      have hb12 : ⟪b₁, X i⟫ = 0 ∧ ⟪b₂, X i⟫ = 0 := by
        have hp := hb.parseval (X i) (X i)
        have hli := hline i
        rw [← hG i i, ← h0_eq i] at hli
        have h1sq : ⟪b₁, X i⟫ ^ 2 = 0 := by nlinarith [sq_nonneg ⟪b₁, X i⟫, sq_nonneg ⟪b₂, X i⟫]
        have h2sq : ⟪b₂, X i⟫ ^ 2 = 0 := by nlinarith [sq_nonneg ⟪b₁, X i⟫, sq_nonneg ⟪b₂, X i⟫]
        exact ⟨sq_eq_zero_iff.mp h1sq, sq_eq_zero_iff.mp h2sq⟩
      change X i = ⟪a₀, Y i⟫ • b₀ + ⟪a₁, Y i⟫ • b₁ + ⟪a₂, Y i⟫ • b₂
      rw [ha12.1, ha12.2, zero_smul, zero_smul, add_zero, add_zero, ← h0_eq i]
      conv_lhs => rw [frame_decomp hb (X i), hb12.1, hb12.2, zero_smul, zero_smul, add_zero, add_zero]
    · push Not at hline
      obtain ⟨i₁, hi₁⟩ := hline
      let ya₁ := Y i₁ - ⟪a₀, Y i₁⟫ • a₀
      let xb₁ := X i₁ - ⟪b₀, X i₁⟫ • b₀
      have hya_sq : ⟪ya₁, ya₁⟫ = ⟪Y i₁, Y i₁⟫ - ⟪a₀, Y i₁⟫ ^ 2 := by
        simp only [ya₁, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          conj_trivial, ha₀, real_inner_comm (Y i₁) a₀]
        ring
      have hxb_sq : ⟪xb₁, xb₁⟫ = ⟪X i₁, X i₁⟫ - ⟪b₀, X i₁⟫ ^ 2 := by
        simp only [xb₁, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          conj_trivial, hb₀, real_inner_comm (X i₁) b₀]
        ring
      have hy_pos : 0 < ‖ya₁‖ := by
        rw [norm_pos_iff]
        intro h0
        apply hi₁
        rw [← hya_sq, real_inner_self_eq_norm_sq, h0, norm_zero]
        norm_num
      have hxy_norm : ‖xb₁‖ = ‖ya₁‖ := by
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hxb_sq, hya_sq,
          hG i₁ i₁, h0_eq i₁]
      let a₁ : E := (1 / ‖ya₁‖) • ya₁
      let b₁ : E := (1 / ‖xb₁‖) • xb₁
      have ha₁ : ⟪a₁, a₁⟫ = 1 := by
        rw [inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq]
        field_simp [hy_pos.ne']
      have hb₁ : ⟪b₁, b₁⟫ = 1 := by
        rw [inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq, hxy_norm]
        field_simp [hy_pos.ne']
      have ha01 : ⟪a₀, a₁⟫ = 0 := by
        rw [inner_smul_right, inner_sub_right, inner_smul_right, ha₀]
        ring
      have hb01 : ⟪b₀, b₁⟫ = 0 := by
        rw [inner_smul_right, inner_sub_right, inner_smul_right, hb₀]
        ring
      have h1_eq (i : Fin n) : ⟪b₁, X i⟫ = ⟪a₁, Y i⟫ := by
        dsimp only [b₁, a₁]
        rw [inner_smul_left, inner_smul_left, conj_trivial, conj_trivial, hxy_norm]
        simp only [xb₁, ya₁, inner_sub_left, inner_smul_left, conj_trivial, h0_eq i₁, h0_eq i, hG i₁ i]
      obtain ⟨ha_pos, _⟩ := complete_from_two a₀ a₁ ha₀ ha₁ ha01
      obtain ⟨hb_pos, hb_neg⟩ := complete_from_two b₀ b₁ hb₀ hb₁ hb01
      by_cases h2zero : ∀ i, ⟪cross a₀ a₁, Y i⟫ = 0
      · refine ⟨iso_of_frames ha_pos hb_pos, fun i => ?_⟩
        have hb2 : ⟪cross b₀ b₁, X i⟫ = 0 := by
          have hp1 := ha_pos.parseval (Y i) (Y i)
          have hp2 := hb_pos.parseval (X i) (X i)
          rw [h2zero i, ← hG i i, ← h0_eq i, ← h1_eq i] at hp1
          have hsq : ⟪cross b₀ b₁, X i⟫ ^ 2 = 0 := by linarith
          exact sq_eq_zero_iff.mp hsq
        change X i = ⟪a₀, Y i⟫ • b₀ + ⟪a₁, Y i⟫ • b₁ + ⟪cross a₀ a₁, Y i⟫ • cross b₀ b₁
        rw [h2zero i, zero_smul, add_zero, ← h0_eq i, ← h1_eq i]
        conv_lhs => rw [frame_decomp hb_pos (X i), hb2, zero_smul, add_zero]
      · push Not at h2zero
        obtain ⟨i₂, hi₂⟩ := h2zero
        have hsq2 : ⟪cross b₀ b₁, X i₂⟫ ^ 2 = ⟪cross a₀ a₁, Y i₂⟫ ^ 2 := by
          have hp1 := ha_pos.parseval (Y i₂) (Y i₂)
          have hp2 := hb_pos.parseval (X i₂) (X i₂)
          rw [← hG i₂ i₂, ← h0_eq i₂, ← h1_eq i₂] at hp1
          linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq2 with hsame | hopp
        · refine ⟨iso_of_frames ha_pos hb_pos, fun i => ?_⟩
          have h2_eq (i : Fin n) : ⟪cross b₀ b₁, X i⟫ = ⟪cross a₀ a₁, Y i⟫ := by
            have hp1 := ha_pos.parseval (Y i) (Y i₂)
            have hp2 := hb_pos.parseval (X i) (X i₂)
            rw [← hG i i₂, ← h0_eq i, ← h0_eq i₂, ← h1_eq i, ← h1_eq i₂] at hp1
            rw [hsame] at hp2
            have hmul : ⟪cross b₀ b₁, X i⟫ * ⟪cross a₀ a₁, Y i₂⟫ =
                ⟪cross a₀ a₁, Y i⟫ * ⟪cross a₀ a₁, Y i₂⟫ := by linarith
            exact mul_right_cancel₀ hi₂ hmul
          change X i = ⟪a₀, Y i⟫ • b₀ + ⟪a₁, Y i⟫ • b₁ + ⟪cross a₀ a₁, Y i⟫ • cross b₀ b₁
          rw [← h0_eq i, ← h1_eq i, ← h2_eq i]
          exact frame_decomp hb_pos (X i)
        · refine ⟨iso_of_frames ha_pos hb_neg, fun i => ?_⟩
          have h2_eq (i : Fin n) : ⟪-cross b₀ b₁, X i⟫ = ⟪cross a₀ a₁, Y i⟫ := by
            have hp1 := ha_pos.parseval (Y i) (Y i₂)
            have hp2 := hb_neg.parseval (X i) (X i₂)
            have hneg2 : ⟪-cross b₀ b₁, X i₂⟫ = ⟪cross a₀ a₁, Y i₂⟫ := by
              rw [inner_neg_left, hopp, neg_neg]
            rw [← hG i i₂, ← h0_eq i, ← h0_eq i₂, ← h1_eq i, ← h1_eq i₂] at hp1
            rw [hneg2] at hp2
            have hmul : ⟪-cross b₀ b₁, X i⟫ * ⟪cross a₀ a₁, Y i₂⟫ =
                ⟪cross a₀ a₁, Y i⟫ * ⟪cross a₀ a₁, Y i₂⟫ := by linarith
            exact mul_right_cancel₀ hi₂ hmul
          change X i = ⟪a₀, Y i⟫ • b₀ + ⟪a₁, Y i⟫ • b₁ + ⟪cross a₀ a₁, Y i⟫ • (-cross b₀ b₁)
          rw [← h0_eq i, ← h1_eq i, ← h2_eq i]
          exact frame_decomp hb_neg (X i)

end M101Work
open M101Work

theorem verifiedM101 : M101 := by
  intro n X Y
  have halign : ∀ σ : Equiv.Perm (Fin n),
      (∀ i j, ⟪X i, X j⟫ = ⟪Y (σ i), Y (σ j)⟫) →
      ∃ Q : O, ∀ i, X i = Q (Y (σ i)) :=
    fun σ hG => gram_align X (fun i => Y (σ i)) hG
  refine ⟨?_, halign⟩
  rw [Sphere.shape_eq_iff]
  constructor
  · rintro ⟨Q, σ, hQ⟩
    refine ⟨σ, fun i j => ?_⟩
    rw [hQ i, hQ j, LinearIsometryEquiv.inner_map_map]
  · rintro ⟨σ, hG⟩
    obtain ⟨Q, hQ⟩ := halign σ hG
    exact ⟨Q, σ, hQ⟩

end Sphere.Proofs
