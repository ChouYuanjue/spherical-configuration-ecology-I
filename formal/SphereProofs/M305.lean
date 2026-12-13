import SphereTasks.Part3
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

namespace M305Work

private lemma inner_eq_sum_fin3 (x y : E) : ⟪x, y⟫ = ∑ a : Fin 3, x.ofLp a * y.ofLp a := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma isDesign2_affineFull {n : ℕ} (hn : n = 7 ∨ n = 8) (X : Points n)
    (hdes : IsDesign2 X) : affineFull X := by
  rcases hdes with ⟨hcent, hdes2⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    rcases hn with rfl | rfl <;> norm_num
  intro b c hc
  have hsum : ∑ i : Fin n, ⟪X i, b⟫ = ∑ _i : Fin n, c :=
    Finset.sum_congr rfl fun i _ => hc i
  rw [← sum_inner, hcent, inner_zero_left, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have hc0 : c = 0 := (mul_eq_zero.mp hsum.symm).resolve_left hn_pos.ne'
  have hsq : ∑ i : Fin n, ⟪X i, b⟫ ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hc i, hc0, sq, zero_mul]
  have hnorm : ∑ i : Fin n, ⟪X i, b⟫ ^ 2 = ((n : ℝ) / 3) * ‖b‖ ^ 2 := by
    have h1 : ∀ i : Fin n, ⟪X i, b⟫ ^ 2 =
        ∑ a : Fin 3, ∑ d : Fin 3, b.ofLp a * b.ofLp d * ((X i).ofLp a * (X i).ofLp d) := by
      intro i
      rw [inner_eq_sum_fin3, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : (∑ a : Fin 3, ∑ i : Fin n, ∑ d : Fin 3,
        b.ofLp a * b.ofLp d * ((X i).ofLp a * (X i).ofLp d)) =
        ∑ a : Fin 3, ∑ d : Fin 3, b.ofLp a * b.ofLp d * (∑ i : Fin n, (X i).ofLp a * (X i).ofLp d) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.mul_sum]
    rw [h2]
    have h3 : (∑ a : Fin 3, ∑ d : Fin 3,
        b.ofLp a * b.ofLp d * (∑ i : Fin n, (X i).ofLp a * (X i).ofLp d)) =
        ((n : ℝ) / 3) * ∑ a : Fin 3, b.ofLp a ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · simp [hdes2 a a]; ring
      · intro d _ hda; simp [hdes2 a d, hda.symm]
      · simp
    have hnb : ‖b‖ ^ 2 = ∑ a : Fin 3, b.ofLp a ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_eq_sum_fin3]
      refine Finset.sum_congr rfl fun a _ => (sq _).symm
    rw [h3, hnb]
  rw [hsq] at hnorm
  have hb0_sq : ‖b‖ ^ 2 = 0 := (mul_eq_zero.mp hnorm.symm).resolve_left (by linarith)
  exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp hb0_sq), hc0⟩

private lemma exists_vec_of_det_eq_zero (B : Form3)
    (hdet : (Matrix.of B).det = 0) : ∃ b : E, b ≠ 0 ∧ qact B b = 0 := by
  obtain ⟨v, hvne, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨WithLp.toLp 2 v, ?_, ?_⟩
  · intro h0
    apply hvne
    funext i
    exact congrArg (fun x : E => x.ofLp i) h0
  · ext i
    have hi := congr_fun hmul i
    simpa [qact, Matrix.mulVec, dotProduct] using hi

private lemma qact_smul_add (A0 A1 : Form3) (t : ℝ) (x : E) :
    qact (A0 + t • A1) x = qact A0 x + t • qact A1 x := by
  ext i
  simp [qact, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

private def det9 (m00 m01 m02 m10 m11 m12 m20 m21 m22 : ℝ) : ℝ :=
  m00 * (m11 * m22 - m12 * m21) - m01 * (m10 * m22 - m12 * m20) +
    m02 * (m10 * m21 - m11 * m20)

private lemma det_of_form3 (M : Form3) :
    (Matrix.of M).det =
      det9 (M 0 0) (M 0 1) (M 0 2) (M 1 0) (M 1 1) (M 1 2) (M 2 0) (M 2 1) (M 2 2) := by
  simp [det9, Matrix.det_fin_three]
  ring

private lemma det_add_smul_eq (A0 A1 : Form3) (t : ℝ) :
    (Matrix.of (A0 + t • A1)).det =
      (Matrix.of A1).det * t ^ 3 +
      (A0 0 0 * (A1 1 1 * A1 2 2 - A1 1 2 * A1 2 1) +
        A1 0 0 * (A0 1 1 * A1 2 2 + A1 1 1 * A0 2 2 - A0 1 2 * A1 2 1 - A1 1 2 * A0 2 1) -
        A0 0 1 * (A1 1 0 * A1 2 2 - A1 1 2 * A1 2 0) -
        A1 0 1 * (A0 1 0 * A1 2 2 + A1 1 0 * A0 2 2 - A0 1 2 * A1 2 0 - A1 1 2 * A0 2 0) +
        A0 0 2 * (A1 1 0 * A1 2 1 - A1 1 1 * A1 2 0) +
        A1 0 2 * (A0 1 0 * A1 2 1 + A1 1 0 * A0 2 1 - A0 1 1 * A1 2 0 - A1 1 1 * A0 2 0)) * t ^ 2 +
      (A1 0 0 * (A0 1 1 * A0 2 2 - A0 1 2 * A0 2 1) +
        A0 0 0 * (A0 1 1 * A1 2 2 + A1 1 1 * A0 2 2 - A0 1 2 * A1 2 1 - A1 1 2 * A0 2 1) -
        A1 0 1 * (A0 1 0 * A0 2 2 - A0 1 2 * A0 2 0) -
        A0 0 1 * (A0 1 0 * A1 2 2 + A1 1 0 * A0 2 2 - A0 1 2 * A1 2 0 - A1 1 2 * A0 2 0) +
        A1 0 2 * (A0 1 0 * A0 2 1 - A0 1 1 * A0 2 0) +
        A0 0 2 * (A0 1 0 * A1 2 1 + A1 1 0 * A0 2 1 - A0 1 1 * A1 2 0 - A1 1 1 * A0 2 0)) * t +
      (Matrix.of A0).det := by
  rw [det_of_form3 (A0 + t • A1), det_of_form3 A1, det_of_form3 A0]
  change det9 (A0 0 0 + t * A1 0 0) (A0 0 1 + t * A1 0 1) (A0 0 2 + t * A1 0 2)
      (A0 1 0 + t * A1 1 0) (A0 1 1 + t * A1 1 1) (A0 1 2 + t * A1 1 2)
      (A0 2 0 + t * A1 2 0) (A0 2 1 + t * A1 2 1) (A0 2 2 + t * A1 2 2) = _
  dsimp only [det9]
  ring

private lemma continuous_poly3 (d3 d2 d1 d0 : ℝ) :
    Continuous (fun t : ℝ => d3 * t ^ 3 + d2 * t ^ 2 + d1 * t + d0) :=
  (((continuous_const.mul (continuous_id.pow 3)).add
    (continuous_const.mul (continuous_id.pow 2))).add
    (continuous_const.mul continuous_id)).add continuous_const

private lemma poly3_tail_bound (d3 c2 c1 c0 s R : ℝ) (hd3 : d3 ≠ 0)
    (hR_eq : R = 1 + (|c2| + |c1| + |c0|) / |d3|) (hs : |s| = R) :
    |c2 * s ^ 2 + c1 * s + c0| < |d3| * R ^ 3 := by
  have hdiv0 : 0 ≤ (|c2| + |c1| + |c0|) / |d3| := by positivity
  have hR1 : 1 ≤ R := by linarith
  have hRpos : 0 < R := by linarith
  have h1 : |c2 * s ^ 2 + c1 * s + c0| ≤ |c2| * R ^ 2 + |c1| * R + |c0| := by
    have htri := abs_add_le (c2 * s ^ 2 + c1 * s) c0
    have htri2 := abs_add_le (c2 * s ^ 2) (c1 * s)
    rw [abs_mul, abs_pow, hs, abs_mul, hs] at htri2
    linarith
  have h2 : |c2| * R ^ 2 + |c1| * R + |c0| ≤ (|c2| + |c1| + |c0|) * R ^ 2 := by
    have hR_le_R2 : R ≤ R ^ 2 := by nlinarith
    have h1_le_R2 : 1 ≤ R ^ 2 := by nlinarith
    nlinarith [abs_nonneg c1, abs_nonneg c0]
  have h3 : (|c2| + |c1| + |c0|) * R ^ 2 < |d3| * R ^ 3 := by
    have hd3_pos : 0 < |d3| := abs_pos.mpr hd3
    have hdiv : |c2| + |c1| + |c0| < |d3| * R := by
      have hsub : (|c2| + |c1| + |c0|) / |d3| < R := by linarith
      exact (div_lt_iff₀' hd3_pos).mp hsub
    nlinarith [sq_pos_of_pos hRpos]
  linarith

private lemma cubic_exists_root (d3 c2 c1 c0 : ℝ) (hd3 : d3 ≠ 0) :
    ∃ t : ℝ, d3 * t ^ 3 + c2 * t ^ 2 + c1 * t + c0 = 0 := by
  let f : ℝ → ℝ := fun t => d3 * t ^ 3 + c2 * t ^ 2 + c1 * t + c0
  have hf_cont : Continuous f := continuous_poly3 d3 c2 c1 c0
  let R : ℝ := 1 + (|c2| + |c1| + |c0|) / |d3|
  have hdiv0 : 0 ≤ (|c2| + |c1| + |c0|) / |d3| := by positivity
  have hRpos : 0 < R := by linarith
  have hnegR : -R ≤ R := by linarith
  have hdom := poly3_tail_bound d3 c2 c1 c0 R R hd3 rfl (abs_of_pos hRpos)
  have hdom_neg := poly3_tail_bound d3 c2 c1 c0 (-R) R hd3 rfl (by rw [abs_neg, abs_of_pos hRpos])
  rcases lt_or_gt_of_ne hd3 with hd3_neg | hd3_pos
  · have habs : |d3| = -d3 := abs_of_neg hd3_neg
    have hL : 0 ≤ f (-R) := by
      have hbd := (abs_lt.mp hdom_neg).1
      rw [habs] at hbd
      have hr3 : d3 * (-R) ^ 3 = -(d3 * R ^ 3) := by ring
      show 0 ≤ d3 * (-R) ^ 3 + c2 * (-R) ^ 2 + c1 * (-R) + c0
      linarith
    have hU : f R ≤ 0 := by
      have hbd := (abs_lt.mp hdom).2
      rw [habs] at hbd
      show d3 * R ^ 3 + c2 * R ^ 2 + c1 * R + c0 ≤ 0
      linarith
    rcases intermediate_value_Icc' hnegR hf_cont.continuousOn (Set.mem_Icc.mpr ⟨hU, hL⟩)
      with ⟨t, _, ht⟩
    exact ⟨t, ht⟩
  · have habs : |d3| = d3 := abs_of_pos hd3_pos
    have hL : f (-R) ≤ 0 := by
      have hbd := (abs_lt.mp hdom_neg).2
      rw [habs] at hbd
      have hr3 : d3 * (-R) ^ 3 = -(d3 * R ^ 3) := by ring
      show d3 * (-R) ^ 3 + c2 * (-R) ^ 2 + c1 * (-R) + c0 ≤ 0
      linarith
    have hU : 0 ≤ f R := by
      have hbd := (abs_lt.mp hdom).1
      rw [habs] at hbd
      show 0 ≤ d3 * R ^ 3 + c2 * R ^ 2 + c1 * R + c0
      linarith
    rcases intermediate_value_Icc hnegR hf_cont.continuousOn (Set.mem_Icc.mpr ⟨hL, hU⟩)
      with ⟨t, _, ht⟩
    exact ⟨t, ht⟩

private lemma exists_singular_of_two_vanishing {n : ℕ} (X : Points n)
    (A0 A1 : Form3)
    (hlin : ∀ s t : ℝ, s • A0 + t • A1 = 0 → s = 0 ∧ t = 0)
    (hts0 : tracelessSym A0) (hts1 : tracelessSym A1)
    (hv0 : vanishesForm X A0) (hv1 : vanishesForm X A1) :
    degenerateForm X := by
  by_cases hdet1 : (Matrix.of A1).det = 0
  · refine ⟨A1, hts1, ?_, hv1, exists_vec_of_det_eq_zero A1 hdet1⟩
    intro h0
    have hst := hlin 0 1 (by simp [h0])
    exact one_ne_zero hst.2
  · let d3 := (Matrix.of A1).det
    let c2 : ℝ :=
      A0 0 0 * (A1 1 1 * A1 2 2 - A1 1 2 * A1 2 1) +
      A1 0 0 * (A0 1 1 * A1 2 2 + A1 1 1 * A0 2 2 - A0 1 2 * A1 2 1 - A1 1 2 * A0 2 1) -
      A0 0 1 * (A1 1 0 * A1 2 2 - A1 1 2 * A1 2 0) -
      A1 0 1 * (A0 1 0 * A1 2 2 + A1 1 0 * A0 2 2 - A0 1 2 * A1 2 0 - A1 1 2 * A0 2 0) +
      A0 0 2 * (A1 1 0 * A1 2 1 - A1 1 1 * A1 2 0) +
      A1 0 2 * (A0 1 0 * A1 2 1 + A1 1 0 * A0 2 1 - A0 1 1 * A1 2 0 - A1 1 1 * A0 2 0)
    let c1 : ℝ :=
      A1 0 0 * (A0 1 1 * A0 2 2 - A0 1 2 * A0 2 1) +
      A0 0 0 * (A0 1 1 * A1 2 2 + A1 1 1 * A0 2 2 - A0 1 2 * A1 2 1 - A1 1 2 * A0 2 1) -
      A1 0 1 * (A0 1 0 * A0 2 2 - A0 1 2 * A0 2 0) -
      A0 0 1 * (A0 1 0 * A1 2 2 + A1 1 0 * A0 2 2 - A0 1 2 * A1 2 0 - A1 1 2 * A0 2 0) +
      A1 0 2 * (A0 1 0 * A0 2 1 - A0 1 1 * A0 2 0) +
      A0 0 2 * (A0 1 0 * A1 2 1 + A1 1 0 * A0 2 1 - A0 1 1 * A1 2 0 - A1 1 1 * A0 2 0)
    let c0 := (Matrix.of A0).det
    obtain ⟨t, ht_poly⟩ := cubic_exists_root d3 c2 c1 c0 hdet1
    have ht : (Matrix.of (A0 + t • A1)).det = 0 := by
      rw [det_add_smul_eq A0 A1 t]
      exact ht_poly
    let B := A0 + t • A1
    refine ⟨B, ⟨?_, ?_⟩, ?_, ?_, exists_vec_of_det_eq_zero B ht⟩
    · intro i j
      simp [B, hts0.1 i j, hts1.1 i j]
    · simp only [B, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hts0.2, hts1.2, mul_zero, add_zero]
    · intro h0
      have hst := hlin 1 t (by simpa [B] using h0)
      exact one_ne_zero hst.1
    · intro i
      rw [qact_smul_add, inner_add_right, inner_smul_right, hv0 i, hv1 i, mul_zero, add_zero]

private def mkSymForm5 (v : Fin 5 → ℝ) (a b : Fin 3) : ℝ :=
  match a.1, b.1 with
  | 0, 0 => v 0
  | 1, 1 => v 1
  | 2, 2 => -(v 0 + v 1)
  | 0, 1 => v 2
  | 1, 0 => v 2
  | 0, 2 => v 3
  | 2, 0 => v 3
  | 1, 2 => v 4
  | 2, 1 => v 4
  | _, _ => 0

private lemma mkSymForm5_add (u v : Fin 5 → ℝ) :
    mkSymForm5 (u + v) = mkSymForm5 u + mkSymForm5 v := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [mkSymForm5]
  ring

private lemma mkSymForm5_smul (c : ℝ) (v : Fin 5 → ℝ) :
    mkSymForm5 (c • v) = c • mkSymForm5 v := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [mkSymForm5]
  ring

private lemma mkSymForm5_tracelessSym (v : Fin 5 → ℝ) : tracelessSym (mkSymForm5 v) := by
  refine ⟨fun i j => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> rfl
  · rw [Fin.sum_univ_three]
    simp [mkSymForm5]

private lemma mkSymForm5_eq_zero (v : Fin 5 → ℝ) (h : mkSymForm5 v = 0) : v = 0 := by
  have h0 : v 0 = 0 := congr_fun₂ h 0 0
  have h1 : v 1 = 0 := congr_fun₂ h 1 1
  have h2 : v 2 = 0 := congr_fun₂ h 0 1
  have h3 : v 3 = 0 := congr_fun₂ h 0 2
  have h4 : v 4 = 0 := congr_fun₂ h 1 2
  ext k
  fin_cases k <;> simp [h0, h1, h2, h3, h4]

private noncomputable def psiLM (X : Points 8) : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ) where
  toFun v i := ⟪X i, qact (mkSymForm5 v) (X i)⟫
  map_add' u v := by
    ext i
    have hq : qact (mkSymForm5 (u + v)) (X i) =
        qact (mkSymForm5 u) (X i) + qact (mkSymForm5 v) (X i) := by
      ext a
      change ∑ b : Fin 3, mkSymForm5 (u + v) a b * (X i).ofLp b =
        (∑ b : Fin 3, mkSymForm5 u a b * (X i).ofLp b) +
        (∑ b : Fin 3, mkSymForm5 v a b * (X i).ofLp b)
      rw [mkSymForm5_add]
      simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    simp only [hq, inner_add_right]; rfl
  map_smul' c v := by
    ext i
    have hq : qact (mkSymForm5 (c • v)) (X i) = c • qact (mkSymForm5 v) (X i) := by
      ext a
      change ∑ b : Fin 3, mkSymForm5 (c • v) a b * (X i).ofLp b =
        c * ∑ b : Fin 3, mkSymForm5 v a b * (X i).ofLp b
      rw [mkSymForm5_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by simp [mul_assoc]
    simp only [hq, inner_smul_right]; rfl

private noncomputable def relLM (X : Points 8) (i0 j0 : Fin 8) :
    (Fin 8 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 5) where
  toFun y := WithLp.toLp 2 fun k : Fin 5 =>
    match k.1 with
    | 0 => ∑ i : Fin 8, y i
    | 1 => ∑ i : Fin 8, (X i).ofLp 0 * y i
    | 2 => ∑ i : Fin 8, (X i).ofLp 1 * y i
    | 3 => ∑ i : Fin 8, (X i).ofLp 2 * y i
    | _ => y i0 - y j0
  map_add' y z := by
    ext k
    fin_cases k <;> simp [Finset.sum_add_distrib, mul_add]
    ring
  map_smul' c y := by
    ext k
    fin_cases k <;> simp [Finset.mul_sum, mul_left_comm]
    ring

private lemma sum_coord_qact_zero (X : Points 8) (h3 : thirdZero X) (B : Form3) (k : Fin 3) :
    ∑ i : Fin 8, (X i).ofLp k * ⟪X i, qact B (X i)⟫ = 0 := by
  have hexp : ∑ i : Fin 8, (X i).ofLp k * ⟪X i, qact B (X i)⟫ =
      ∑ i : Fin 8, ∑ a : Fin 3, ∑ d : Fin 3,
        B a d * ((X i).ofLp k * (X i).ofLp a * (X i).ofLp d) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_eq_sum_fin3, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have ha : (X i).ofLp k * ((X i).ofLp a * (qact B (X i)).ofLp a) =
        ∑ d : Fin 3, B a d * ((X i).ofLp k * (X i).ofLp a * (X i).ofLp d) := by
      change (X i).ofLp k * ((X i).ofLp a * ∑ d : Fin 3, B a d * (X i).ofLp d) = _
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by ring
    exact ha
  rw [hexp, Finset.sum_comm]
  have h1 : (∑ a : Fin 3, ∑ i : Fin 8, ∑ d : Fin 3,
      B a d * ((X i).ofLp k * (X i).ofLp a * (X i).ofLp d)) =
      ∑ a : Fin 3, ∑ d : Fin 3,
        B a d * (∑ i : Fin 8, (X i).ofLp k * (X i).ofLp a * (X i).ofLp d) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.mul_sum]
  rw [h1]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun d _ => ?_
  rw [h3 k a d, mul_zero]

private lemma design8_rel_zero (X : Points 8) (hdes : IsDesign2 X) (h3 : thirdZero X)
    (i0 j0 : Fin 8) (hpair : X i0 = X j0 ∨ X i0 = -X j0) (v : Fin 5 → ℝ) :
    relLM X i0 j0 (psiLM X v) = 0 := by
  let B := mkSymForm5 v
  have hBts := mkSymForm5_tracelessSym v
  rcases hdes with ⟨_, hdes2⟩
  ext k
  fin_cases k
  · show ∑ i : Fin 8, ⟪X i, qact B (X i)⟫ = 0
    have hexp : ∑ i : Fin 8, ⟪X i, qact B (X i)⟫ =
        ∑ i : Fin 8, ∑ a : Fin 3, ∑ d : Fin 3, B a d * ((X i).ofLp a * (X i).ofLp d) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_eq_sum_fin3]
      refine Finset.sum_congr rfl fun a _ => ?_
      have ha : (X i).ofLp a * (qact B (X i)).ofLp a =
          ∑ d : Fin 3, B a d * ((X i).ofLp a * (X i).ofLp d) := by
        change (X i).ofLp a * ∑ d : Fin 3, B a d * (X i).ofLp d = _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => by ring
      exact ha
    rw [hexp, Finset.sum_comm]
    have h1 : (∑ a : Fin 3, ∑ i : Fin 8, ∑ d : Fin 3, B a d * ((X i).ofLp a * (X i).ofLp d)) =
        ∑ a : Fin 3, ∑ d : Fin 3, B a d * (∑ i : Fin 8, (X i).ofLp a * (X i).ofLp d) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.mul_sum]
    rw [h1]
    have h2 : (∑ a : Fin 3, ∑ d : Fin 3, B a d * (∑ i : Fin 8, (X i).ofLp a * (X i).ofLp d)) =
        (8 / 3 : ℝ) * ∑ a : Fin 3, B a a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · simp [hdes2 a a]; ring
      · intro d _ hda; simp [hdes2 a d, hda.symm]
      · simp
    rw [h2, hBts.2, mul_zero]
  · exact sum_coord_qact_zero X h3 B 0
  · exact sum_coord_qact_zero X h3 B 1
  · exact sum_coord_qact_zero X h3 B 2
  · show ⟪X i0, qact B (X i0)⟫ - ⟪X j0, qact B (X j0)⟫ = 0
    rcases hpair with hEq | hNeg
    · rw [hEq, sub_self]
    · have hq_neg : qact B (-X j0) = -(qact B (X j0)) := by
        ext a
        simp [qact, mul_neg, Finset.sum_neg_distrib]
      rw [hNeg, hq_neg, inner_neg_left, inner_neg_right, neg_neg, sub_self]

private lemma relLM_range_top (X : Points 8) (hunit : UnitPoints X) (hdes : IsDesign2 X)
    (i0 j0 : Fin 8) (hij : i0 ≠ j0) (hpair : X i0 = X j0 ∨ X i0 = -X j0) :
    LinearMap.range (relLM X i0 j0) = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
  intro w hw
  have hw_orth : ∀ y : Fin 8 → ℝ, ⟪relLM X i0 j0 y, w⟫ = 0 := fun y =>
    (Submodule.mem_orthogonal _ _).mp hw _ (LinearMap.mem_range_self _ y)
  let c : ℝ := w.ofLp 0
  let b : E := WithLp.toLp 2 fun a : Fin 3 =>
    match a.1 with
    | 0 => w.ofLp 1
    | 1 => w.ofLp 2
    | _ => w.ofLp 3
  let d : ℝ := w.ofLp 4
  have hsingle (i : Fin 8) :
      c + ⟪X i, b⟫ + (if i = i0 then d else 0) - (if i = j0 then d else 0) = 0 := by
    let e_i : Fin 8 → ℝ := Pi.single i (1 : ℝ)
    have hs := hw_orth e_i
    rw [PiLp.inner_apply, Fin.sum_univ_five] at hs
    have he0 : (relLM X i0 j0 e_i).ofLp 0 = 1 := by
      show ∑ j : Fin 8, e_i j = 1
      simp [e_i]
    have he1 : (relLM X i0 j0 e_i).ofLp 1 = (X i).ofLp 0 := by
      show ∑ j : Fin 8, (X j).ofLp 0 * e_i j = (X i).ofLp 0
      rw [Finset.sum_eq_single i]
      · simp [e_i]
      · intro j _ hji; simp [e_i, hji]
      · simp
    have he2 : (relLM X i0 j0 e_i).ofLp 2 = (X i).ofLp 1 := by
      show ∑ j : Fin 8, (X j).ofLp 1 * e_i j = (X i).ofLp 1
      rw [Finset.sum_eq_single i]
      · simp [e_i]
      · intro j _ hji; simp [e_i, hji]
      · simp
    have he3 : (relLM X i0 j0 e_i).ofLp 3 = (X i).ofLp 2 := by
      show ∑ j : Fin 8, (X j).ofLp 2 * e_i j = (X i).ofLp 2
      rw [Finset.sum_eq_single i]
      · simp [e_i]
      · intro j _ hji; simp [e_i, hji]
      · simp
    have he4 : (relLM X i0 j0 e_i).ofLp 4 = (if i0 = i then 1 else 0) - (if j0 = i then 1 else 0) := by
      show e_i i0 - e_i j0 = _
      simp [e_i, Pi.single_apply]
    simp only [RCLike.inner_apply, conj_trivial] at hs
    rw [he0, he1, he2, he3, he4] at hs
    have hxb : ⟪X i, b⟫ =
        w.ofLp 1 * (X i).ofLp 0 + w.ofLp 2 * (X i).ofLp 1 + w.ofLp 3 * (X i).ofLp 2 := by
      rw [inner_eq_sum_fin3, Fin.sum_univ_three]
      simp [b]; ring
    have hi0_ite : (if i0 = i then (1 : ℝ) else 0) * w.ofLp 4 = if i = i0 then d else 0 := by
      by_cases h : i = i0
      · simp [h, d]
      · have h' : i0 ≠ i := Ne.symm h
        simp [h, h']
    have hj0_ite : (if j0 = i then (1 : ℝ) else 0) * w.ofLp 4 = if i = j0 then d else 0 := by
      by_cases h : i = j0
      · simp [h, d]
      · have h' : j0 ≠ i := Ne.symm h
        simp [h, h']
    have hs1 : w.ofLp 0 + (w.ofLp 1 * (X i).ofLp 0 + w.ofLp 2 * (X i).ofLp 1 +
        w.ofLp 3 * (X i).ofLp 2) + ((if i = i0 then d else 0) - (if i = j0 then d else 0)) = 0 := by
      have hmul : w.ofLp 4 * ((if i0 = i then (1 : ℝ) else 0) - (if j0 = i then 1 else 0)) =
          (if i = i0 then d else 0) - (if i = j0 then d else 0) := by
        rw [mul_sub, mul_comm (w.ofLp 4) _, mul_comm (w.ofLp 4) _]
        rw [hi0_ite, hj0_ite]
      linarith
    rw [← hxb] at hs1
    change c + ⟪X i, b⟫ + ((if i = i0 then d else 0) - (if i = j0 then d else 0)) = 0 at hs1
    linarith
  have hi0_eq := hsingle i0
  have hj0_eq := hsingle j0
  simp only [↓reduceIte, hij, hij.symm, add_zero, sub_zero] at hi0_eq hj0_eq
  have hgoal : c = 0 ∧ b = 0 ∧ d = 0 := by
    rcases hpair with hEq | hNeg
    · have hEq_in : ⟪X i0, b⟫ = ⟪X j0, b⟫ := by rw [hEq]
      have hd0 : d = 0 := by linarith
      have hall : ∀ i : Fin 8, ⟪X i, b⟫ = -c := by
        intro i
        have hi := hsingle i
        rw [hd0] at hi
        simp only [ite_self, add_zero, sub_zero] at hi
        linarith
      obtain ⟨hb0, hnegc⟩ := isDesign2_affineFull (Or.inr rfl) X hdes b (-c) hall
      exact ⟨by linarith, hb0, hd0⟩
    · have hNeg_in : ⟪X i0, b⟫ = -⟪X j0, b⟫ := by rw [hNeg, inner_neg_left]
      have hc0 : c = 0 := by linarith
      have hother (i : Fin 8) (hi0 : i ≠ i0) (hj0 : i ≠ j0) : ⟪X i, b⟫ = 0 := by
        have hi := hsingle i
        rw [hc0] at hi
        simp only [hi0, hj0, ↓reduceIte, zero_add, add_zero, sub_zero] at hi
        exact hi
      have hsum_sq : ∑ i : Fin 8, ⟪X i, b⟫ ^ 2 = (8 / 3 : ℝ) * ‖b‖ ^ 2 := by
        have h1 : ∀ i : Fin 8, ⟪X i, b⟫ ^ 2 =
            ∑ a : Fin 3, ∑ e : Fin 3, b.ofLp a * b.ofLp e * ((X i).ofLp a * (X i).ofLp e) := by
          intro i
          rw [inner_eq_sum_fin3, sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => by ring
        simp_rw [h1]
        rw [Finset.sum_comm]
        have h2 : (∑ a : Fin 3, ∑ i : Fin 8, ∑ e : Fin 3,
            b.ofLp a * b.ofLp e * ((X i).ofLp a * (X i).ofLp e)) =
            ∑ a : Fin 3, ∑ e : Fin 3, b.ofLp a * b.ofLp e * (∑ i : Fin 8, (X i).ofLp a * (X i).ofLp e) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [← Finset.mul_sum]
        rw [h2]
        have h3 : (∑ a : Fin 3, ∑ e : Fin 3,
            b.ofLp a * b.ofLp e * (∑ i : Fin 8, (X i).ofLp a * (X i).ofLp e)) =
            (8 / 3 : ℝ) * ∑ a : Fin 3, b.ofLp a ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single a]
          · simp [hdes.2 a a]; norm_num; ring
          · intro e _ hea; simp [hdes.2 a e, hea.symm]
          · simp
        have hnb : ‖b‖ ^ 2 = ∑ a : Fin 3, b.ofLp a ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, inner_eq_sum_fin3]
          refine Finset.sum_congr rfl fun a _ => (sq _).symm
        rw [h3, hnb]
      have hsum_two : ∑ i : Fin 8, ⟪X i, b⟫ ^ 2 = 2 * ⟪X i0, b⟫ ^ 2 := by
        have hsub : Finset.univ.filter (fun i : Fin 8 => i = i0 ∨ i = j0) = {i0, j0} := by
          ext i; simp
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 8))
            (fun i => i = i0 ∨ i = j0)]
        have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin 8 => ¬(i = i0 ∨ i = j0)),
            ⟪X i, b⟫ ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hnot := (Finset.mem_filter.mp hi).2
          push Not at hnot
          rw [hother i hnot.1 hnot.2, sq, zero_mul]
        rw [hzero, add_zero, hsub, Finset.sum_pair hij, hNeg_in]
        ring
      have hcs : ⟪X i0, b⟫ ^ 2 ≤ ‖b‖ ^ 2 := by
        have h := real_inner_mul_inner_self_le (X i0) b
        have hx : ⟪X i0, X i0⟫ = 1 := by
          rw [real_inner_self_eq_norm_sq, hunit i0, one_pow]
        rw [hx, one_mul, real_inner_self_eq_norm_sq] at h
        linarith
      have hbnorm0 : ‖b‖ ^ 2 = 0 := by linarith [sq_nonneg ‖b‖]
      have hb0 : b = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hbnorm0)
      have hd0 : d = 0 := by
        rw [hc0, hb0, inner_zero_right] at hi0_eq
        linarith
      exact ⟨hc0, hb0, hd0⟩
  rw [Submodule.mem_bot]
  rcases hgoal with ⟨hc0, hb0, hd0⟩
  ext k
  fin_cases k
  · exact hc0
  · exact congrArg (fun z : E => z.ofLp 0) hb0
  · exact congrArg (fun z : E => z.ofLp 1) hb0
  · exact congrArg (fun z : E => z.ofLp 2) hb0
  · exact hd0

end M305Work
open M305Work

theorem verifiedM305 (hM304 : M304) : M305 := by
  intro n hn X hunit hdes h3 hcase
  rcases hcase with rfl | ⟨i0, j0, hij, hpair⟩
  · have haff := isDesign2_affineFull (Or.inl rfl) X hdes
    obtain ⟨A, hli, hprop⟩ := hM304 7 (Or.inl rfl) X hunit haff
    have h0 := hprop 0
    have h1 := hprop 1
    refine exists_singular_of_two_vanishing X (A 0) (A 1) ?_ h0.1 h1.1
      (h0.2.2 hdes h3) (h1.2.2 hdes h3)
    intro s t hst
    have hsum : ∑ k : Fin 2, ![s, t] k • A k = 0 := by
      rw [Fin.sum_univ_two]
      simpa using hst
    have hcoeff := (Fintype.linearIndependent_iff.mp hli) ![s, t] hsum
    exact ⟨hcoeff 0, hcoeff 1⟩
  · rcases hn with rfl | rfl
    · have haff := isDesign2_affineFull (Or.inl rfl) X hdes
      obtain ⟨A, hli, hprop⟩ := hM304 7 (Or.inl rfl) X hunit haff
      have h0 := hprop 0
      have h1 := hprop 1
      refine exists_singular_of_two_vanishing X (A 0) (A 1) ?_ h0.1 h1.1
        (h0.2.2 hdes h3) (h1.2.2 hdes h3)
      intro s t hst
      have hsum : ∑ k : Fin 2, ![s, t] k • A k = 0 := by
        rw [Fin.sum_univ_two]
        simpa using hst
      have hcoeff := (Fintype.linearIndependent_iff.mp hli) ![s, t] hsum
      exact ⟨hcoeff 0, hcoeff 1⟩
    · have hrng_top : LinearMap.range (relLM X i0 j0) = ⊤ :=
        relLM_range_top X hunit hdes i0 j0 hij hpair
      have hker_rel : Module.finrank ℝ (LinearMap.ker (relLM X i0 j0)) = 3 := by
        have hrank := LinearMap.finrank_range_add_finrank_ker (relLM X i0 j0)
        rw [hrng_top, finrank_top, finrank_euclideanSpace_fin,
          Module.finrank_fin_fun] at hrank
        omega
      have hle_ker : LinearMap.range (psiLM X) ≤ LinearMap.ker (relLM X i0 j0) := by
        rintro _ ⟨v, rfl⟩
        exact design8_rel_zero X hdes h3 i0 j0 hpair v
      have hrng_psi : Module.finrank ℝ (LinearMap.range (psiLM X)) ≤ 3 :=
        (Submodule.finrank_mono hle_ker).trans_eq hker_rel
      have hker_psi : 2 ≤ Module.finrank ℝ (LinearMap.ker (psiLM X)) := by
        have hrank := LinearMap.finrank_range_add_finrank_ker (psiLM X)
        rw [Module.finrank_fin_fun] at hrank
        omega
      let bk := Module.finBasis ℝ (LinearMap.ker (psiLM X))
      let v0 := (bk ⟨0, by omega⟩).1
      let v1 := (bk ⟨1, by omega⟩).1
      have hlin5 : ∀ s t : ℝ, s • v0 + t • v1 = 0 → s = 0 ∧ t = 0 := by
        intro s t hst
        let sumK : LinearMap.ker (psiLM X) := s • bk ⟨0, by omega⟩ + t • bk ⟨1, by omega⟩
        have hsum0 : sumK = 0 := Subtype.ext hst
        let w : Fin 2 → LinearMap.ker (psiLM X) := fun k => bk (Fin.castLE hker_psi k)
        have hli_w : LinearIndependent ℝ w :=
          bk.linearIndependent.comp (Fin.castLE hker_psi) (Fin.castLE_injective hker_psi)
        have hsum_w : ∑ k : Fin 2, ![s, t] k • w k = 0 := by
          rw [Fin.sum_univ_two]
          exact hsum0
        have hcoeff := (Fintype.linearIndependent_iff.mp hli_w) ![s, t] hsum_w
        exact ⟨hcoeff 0, hcoeff 1⟩
      have hlinA : ∀ s t : ℝ, s • mkSymForm5 v0 + t • mkSymForm5 v1 = 0 → s = 0 ∧ t = 0 := by
        intro s t hst
        have h0 : mkSymForm5 (s • v0 + t • v1) = 0 := by
          rw [mkSymForm5_add, mkSymForm5_smul, mkSymForm5_smul]
          exact hst
        exact hlin5 s t (mkSymForm5_eq_zero _ h0)
      have hv0 : vanishesForm X (mkSymForm5 v0) := fun i => congr_fun (bk ⟨0, by omega⟩).2 i
      have hv1 : vanishesForm X (mkSymForm5 v1) := fun i => congr_fun (bk ⟨1, by omega⟩).2 i
      exact exists_singular_of_two_vanishing X (mkSymForm5 v0) (mkSymForm5 v1) hlinA
        (mkSymForm5_tracelessSym v0) (mkSymForm5_tracelessSym v1) hv0 hv1

end Sphere.Proofs
