import SphereTasks.Part3

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

namespace M304Work

private def mkSymForm (v : Fin 9 → ℝ) (a b : Fin 3) : ℝ :=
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

private lemma mkSymForm_add (u v : Fin 9 → ℝ) :
    mkSymForm (u + v) = mkSymForm u + mkSymForm v := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [mkSymForm]
  ring

private lemma mkSymForm_smul (c : ℝ) (v : Fin 9 → ℝ) :
    mkSymForm (c • v) = c • mkSymForm v := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [mkSymForm]
  ring

private def mkSymFormLM : (Fin 9 → ℝ) →ₗ[ℝ] Form3 where
  toFun := mkSymForm
  map_add' := mkSymForm_add
  map_smul' := mkSymForm_smul

private lemma mkSymForm_tracelessSym (v : Fin 9 → ℝ) : tracelessSym (mkSymForm v) := by
  refine ⟨?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · rw [Fin.sum_univ_three]
    simp [mkSymForm]

private lemma mkSymForm_eq_zero_iff (v : Fin 9 → ℝ) :
    mkSymForm v = 0 ↔ v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 ∧ v 4 = 0 := by
  constructor
  · intro h
    have h00 : mkSymForm v 0 0 = 0 := by rw [h]; rfl
    have h11 : mkSymForm v 1 1 = 0 := by rw [h]; rfl
    have h01 : mkSymForm v 0 1 = 0 := by rw [h]; rfl
    have h02 : mkSymForm v 0 2 = 0 := by rw [h]; rfl
    have h12 : mkSymForm v 1 2 = 0 := by rw [h]; rfl
    exact ⟨h00, h11, h01, h02, h12⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    ext a b
    fin_cases a <;> fin_cases b <;> simp [mkSymForm, h0, h1, h2, h3, h4]

private def mkShift (v : Fin 9 → ℝ) : E :=
  WithLp.toLp 2 fun k : Fin 3 =>
    match k.1 with
    | 0 => v 6
    | 1 => v 7
    | _ => v 8

private lemma mkShift_add (u v : Fin 9 → ℝ) :
    mkShift (u + v) = mkShift u + mkShift v := by
  ext k
  fin_cases k <;> rfl

private lemma mkShift_smul (c : ℝ) (v : Fin 9 → ℝ) :
    mkShift (c • v) = c • mkShift v := by
  ext k
  fin_cases k <;> rfl

private lemma mkShift_eq_zero_iff (v : Fin 9 → ℝ) :
    mkShift v = 0 ↔ v 6 = 0 ∧ v 7 = 0 ∧ v 8 = 0 := by
  constructor
  · intro h
    have h6 : (mkShift v).ofLp 0 = 0 := by rw [h]; rfl
    have h7 : (mkShift v).ofLp 1 = 0 := by rw [h]; rfl
    have h8 : (mkShift v).ofLp 2 = 0 := by rw [h]; rfl
    exact ⟨h6, h7, h8⟩
  · rintro ⟨h6, h7, h8⟩
    ext k
    fin_cases k <;> simp [mkShift, h6, h7, h8]

private lemma inner_eq_sum_fin3 (x y : E) : ⟪x, y⟫ = ∑ a : Fin 3, x.ofLp a * y.ofLp a := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma qact_add (A B : Form3) (x : E) :
    qact (A + B) x = qact A x + qact B x := by
  ext i
  simp [qact, add_mul, Finset.sum_add_distrib]

private lemma qact_smul (c : ℝ) (A : Form3) (x : E) :
    qact (c • A) x = c • qact A x := by
  ext i
  simp [qact, Finset.mul_sum, mul_assoc]

private noncomputable def phiLM (n : ℕ) (X : Points n) : (Fin 9 → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun v i := ⟪X i, qact (mkSymForm v) (X i)⟫ - (v 5 + ⟪X i, mkShift v⟫)
  map_add' u v := by
    ext i
    simp only [Pi.add_apply, mkSymForm_add, qact_add, inner_add_right, mkShift_add]
    ring
  map_smul' c v := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mkSymForm_smul, qact_smul,
      inner_smul_right, mkShift_smul]
    ring

private lemma design_affine_vanishes {n : ℕ} (hn : n = 7 ∨ n = 8) (X : Points n)
    (hdes : IsDesign2 X) (h3 : thirdZero X) (A : Form3) (hAtr : ∑ a : Fin 3, A a a = 0)
    (c : ℝ) (b : E) (haff : ∀ i : Fin n, ⟪X i, qact A (X i)⟫ = c + ⟪X i, b⟫) :
    vanishesForm X A := by
  rcases hdes with ⟨hcent, hdes2⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    rcases hn with rfl | rfl <;> norm_num
  have hsum_lhs : ∑ i : Fin n, ⟪X i, qact A (X i)⟫ = 0 := by
    have hexp : ∑ i : Fin n, ⟪X i, qact A (X i)⟫ =
        ∑ i : Fin n, ∑ a : Fin 3, ∑ d : Fin 3, A a d * ((X i).ofLp a * (X i).ofLp d) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_eq_sum_fin3]
      refine Finset.sum_congr rfl fun a _ => ?_
      change (X i).ofLp a * ∑ d : Fin 3, A a d * (X i).ofLp d =
        ∑ d : Fin 3, A a d * ((X i).ofLp a * (X i).ofLp d)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [hexp, Finset.sum_comm]
    have h1 : (∑ a : Fin 3, ∑ i : Fin n, ∑ d : Fin 3, A a d * ((X i).ofLp a * (X i).ofLp d)) =
        ∑ a : Fin 3, ∑ d : Fin 3, A a d * (∑ i : Fin n, (X i).ofLp a * (X i).ofLp d) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.mul_sum]
    rw [h1]
    have h2 : (∑ a : Fin 3, ∑ d : Fin 3, A a d * (∑ i : Fin n, (X i).ofLp a * (X i).ofLp d)) =
        ((n : ℝ) / 3) * ∑ a : Fin 3, A a a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · simp [hdes2 a a]; ring
      · intro d _ hda; simp [hdes2 a d, hda.symm]
      · simp
    rw [h2, hAtr, mul_zero]
  have hsum_rhs : ∑ i : Fin n, (c + ⟪X i, b⟫) = (n : ℝ) * c := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← sum_inner, hcent, inner_zero_left, add_zero]
  have hc0 : c = 0 := by
    have heq : (n : ℝ) * c = 0 := by
      rw [← hsum_rhs]
      calc ∑ i : Fin n, (c + ⟪X i, b⟫) = ∑ i : Fin n, ⟪X i, qact A (X i)⟫ :=
            Finset.sum_congr rfl fun i _ => (haff i).symm
        _ = 0 := hsum_lhs
    exact (mul_eq_zero.mp heq).resolve_left hn_pos.ne'
  have hb0 : b = 0 := by
    ext k
    have hsum_lhs_k : ∑ i : Fin n, (X i).ofLp k * ⟪X i, qact A (X i)⟫ = 0 := by
      have hexp : ∑ i : Fin n, (X i).ofLp k * ⟪X i, qact A (X i)⟫ =
          ∑ i : Fin n, ∑ a : Fin 3, ∑ d : Fin 3,
            A a d * ((X i).ofLp k * (X i).ofLp a * (X i).ofLp d) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_eq_sum_fin3, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have ha : (X i).ofLp k * ((X i).ofLp a * (qact A (X i)).ofLp a) =
            ∑ d : Fin 3, A a d * ((X i).ofLp k * (X i).ofLp a * (X i).ofLp d) := by
          change (X i).ofLp k * ((X i).ofLp a * ∑ d : Fin 3, A a d * (X i).ofLp d) = _
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => by ring
        exact ha
      rw [hexp, Finset.sum_comm]
      have h1 : (∑ a : Fin 3, ∑ i : Fin n, ∑ d : Fin 3,
          A a d * ((X i).ofLp k * (X i).ofLp a * (X i).ofLp d)) =
          ∑ a : Fin 3, ∑ d : Fin 3,
            A a d * (∑ i : Fin n, (X i).ofLp k * (X i).ofLp a * (X i).ofLp d) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.mul_sum]
      rw [h1]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun d _ => ?_
      rw [h3 k a d, mul_zero]
    have hsum_rhs_k : ∑ i : Fin n, (X i).ofLp k * (c + ⟪X i, b⟫) = ((n : ℝ) / 3) * b.ofLp k := by
      have hsub : ∀ i : Fin n, (X i).ofLp k * (c + ⟪X i, b⟫) =
          ∑ a : Fin 3, b.ofLp a * ((X i).ofLp k * (X i).ofLp a) := by
        intro i
        rw [hc0, zero_add, inner_eq_sum_fin3, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      simp_rw [hsub]
      rw [Finset.sum_comm]
      have h1 : (∑ a : Fin 3, ∑ i : Fin n, b.ofLp a * ((X i).ofLp k * (X i).ofLp a)) =
          ∑ a : Fin 3, b.ofLp a * (∑ i : Fin n, (X i).ofLp k * (X i).ofLp a) :=
        Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      rw [h1, Finset.sum_eq_single k]
      · simp [hdes2 k k]; ring
      · intro a _ hak; simp [hdes2 k a, hak.symm]
      · simp
    have heq : ((n : ℝ) / 3) * b.ofLp k = 0 := by
      rw [← hsum_rhs_k]
      calc ∑ i : Fin n, (X i).ofLp k * (c + ⟪X i, b⟫) =
            ∑ i : Fin n, (X i).ofLp k * ⟪X i, qact A (X i)⟫ :=
              Finset.sum_congr rfl fun i _ => by rw [haff i]
        _ = 0 := hsum_lhs_k
    exact (mul_eq_zero.mp heq).resolve_left (by linarith)
  intro i
  rw [haff i, hc0, hb0, inner_zero_right, add_zero]

end M304Work
open M304Work

theorem verifiedM304 : M304 := by
  intro n hn X _ haff
  have hrank := LinearMap.finrank_range_add_finrank_ker (phiLM n X)
  have hdom : Module.finrank ℝ (Fin 9 → ℝ) = 9 := Module.finrank_fin_fun ℝ
  have hrng : Module.finrank ℝ (LinearMap.range (phiLM n X)) ≤ n := by
    calc Module.finrank ℝ (LinearMap.range (phiLM n X))
        ≤ Module.finrank ℝ (Fin n → ℝ) := Submodule.finrank_le _
      _ = n := Module.finrank_fin_fun ℝ
  have hk_ge : 9 - n ≤ Module.finrank ℝ (LinearMap.ker (phiLM n X)) := by
    rw [hdom] at hrank
    omega
  let bk := Module.finBasis ℝ (LinearMap.ker (phiLM n X))
  let w : Fin (9 - n) → LinearMap.ker (phiLM n X) := fun j => bk (Fin.castLE hk_ge j)
  let A : Fin (9 - n) → Form3 := fun j => mkSymForm (w j).1
  refine ⟨A, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro μ hμ j
    have hsym0 : mkSymForm (∑ i : Fin (9 - n), μ i • (w i).1) = 0 := by
      have hlin : mkSymFormLM (∑ i : Fin (9 - n), μ i • (w i).1) =
          ∑ i : Fin (9 - n), μ i • A i := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul]
        rfl
      change mkSymFormLM (∑ i : Fin (9 - n), μ i • (w i).1) = 0
      rw [hlin, hμ]
    let s : LinearMap.ker (phiLM n X) := ∑ i : Fin (9 - n), μ i • w i
    have hs_coe : s.1 = ∑ i : Fin (9 - n), μ i • (w i).1 := by
      simp [s]
    have hs_sym : mkSymForm s.1 = 0 := by rwa [hs_coe]
    have hs_phi : phiLM n X s.1 = 0 := s.2
    have hs_aff : ∀ i : Fin n, ⟪X i, mkShift s.1⟫ = -(s.1 5) := by
      intro i
      have hi := congr_fun hs_phi i
      change ⟪X i, qact (mkSymForm s.1) (X i)⟫ - (s.1 5 + ⟪X i, mkShift s.1⟫) = 0 at hi
      rw [hs_sym] at hi
      have hq0 : qact (0 : Form3) (X i) = 0 := by
        ext a; simp [qact]
      rw [hq0, inner_zero_right, zero_sub, neg_eq_zero] at hi
      linarith
    obtain ⟨hs_sh, hs_c⟩ := haff (mkShift s.1) (-(s.1 5)) hs_aff
    have hs_5 : s.1 5 = 0 := by linarith
    obtain ⟨h0, h1, h2, h3, h4⟩ := (mkSymForm_eq_zero_iff s.1).mp hs_sym
    obtain ⟨h6, h7, h8⟩ := (mkShift_eq_zero_iff s.1).mp hs_sh
    have hs_zero : s = 0 := by
      apply Subtype.ext
      ext k
      fin_cases k <;> simp [h0, h1, h2, h3, h4, hs_5, h6, h7, h8]
    have hli_w : LinearIndependent ℝ w :=
      bk.linearIndependent.comp (Fin.castLE hk_ge) (Fin.castLE_injective hk_ge)
    exact (Fintype.linearIndependent_iff.mp hli_w) μ hs_zero j
  · intro j
    have hj_ker := (w j).2
    have hj_eq : ∀ i : Fin n, ⟪X i, qact (A j) (X i)⟫ = (w j).1 5 + ⟪X i, mkShift (w j).1⟫ := by
      intro i
      have hi := congr_fun hj_ker i
      change ⟪X i, qact (mkSymForm (w j).1) (X i)⟫ -
        ((w j).1 5 + ⟪X i, mkShift (w j).1⟫) = 0 at hi
      exact sub_eq_zero.mp hi
    have hts := mkSymForm_tracelessSym (w j).1
    refine ⟨hts, ⟨(w j).1 5, mkShift (w j).1, hj_eq⟩, ?_⟩
    intro hdes h3
    exact design_affine_vanishes hn X hdes h3 (A j) hts.2 ((w j).1 5) (mkShift (w j).1) hj_eq

end Sphere.Proofs
