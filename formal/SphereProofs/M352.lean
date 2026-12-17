import SphereTasks.Part3

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

/-! Auxiliary lemmas for M352. -/

private lemma signs4_sq (i : Fin 4) (a : Fin 3) : signs4 i a ^ 2 = 1 := by
  fin_cases i <;> fin_cases a <;> norm_num [signs4]

private lemma signs4_sum_zero (a : Fin 3) : (∑ i : Fin 4, signs4 i a) = 0 := by
  fin_cases a <;> simp [signs4, Fin.sum_univ_four]

private lemma signs4_orth (a b : Fin 3) (hab : a ≠ b) :
    (∑ i : Fin 4, signs4 i a * signs4 i b) = 0 := by
  fin_cases a <;> fin_cases b
  all_goals first | exact absurd rfl hab | simp [signs4, Fin.sum_univ_four]

private lemma signs4_zero_next (b c : Fin 3) :
    signs4 0 c * signs4 ⟨b.1 + 1, by omega⟩ c = if c = b then 1 else -1 := by
  fin_cases b <;> fin_cases c <;> norm_num [signs4]

private lemma four_decomp (hM307 : M307) (Y : Points 4) (hunit : ∀ i, ‖Y i‖ = 1)
    (hsum : (∑ i : Fin 4, Y i) = 0) :
    ∃ U : Fin 3 → E,
      (∀ i, Y i = ∑ a, signs4 i a • U a) ∧
      (∀ a b, a ≠ b → ⟪U a, U b⟫ = 0) ∧
      (∑ a, ‖U a‖ ^ 2 = 1) := by
  have hc : center4 Y = 0 := by
    unfold center4
    rw [hsum]
    simp
  obtain ⟨hdecomp, henergy, horth, hpair, hperm⟩ := hM307 Y 1 hunit
  refine ⟨axis4 Y, ?_, ?_, ?_⟩
  · intro i
    rw [hdecomp i, hc, zero_add]
  · intro a b hab
    have hex : ∃ i : Fin 3, i ≠ a ∧ i ≠ b := by
      fin_cases a <;> fin_cases b
      all_goals first
        | exact absurd rfl hab
        | exact ⟨2, by decide, by decide⟩
        | exact ⟨1, by decide, by decide⟩
        | exact ⟨0, by decide, by decide⟩
    rcases hex with ⟨i, hia, hib⟩
    have h := horth i a b hia hab (Ne.symm hib)
    simpa [hc] using h
  · have h := henergy
    simpa [hc] using h

private lemma exists_rot_to_axes (U : Fin 3 → E)
    (horth : ∀ a b, a ≠ b → ⟪U a, U b⟫ = 0) :
    ∃ Q : O, ∀ a, Q (U a) = Real.sqrt (‖U a‖ ^ 2) • EuclideanSpace.single a (1 : ℝ) := by
  let s : Set (Fin 3) := {a | U a ≠ 0}
  let v : Fin 3 → E := fun a => (Real.sqrt (‖U a‖ ^ 2))⁻¹ • U a
  have hvnorm : ∀ a ∈ s, ‖v a‖ = 1 := by
    intro a ha
    have hpos : 0 < ‖U a‖ := norm_pos_iff.mpr ha
    have hsqrt : Real.sqrt (‖U a‖ ^ 2) = ‖U a‖ := Real.sqrt_sq hpos.le
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), hsqrt]
    exact inv_mul_cancel₀ hpos.ne'
  have hvorth : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ⟪v a, v b⟫ = 0 := by
    intro a ha b hb hab
    simp only [v, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [horth a b hab]
    ring
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    constructor
    · intro a
      exact hvnorm a.1 a.2
    · intro a b hab
      exact hvorth a.1 a.2 b.1 b.2 (fun h => hab (Subtype.ext h))
  have hfin : Module.finrank ℝ E = Fintype.card (Fin 3) := by
    simp
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq hfin
  let Q : O := b.equiv (EuclideanSpace.basisFun (Fin 3) ℝ) (Equiv.refl (Fin 3))
  refine ⟨Q, ?_⟩
  intro a
  by_cases ha : U a = 0
  · simp [ha]
  · have hmem : a ∈ s := ha
    have hba : b a = v a := hb a hmem
    have hpos : 0 < ‖U a‖ := norm_pos_iff.mpr ha
    have hsqrt : Real.sqrt (‖U a‖ ^ 2) = ‖U a‖ := Real.sqrt_sq hpos.le
    have hU : U a = Real.sqrt (‖U a‖ ^ 2) • v a := by
      simp only [v]
      rw [smul_smul, hsqrt, mul_inv_cancel₀ hpos.ne', one_smul]
    calc Q (U a) = Q (Real.sqrt (‖U a‖ ^ 2) • b a) := by rw [hba, ← hU]
      _ = Real.sqrt (‖U a‖ ^ 2) • Q (b a) := by exact Q.map_smul _ _
      _ = Real.sqrt (‖U a‖ ^ 2) • EuclideanSpace.single a (1 : ℝ) := by
        rw [show Q (b a) = EuclideanSpace.basisFun (Fin 3) ℝ (Equiv.refl (Fin 3) a) from
          OrthonormalBasis.equiv_apply_basis b (EuclideanSpace.basisFun (Fin 3) ℝ) (Equiv.refl (Fin 3)) a]
        rw [Equiv.refl_apply, EuclideanSpace.basisFun_apply]

private lemma inner_eq_sum_coord (x y : E) :
    ⟪x, y⟫ = ∑ a : Fin 3, x a * y a := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

private lemma inner_le_of_ne {X : Points 8} {q : ℝ} (hMax : MaxLe X q)
    {i j : Fin 8} (hij : i ≠ j) : ⟪X i, X j⟫ ≤ q := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact hMax i j h
  · rw [real_inner_comm]
    exact hMax j i h

private lemma frameError_eq_sum_inner (X : Points 8) (hU : UnitPoints X) :
    frameError X = (∑ i : Fin 8, ∑ j : Fin 8, ⟪X i, X j⟫ ^ 2) - 64 / 3 := by
  unfold frameError
  simp only [Nat.cast_ofNat]
  have h1 : ∀ a b : Fin 3,
      ((∑ i : Fin 8, X i a * X i b) - if a = b then (8 : ℝ) / 3 else 0) ^ 2 =
        (∑ i : Fin 8, X i a * X i b) ^ 2 -
          2 * (if a = b then (8 : ℝ) / 3 else 0) * (∑ i : Fin 8, X i a * X i b) +
          (if a = b then ((8 : ℝ) / 3) ^ 2 else 0) := by
    intro a b; split_ifs <;> ring
  have hsplit : (∑ a : Fin 3, ∑ b : Fin 3,
      ((∑ i : Fin 8, X i a * X i b) - if a = b then (8 : ℝ) / 3 else 0) ^ 2) =
      (∑ a : Fin 3, ∑ b : Fin 3, (∑ i : Fin 8, X i a * X i b) ^ 2) -
      (∑ a : Fin 3, ∑ b : Fin 3,
        2 * (if a = b then (8 : ℝ) / 3 else 0) * (∑ i : Fin 8, X i a * X i b)) +
      (∑ a : Fin 3, ∑ b : Fin 3, if a = b then ((8 : ℝ) / 3) ^ 2 else 0) := by
    have hsub : ∀ a : Fin 3, (∑ b : Fin 3,
        ((∑ i : Fin 8, X i a * X i b) ^ 2 -
          2 * (if a = b then (8 : ℝ) / 3 else 0) * (∑ i : Fin 8, X i a * X i b) +
          (if a = b then ((8 : ℝ) / 3) ^ 2 else 0))) =
        (∑ b : Fin 3, (∑ i : Fin 8, X i a * X i b) ^ 2) -
        (∑ b : Fin 3, 2 * (if a = b then (8 : ℝ) / 3 else 0) * (∑ i : Fin 8, X i a * X i b)) +
        (∑ b : Fin 3, if a = b then ((8 : ℝ) / 3) ^ 2 else 0) := by
      intro a
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp_rw [h1, hsub]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsplit]
  have hs1 : (∑ a : Fin 3, ∑ b : Fin 3, (∑ i : Fin 8, X i a * X i b) ^ 2) =
      ∑ i : Fin 8, ∑ j : Fin 8, ⟪X i, X j⟫ ^ 2 := by
    have h_inner : ∀ i j : Fin 8, ⟪X i, X j⟫ ^ 2 =
        ∑ a : Fin 3, ∑ b : Fin 3, (X i a * X i b) * (X j a * X j b) := by
      intro i j
      rw [inner_eq_sum_coord]
      simp only [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    simp_rw [h_inner, sq, Finset.sum_mul, Finset.mul_sum]
    simp only [Fin.sum_univ_three]
    simp only [Finset.sum_add_distrib]
  have hs2 : (∑ a : Fin 3, ∑ b : Fin 3,
      2 * (if a = b then (8 : ℝ) / 3 else 0) * (∑ i : Fin 8, X i a * X i b)) = 128 / 3 := by
    have hnorm : ∀ i : Fin 8, (∑ a : Fin 3, X i a * X i a) = 1 := by
      intro i
      have hi := hU i
      have hi2 : ‖X i‖ ^ 2 = 1 := by rw [hi]; norm_num
      rw [EuclideanSpace.norm_sq_eq] at hi2
      simpa [Real.norm_eq_abs, sq_abs, sq] using hi2
    simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    calc (∑ a : Fin 3, 2 * ((8 : ℝ) / 3) * ∑ i : Fin 8, X i a * X i a)
        = 2 * ((8 : ℝ) / 3) * ∑ a : Fin 3, ∑ i : Fin 8, X i a * X i a := by
          rw [Finset.mul_sum]
      _ = 2 * ((8 : ℝ) / 3) * ∑ i : Fin 8, ∑ a : Fin 3, X i a * X i a := by
          rw [Finset.sum_comm]
      _ = 2 * ((8 : ℝ) / 3) * ∑ _i : Fin 8, (1 : ℝ) := by
          congr 1; exact Finset.sum_congr rfl fun i _ => hnorm i
      _ = 128 / 3 := by norm_num
  have hs3 : (∑ a : Fin 3, ∑ b : Fin 3, if a = b then ((8 : ℝ) / 3) ^ 2 else 0) = 64 / 3 := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [hs1, hs2, hs3]
  ring

private lemma frameError_comp_orth (X : Points 8) (Q : O) (hU : UnitPoints X) :
    frameError (fun i => Q (X i)) = frameError X := by
  have hQU : UnitPoints (fun i : Fin 8 => Q (X i)) := by
    intro i; rw [Q.norm_map]; exact hU i
  rw [frameError_eq_sum_inner _ hQU, frameError_eq_sum_inner _ hU]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Q.inner_map_map]

private lemma inner_sq_between {x q : ℝ} (h1 : x ≤ q) (h2 : -q ≤ x) : x ^ 2 ≤ q ^ 2 := by
  have hqp : 0 ≤ q - x := by linarith
  have hqm : 0 ≤ q + x := by linarith
  nlinarith [mul_nonneg hqp hqm]

private lemma sign_pointwise_single (z₀ z₁ z₂ q : ℝ)
    (h0 : z₀ + z₁ + z₂ ≤ q) (h1 : z₀ - z₁ - z₂ ≤ q)
    (h2 : -z₀ + z₁ - z₂ ≤ q) (h3 : -z₀ - z₁ + z₂ ≤ q) :
    z₀ ^ 2 ≤ q ^ 2 ∧ z₁ ^ 2 ≤ q ^ 2 ∧ z₂ ^ 2 ≤ q ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · exact inner_sq_between (by linarith) (by linarith)
  · exact inner_sq_between (by linarith) (by linarith)
  · exact inner_sq_between (by linarith) (by linarith)

private lemma sign_pointwise_triangle (A B C q : ℝ)
    (h0 : A + B + C ≤ q) (h1 : A - B - C ≤ q)
    (h2 : -A + B - C ≤ q) (h3 : -A - B + C ≤ q) :
    A ^ 2 + B ^ 2 - C ^ 2 ≤ q ^ 2 := by
  have hU1 : A + B ≤ q - C := by linarith
  have hU2 : C - q ≤ A + B := by linarith
  have hV1 : A - B ≤ q + C := by linarith
  have hV2 : -(q + C) ≤ A - B := by linarith
  have hqC : 0 ≤ q - C := by linarith
  have hqCp : 0 ≤ q + C := by linarith
  have hUsq : (A + B) ^ 2 ≤ (q - C) ^ 2 :=
    inner_sq_between (by linarith) (by linarith)
  have hVsq : (A - B) ^ 2 ≤ (q + C) ^ 2 :=
    inner_sq_between (by linarith) (by linarith)
  nlinarith

private lemma sign_pointwise (z : Fin 3 → ℝ) (q : ℝ)
    (h0 : z 0 + z 1 + z 2 ≤ q)
    (h1 : z 0 - z 1 - z 2 ≤ q)
    (h2 : -z 0 + z 1 - z 2 ≤ q)
    (h3 : -z 0 - z 1 + z 2 ≤ q) :
    (∀ a, z a ^ 2 ≤ q ^ 2) ∧
    (∀ i j k, i ≠ j → j ≠ k → k ≠ i → z i ^ 2 + z j ^ 2 - z k ^ 2 ≤ q ^ 2) := by
  have hs := sign_pointwise_single (z 0) (z 1) (z 2) q h0 h1 h2 h3
  refine ⟨?_, ?_⟩
  · intro a; fin_cases a
    · exact hs.1
    · exact hs.2.1
    · exact hs.2.2
  · intro i j k hij hjk hki
    fin_cases i <;> fin_cases j <;> fin_cases k
    all_goals try (exfalso; revert hij hjk hki; decide)
    all_goals
      first
      | simpa using sign_pointwise_triangle (z 0) (z 1) (z 2) q (by linarith) (by linarith) (by linarith) (by linarith)
      | simpa using sign_pointwise_triangle (z 0) (z 2) (z 1) q (by linarith) (by linarith) (by linarith) (by linarith)
      | simpa using sign_pointwise_triangle (z 1) (z 0) (z 2) q (by linarith) (by linarith) (by linarith) (by linarith)
      | simpa using sign_pointwise_triangle (z 1) (z 2) (z 0) q (by linarith) (by linarith) (by linarith) (by linarith)
      | simpa using sign_pointwise_triangle (z 2) (z 0) (z 1) q (by linarith) (by linarith) (by linarith) (by linarith)
      | simpa using sign_pointwise_triangle (z 2) (z 1) (z 0) q (by linarith) (by linarith) (by linarith) (by linarith)

private lemma sum_coord_sq_le_bound (W : Fin 3 → E)
    (horth : ∀ b c, b ≠ c → ⟪W b, W c⟫ = 0)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ b, ‖W b‖ ^ 2 ≤ M) (a : Fin 3) :
    (∑ b : Fin 3, (W b a) ^ 2) ≤ M := by
  let s : Set (Fin 3) := {b | W b ≠ 0}
  let u : s → E := fun b => (Real.sqrt (‖W b.1‖ ^ 2))⁻¹ • W b.1
  have hu_orth : Orthonormal ℝ u := by
    constructor
    · intro b
      have hb : W b.1 ≠ 0 := b.2
      have hpos : 0 < ‖W b.1‖ := norm_pos_iff.mpr hb
      have hsqrt : Real.sqrt (‖W b.1‖ ^ 2) = ‖W b.1‖ := Real.sqrt_sq hpos.le
      change ‖(Real.sqrt (‖W b.1‖ ^ 2))⁻¹ • W b.1‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), hsqrt]
      exact inv_mul_cancel₀ hpos.ne'
    · intro b c hbc
      have hne : b.1 ≠ c.1 := fun h => hbc (Subtype.ext h)
      change ⟪(Real.sqrt (‖W b.1‖ ^ 2))⁻¹ • W b.1,
        (Real.sqrt (‖W c.1‖ ^ 2))⁻¹ • W c.1⟫ = 0
      simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      rw [horth b.1 c.1 hne]
      ring
  let e : E := EuclideanSpace.single a (1 : ℝ)
  have hbessel := hu_orth.sum_inner_products_le (s := Finset.univ) e
  have hnorm_e : ‖e‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [e, PiLp.single_apply]
  have hbessel' : (∑ b : s, ‖⟪u b, e⟫‖ ^ 2) ≤ 1 := by
    have h := hbessel
    rw [hnorm_e] at h
    exact h
  have hout : ∀ b : Fin 3, b ∉ s → (W b a) ^ 2 = 0 := by
    intro b hb
    have hzero : W b = 0 := by
      by_contra h
      exact hb h
    simp [hzero]
  have hcoord (b : Fin 3) : (W b a) = ⟪W b, e⟫ := by
    rw [show e = EuclideanSpace.basisFun (Fin 3) ℝ a by
      simp [e, EuclideanSpace.basisFun_apply]]
    exact (EuclideanSpace.inner_basisFun_real (Fin 3) (W b) a).symm
  have hterm (b : s) : (W b.1 a) ^ 2 = ‖W b.1‖ ^ 2 * ‖⟪u b, e⟫‖ ^ 2 := by
    have hpos : 0 < ‖W b.1‖ := norm_pos_iff.mpr b.2
    have hsqrt : Real.sqrt (‖W b.1‖ ^ 2) = ‖W b.1‖ := Real.sqrt_sq hpos.le
    rw [hcoord b.1]
    change (⟪W b.1, e⟫) ^ 2 =
      ‖W b.1‖ ^ 2 * ‖⟪(Real.sqrt (‖W b.1‖ ^ 2))⁻¹ • W b.1, e⟫‖ ^ 2
    rw [inner_smul_left, RCLike.conj_to_real, hsqrt]
    simp only [Real.norm_eq_abs, sq_abs]
    field_simp [hpos.ne']
  have hsum_eq : (∑ b : Fin 3, (W b a) ^ 2) = ∑ b : s, (W b.1 a) ^ 2 := by
    have h1 : (∑ b : Fin 3, (W b a) ^ 2) =
        ∑ b ∈ (Finset.univ : Finset (Fin 3)).filter (fun b : Fin 3 => b ∈ s), (W b a) ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : b ∈ s
      · simp [hb]
      · simp [hb, hout b hb]
    rw [h1]
    exact Finset.sum_subtype _ (by simp) (fun b => (W b a) ^ 2)
  rw [hsum_eq]
  calc (∑ b : s, (W b.1 a) ^ 2)
      = ∑ b : s, ‖W b.1‖ ^ 2 * ‖⟪u b, e⟫‖ ^ 2 := by
        refine Finset.sum_congr rfl fun b _ => hterm b
    _ ≤ ∑ b : s, M * ‖⟪u b, e⟫‖ ^ 2 := by
        refine Finset.sum_le_sum fun b _ => ?_
        exact mul_le_mul_of_nonneg_right (hbound b.1) (sq_nonneg _)
    _ = M * ∑ b : s, ‖⟪u b, e⟫‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ M * 1 := by
        exact mul_le_mul_of_nonneg_left hbessel' hM
    _ = M := mul_one M

private lemma sum_fin4_eq_sum_finset {I : Finset (Fin 8)} (e : Fin 4 ≃ I)
    {M : Type*} [AddCommMonoid M] (f : Fin 8 → M) :
    (∑ k : Fin 4, f (e k).1) = ∑ i ∈ I, f i := by
  calc (∑ k : Fin 4, f (e k).1) = ∑ x : I, f x.1 := Equiv.sum_comp e (fun x : I => f x.1)
    _ = ∑ i ∈ I, f i := Finset.sum_coe_sort I f

private lemma sum_coord_sq_eq_norm_sq (x : E) :
    (∑ a : Fin 3, x a ^ 2) = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

private lemma inner_sign_expansion (U : Fin 3 → E)
    (horth : ∀ a b, a ≠ b → ⟪U a, U b⟫ = 0) (k1 k2 : Fin 4) :
    ⟪∑ a, signs4 k1 a • U a, ∑ b, signs4 k2 b • U b⟫ =
      ∑ c : Fin 3, signs4 k1 c * signs4 k2 c * ‖U c‖ ^ 2 := by
  rw [sum_inner]
  simp_rw [inner_sum]
  have hdouble : ∀ a : Fin 3,
      (∑ b : Fin 3, ⟪signs4 k1 a • U a, signs4 k2 b • U b⟫) =
        signs4 k1 a * signs4 k2 a * ‖U a‖ ^ 2 := by
    intro a
    rw [Finset.sum_eq_single a]
    · simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq]
      ring
    · intro b _ hba
      simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real, horth a b (Ne.symm hba),
        mul_zero]
    · intro ha
      simp at ha
  simp only [hdouble]

private lemma sum_sign_weight (u : Fin 3 → ℝ) (hu : (∑ c, u c) = 1) (b : Fin 3) :
    (∑ c : Fin 3, (if c = b then (1 : ℝ) else -1) * u c) = 2 * u b - 1 := by
  fin_cases b <;> simp [Fin.sum_univ_three] at hu ⊢ <;> linarith

private lemma signs4_inner_sum (b c : Fin 3) :
    (∑ k : Fin 4, signs4 k b * signs4 k c) = if b = c then 4 else 0 := by
  by_cases hbc : b = c
  · subst hbc
    have h : ∀ k : Fin 4, signs4 k b * signs4 k b = 1 := fun k => by
      rw [← sq]
      exact signs4_sq k b
    simp [h]
  · rw [ite_eq_right hbc]
    exact signs4_orth b c hbc

private lemma avg_sign_sq (z : Fin 3 → ℝ) :
    (1 / 4 : ℝ) * (∑ k : Fin 4, (∑ b : Fin 3, signs4 k b * z b) ^ 2) =
      ∑ b : Fin 3, z b ^ 2 := by
  have hexp : (∑ k : Fin 4, (∑ b : Fin 3, signs4 k b * z b) ^ 2) =
      ∑ b : Fin 3, ∑ c : Fin 3, (∑ k : Fin 4, signs4 k b * signs4 k c) * (z b * z c) := by
    calc (∑ k : Fin 4, (∑ b : Fin 3, signs4 k b * z b) ^ 2)
        = ∑ k : Fin 4, ∑ b : Fin 3, ∑ c : Fin 3,
            (signs4 k b * z b) * (signs4 k c * z c) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [sq, Finset.sum_mul_sum]
      _ = ∑ b : Fin 3, ∑ c : Fin 3, ∑ k : Fin 4,
            (signs4 k b * z b) * (signs4 k c * z c) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
      _ = ∑ b : Fin 3, ∑ c : Fin 3, (∑ k : Fin 4, signs4 k b * signs4 k c) * (z b * z c) := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
  rw [hexp]
  simp_rw [signs4_inner_sum]
  have hdiag : (∑ b : Fin 3, ∑ c : Fin 3, (if b = c then (4 : ℝ) else 0) * (z b * z c)) =
      ∑ b : Fin 3, 4 * z b ^ 2 := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single b]
    · simp [sq]
    · intro c _ hcb
      rw [ite_eq_right (Ne.symm hcb)]
      ring
    · intro hb; simp at hb
  rw [hdiag, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => by ring

set_option maxHeartbeats 4000000 in
theorem verifiedM352 (hM307 : M307) : M352 := by
  intro X q hDom hq
  obtain ⟨hConf, hCent, hMax, hZero⟩ := hDom
  obtain ⟨hInj, hUnit⟩ := hConf
  obtain ⟨I, hI, hSumI⟩ := hZero
  let J : Finset (Fin 8) := Iᶜ
  have hIcard : I.card = 4 := (Finset.mem_powersetCard.mp hI).2
  have hJcard : J.card = 4 := by
    dsimp [J]
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  let eL : Fin 4 ≃ I := (Finset.equivFinOfCardEq hIcard).symm
  let eR : Fin 4 ≃ J := (Finset.equivFinOfCardEq hJcard).symm
  let idxL : Fin 4 → Fin 8 := fun k => (eL k).1
  let idxR : Fin 4 → Fin 8 := fun k => (eR k).1
  have hSumJ : (∑ i ∈ J, X i) = 0 := by
    have htot : (∑ i ∈ I, X i) + (∑ i ∈ J, X i) = 0 := by
      rw [Finset.sum_add_sum_compl]
      exact hCent
    simpa [hSumI] using htot
  let YL : Points 4 := fun k => X (idxL k)
  let YR : Points 4 := fun k => X (idxR k)
  have hYL_unit : ∀ k, ‖YL k‖ = 1 := fun k => hUnit (idxL k)
  have hYR_unit : ∀ k, ‖YR k‖ = 1 := fun k => hUnit (idxR k)
  have hYL_sum : (∑ k : Fin 4, YL k) = 0 := by
    rw [show (∑ k : Fin 4, YL k) = ∑ i ∈ I, X i from
      sum_fin4_eq_sum_finset eL X]
    exact hSumI
  have hYR_sum : (∑ k : Fin 4, YR k) = 0 := by
    rw [show (∑ k : Fin 4, YR k) = ∑ i ∈ J, X i from
      sum_fin4_eq_sum_finset eR X]
    exact hSumJ
  obtain ⟨UL, hUL_exp, hUL_orth, hUL_sum⟩ := four_decomp hM307 YL hYL_unit hYL_sum
  obtain ⟨UR, hUR_exp, hUR_orth, hUR_sum⟩ := four_decomp hM307 YR hYR_unit hYR_sum
  let u : Fin 3 → ℝ := fun a => ‖UL a‖ ^ 2
  obtain ⟨Q, hQUL⟩ := exists_rot_to_axes UL hUL_orth
  let y : Fin 4 → Fin 3 → ℝ := fun k a => (Q (YR k)) a
  let v : Fin 3 → ℝ := fun a => (1 / 4 : ℝ) * ∑ k : Fin 4, (y k a) ^ 2
  have hQYL_coord : ∀ (k : Fin 4) (a : Fin 3),
      (Q (YL k)) a = signs4 k a * Real.sqrt (u a) := by
    intro k a
    have h1 : Q (YL k) =
        ∑ b : Fin 3, signs4 k b • (Real.sqrt (u b) • EuclideanSpace.single b (1 : ℝ)) := by
      rw [hUL_exp k, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul, hQUL b]
    have h2 := congr_fun (congr_arg (fun x : E => (x : Fin 3 → ℝ)) h1) a
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, PiLp.single_apply] at h2
    rw [h2, Finset.sum_eq_single a]
    · simp [u]
    · intro b _ hba
      simp [Ne.symm hba]
    · intro ha
      simp at ha
  have hQYL_sq : ∀ (k : Fin 4) (a : Fin 3), (Q (YL k) a) ^ 2 = u a := by
    intro k a
    rw [hQYL_coord k a, mul_pow, signs4_sq, one_mul]
    exact Real.sq_sqrt (by dsimp [u]; positivity)
  have hQYR_coord : ∀ (k : Fin 4) (a : Fin 3),
      y k a = ∑ b : Fin 3, signs4 k b * (Q (UR b) a) := by
    intro k a
    have h1 : Q (YR k) = ∑ b : Fin 3, signs4 k b • Q (UR b) := by
      rw [hUR_exp k, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul]
    have h2 := congr_fun (congr_arg (fun x : E => (x : Fin 3 → ℝ)) h1) a
    simpa [y, Finset.sum_apply] using h2
  have hAxes_right : ∀ a : Fin 3, (∑ i ∈ J, (Q (X i) a) ^ 2) = 4 * v a := by
    intro a
    have hre : (∑ i ∈ J, (Q (X i) a) ^ 2) = ∑ k : Fin 4, (Q (X (idxR k)) a) ^ 2 :=
      (sum_fin4_eq_sum_finset eR (fun i => (Q (X i) a) ^ 2)).symm
    rw [hre]
    dsimp [v, y, YR]
    ring
  have hAxes : blockAxes X u v := by
    refine ⟨Q, I, hI, hSumI, ?_, hAxes_right, ?_⟩
    · intro i hi j
      obtain ⟨k, hk⟩ := eL.surjective ⟨i, hi⟩
      have hki : idxL k = i := congr_arg Subtype.val hk
      rw [← hki]
      exact hQYL_sq k j
    · intro j k hjk
      rw [← sum_fin4_eq_sum_finset eL (fun i => (Q (X i) j) * (Q (X i) k))]
      calc (∑ a : Fin 4, (Q (X (idxL a)) j) * (Q (X (idxL a)) k))
          = ∑ a : Fin 4, (signs4 a j * Real.sqrt (u j)) *
              (signs4 a k * Real.sqrt (u k)) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            change (Q (YL a) j) * (Q (YL a) k) = _
            rw [hQYL_coord a j, hQYL_coord a k]
        _ = Real.sqrt (u j) * Real.sqrt (u k) *
              (∑ a : Fin 4, signs4 a j * signs4 a k) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring
        _ = 0 := by
            rw [signs4_orth j k hjk]
            ring
  have hsumU : (∑ a : Fin 3, u a) = 1 := by
    simpa [u] using hUL_sum
  have hsumV : (∑ a : Fin 3, v a) = 1 := by
    dsimp [v]
    have hsum : (∑ a : Fin 3, ∑ k : Fin 4, (y k a) ^ 2) = 4 := by
      rw [Finset.sum_comm]
      have hk : ∀ k : Fin 4, (∑ a : Fin 3, (y k a) ^ 2) = 1 := by
        intro k
        have hsq := sum_coord_sq_eq_norm_sq (Q (YR k))
        change (∑ a : Fin 3, (Q (YR k) a) ^ 2) = 1
        rw [hsq, Q.norm_map, hYR_unit k]
        norm_num
      simp [hk]
    calc (∑ a : Fin 3, (1 / 4 : ℝ) * ∑ k : Fin 4, (y k a) ^ 2)
        = (1 / 4 : ℝ) * ∑ a : Fin 3, ∑ k : Fin 4, (y k a) ^ 2 := by
          rw [Finset.mul_sum]
      _ = (1 / 4 : ℝ) * 4 := by rw [hsum]
      _ = 1 := by norm_num
  have hu_le (a : Fin 3) : u a ≤ (1 + q) / 2 := by
    let b : Fin 4 := ⟨a.1 + 1, by omega⟩
    have hinner : ⟪YL 0, YL b⟫ = 2 * u a - 1 := by
      calc ⟪YL 0, YL b⟫
          = ⟪∑ c : Fin 3, signs4 0 c • UL c, ∑ d : Fin 3, signs4 b d • UL d⟫ := by
            rw [hUL_exp 0, hUL_exp b]
        _ = ∑ c : Fin 3, signs4 0 c * signs4 b c * ‖UL c‖ ^ 2 :=
            inner_sign_expansion UL hUL_orth 0 b
        _ = ∑ c : Fin 3, (if c = a then (1 : ℝ) else -1) * u c := by
            refine Finset.sum_congr rfl fun c _ => ?_
            have hs := signs4_zero_next a c
            have hb : b = ⟨a.1 + 1, by omega⟩ := rfl
            rw [hb, hs]
        _ = 2 * u a - 1 := sum_sign_weight u hsumU a
    have hidx : idxL 0 ≠ idxL b := by
      intro h
      have hsub : eL 0 = eL b := Subtype.ext h
      have h0b : (0 : Fin 4) = b := eL.injective hsub
      have hv := congr_arg Fin.val h0b
      simp [b] at hv
    have hle : ⟪YL 0, YL b⟫ ≤ q := by
      have h := inner_le_of_ne hMax hidx
      simpa [YL] using h
    linarith
  have hv_nonneg (a : Fin 3) : 0 ≤ v a := by
    dsimp [v]
    have hs : 0 ≤ ∑ k : Fin 4, (y k a) ^ 2 :=
      Finset.sum_nonneg fun k _ => sq_nonneg _
    exact mul_nonneg (by norm_num) hs
  have hUR_bound (a : Fin 3) : ‖UR a‖ ^ 2 ≤ (1 + q) / 2 := by
    let b : Fin 4 := ⟨a.1 + 1, by omega⟩
    have hinner : ⟪YR 0, YR b⟫ = 2 * ‖UR a‖ ^ 2 - 1 := by
      calc ⟪YR 0, YR b⟫
          = ⟪∑ c : Fin 3, signs4 0 c • UR c, ∑ d : Fin 3, signs4 b d • UR d⟫ := by
            rw [hUR_exp 0, hUR_exp b]
        _ = ∑ c : Fin 3, signs4 0 c * signs4 b c * ‖UR c‖ ^ 2 :=
            inner_sign_expansion UR hUR_orth 0 b
        _ = ∑ c : Fin 3, (if c = a then (1 : ℝ) else -1) * ‖UR c‖ ^ 2 := by
            refine Finset.sum_congr rfl fun c _ => ?_
            have hs := signs4_zero_next a c
            have hb : b = ⟨a.1 + 1, by omega⟩ := rfl
            rw [hb, hs]
        _ = 2 * ‖UR a‖ ^ 2 - 1 := sum_sign_weight (fun c => ‖UR c‖ ^ 2) hUR_sum a
    have hidx : idxR 0 ≠ idxR b := by
      intro h
      have hsub : eR 0 = eR b := Subtype.ext h
      have h0b : (0 : Fin 4) = b := eR.injective hsub
      have hv := congr_arg Fin.val h0b
      simp [b] at hv
    have hle : ⟪YR 0, YR b⟫ ≤ q := by
      have h := inner_le_of_ne hMax hidx
      simpa [YR] using h
    linarith
  have hW_orth : ∀ b c : Fin 3, b ≠ c → ⟪Q (UR b), Q (UR c)⟫ = 0 := by
    intro b c hbc
    rw [Q.inner_map_map]
    exact hUR_orth b c hbc
  have hW_bound : ∀ b : Fin 3, ‖Q (UR b)‖ ^ 2 ≤ (1 + q) / 2 := by
    intro b
    rw [Q.norm_map]
    exact hUR_bound b
  have hv_le (a : Fin 3) : v a ≤ (1 + q) / 2 := by
    have hv_eq : v a = ∑ b : Fin 3, (Q (UR b) a) ^ 2 := by
      dsimp [v]
      have hy : ∀ k : Fin 4, y k a = ∑ b : Fin 3, signs4 k b * (Q (UR b) a) := by
        intro k; exact hQYR_coord k a
      simp_rw [hy]
      exact avg_sign_sq (fun b : Fin 3 => (Q (UR b) a))
    rw [hv_eq]
    exact sum_coord_sq_le_bound (fun b : Fin 3 => Q (UR b)) hW_orth
      (by linarith) hW_bound a
  have hz_ineq (β : Fin 4) :
      (∀ a : Fin 3, (Real.sqrt (u a) * y β a) ^ 2 ≤ q ^ 2) ∧
      ∀ i j k : Fin 3, i ≠ j → j ≠ k → k ≠ i →
        (Real.sqrt (u i) * y β i) ^ 2 + (Real.sqrt (u j) * y β j) ^ 2 -
          (Real.sqrt (u k) * y β k) ^ 2 ≤ q ^ 2 := by
    have hcross : ∀ α : Fin 4,
        (∑ a : Fin 3, (signs4 α a * Real.sqrt (u a)) * y β a) ≤ q := by
      intro α
      have hne : idxL α ≠ idxR β := by
        intro h
        have hmem : idxR β ∈ Iᶜ := (eR β).2
        have hnot : idxR β ∉ I := Finset.mem_compl.mp hmem
        exact hnot (h ▸ (eL α).2)
      have hle := inner_le_of_ne hMax hne
      have hinner : ⟪X (idxL α), X (idxR β)⟫ =
          ∑ a : Fin 3, (signs4 α a * Real.sqrt (u a)) * y β a := by
        rw [← Q.inner_map_map, inner_eq_sum_coord]
        refine Finset.sum_congr rfl fun a _ => ?_
        change (Q (YL α) a) * (Q (YR β) a) = _
        rw [hQYL_coord α a]
      rwa [hinner] at hle
    have hsign : ∀ α : Fin 4,
        (∑ a : Fin 3, signs4 α a * (Real.sqrt (u a) * y β a)) ≤ q := by
      intro α
      have h := hcross α
      convert h using 2
      ring
    have h0 : Real.sqrt (u 0) * y β 0 + Real.sqrt (u 1) * y β 1 +
        Real.sqrt (u 2) * y β 2 ≤ q := by
      have h := hsign 0
      simpa [signs4, Fin.sum_univ_three] using h
    have h1 : Real.sqrt (u 0) * y β 0 - Real.sqrt (u 1) * y β 1 -
        Real.sqrt (u 2) * y β 2 ≤ q := by
      have h := hsign 1
      simpa [signs4, Fin.sum_univ_three] using h
    have h2 : -(Real.sqrt (u 0) * y β 0) + Real.sqrt (u 1) * y β 1 -
        Real.sqrt (u 2) * y β 2 ≤ q := by
      have h := hsign 2
      simp [signs4, Fin.sum_univ_three] at h
      linarith
    have h3 : -(Real.sqrt (u 0) * y β 0) - (Real.sqrt (u 1) * y β 1) +
        Real.sqrt (u 2) * y β 2 ≤ q := by
      have h := hsign 3
      simp [signs4, Fin.sum_univ_three] at h
      linarith
    exact sign_pointwise (fun a : Fin 3 => Real.sqrt (u a) * y β a) q h0 h1 h2 h3
  have hz_sq_eq : ∀ (β : Fin 4) (a : Fin 3),
      (Real.sqrt (u a) * y β a) ^ 2 = u a * (y β a) ^ 2 := by
    intro β a
    rw [mul_pow, Real.sq_sqrt (by dsimp [u]; positivity)]
  have hprod (a : Fin 3) : u a * v a ≤ q ^ 2 := by
    have hsum : (∑ β : Fin 4, u a * (y β a) ^ 2) ≤ 4 * q ^ 2 := by
      calc (∑ β : Fin 4, u a * (y β a) ^ 2)
          = ∑ β : Fin 4, (Real.sqrt (u a) * y β a) ^ 2 := by
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [hz_sq_eq]
        _ ≤ ∑ β : Fin 4, q ^ 2 := by
            refine Finset.sum_le_sum fun β _ => ?_
            exact (hz_ineq β).1 a
        _ = 4 * q ^ 2 := by simp
    have hv4 : (∑ β : Fin 4, (y β a) ^ 2) = 4 * v a := by
      dsimp [v]; ring
    have hsum' : u a * (∑ β : Fin 4, (y β a) ^ 2) ≤ 4 * q ^ 2 := by
      simpa [Finset.mul_sum] using hsum
    rw [hv4] at hsum'
    nlinarith
  have htri (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
      u i * v i + u j * v j - u k * v k ≤ q ^ 2 := by
    have hsum : (∑ β : Fin 4,
        (u i * (y β i) ^ 2 + u j * (y β j) ^ 2 - u k * (y β k) ^ 2)) ≤ 4 * q ^ 2 := by
      calc (∑ β : Fin 4,
            (u i * (y β i) ^ 2 + u j * (y β j) ^ 2 - u k * (y β k) ^ 2))
          = ∑ β : Fin 4,
              ((Real.sqrt (u i) * y β i) ^ 2 + (Real.sqrt (u j) * y β j) ^ 2 -
                (Real.sqrt (u k) * y β k) ^ 2) := by
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [hz_sq_eq, hz_sq_eq, hz_sq_eq]
        _ ≤ ∑ β : Fin 4, q ^ 2 := by
            refine Finset.sum_le_sum fun β _ => ?_
            exact (hz_ineq β).2 i j k hij hjk hki
        _ = 4 * q ^ 2 := by simp
    have hv4 : ∀ a : Fin 3, (∑ β : Fin 4, (y β a) ^ 2) = 4 * v a := by
      intro a; dsimp [v]; ring
    have hsum_lhs : (∑ β : Fin 4,
        (u i * (y β i) ^ 2 + u j * (y β j) ^ 2 - u k * (y β k) ^ 2)) =
        4 * (u i * v i + u j * v j - u k * v k) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hv4 i, hv4 j, hv4 k]
      ring
    rw [hsum_lhs] at hsum
    nlinarith
  have hBlockData : blockData u v q := by
    refine ⟨hsumU, hsumV, ?_, ?_⟩
    · intro a
      exact ⟨⟨by dsimp [u]; positivity, hu_le a⟩,
        ⟨hv_nonneg a, hv_le a⟩, hprod a⟩
    · intro i j k hij hjk hki
      exact htri i j k hij hjk hki
  have hdiag : ∀ a : Fin 3,
      (∑ i : Fin 8, (Q (X i) a) * (Q (X i) a)) = 4 * (u a + v a) := by
    intro a
    have hsplit : (∑ i : Fin 8, (Q (X i) a) * (Q (X i) a)) =
        (∑ i ∈ I, (Q (X i) a) * (Q (X i) a)) +
        (∑ i ∈ J, (Q (X i) a) * (Q (X i) a)) := by
      rw [Finset.sum_add_sum_compl]
    rw [hsplit]
    have hR : (∑ i ∈ J, (Q (X i) a) * (Q (X i) a)) = 4 * v a := by
      simpa [sq] using hAxes_right a
    rw [hR]
    have hL : (∑ i ∈ I, (Q (X i) a) * (Q (X i) a)) = 4 * u a := by
      rw [← sum_fin4_eq_sum_finset eL (fun i => (Q (X i) a) * (Q (X i) a))]
      have h : ∀ k : Fin 4, (Q (X (idxL k)) a) * (Q (X (idxL k)) a) = u a := by
        intro k
        change (Q (YL k) a) * (Q (YL k) a) = u a
        rw [← sq]
        exact hQYL_sq k a
      calc (∑ x : Fin 4, (Q (X ↑(eL x)) a) * (Q (X ↑(eL x)) a))
          = ∑ x : Fin 4, u a := by
            refine Finset.sum_congr rfl fun x _ => ?_
            simpa [idxL] using h x
        _ = 4 * u a := by simp
    rw [hL]
    ring
  have hradius : 16 * blockRadius u v ≤ frameError X := by
    let XQ : Points 8 := fun i => Q (X i)
    have hframe_eq : frameError XQ = frameError X :=
      frameError_comp_orth X Q hUnit
    calc 16 * blockRadius u v
        = ∑ a : Fin 3, 16 * (u a + v a - 2 / 3) ^ 2 := by
          dsimp [blockRadius]
          rw [Finset.mul_sum]
      _ = ∑ a : Fin 3, ((∑ i : Fin 8, (Q (X i) a) * (Q (X i) a)) - 8 / 3) ^ 2 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hdiag a]
          ring
      _ ≤ ∑ a : Fin 3, ∑ b : Fin 3,
            ((∑ i : Fin 8, (Q (X i) a) * (Q (X i) b)) - if a = b then (8 : ℝ) / 3 else 0) ^ 2 := by
          refine Finset.sum_le_sum fun a _ => ?_
          have hnonneg : ∀ b ∈ (Finset.univ : Finset (Fin 3)),
              0 ≤ ((∑ i : Fin 8, (Q (X i) a) * (Q (X i) b)) -
                if a = b then (8 : ℝ) / 3 else 0) ^ 2 := by
            intro b _; exact sq_nonneg _
          have hsingle := Finset.single_le_sum hnonneg (Finset.mem_univ a)
          simpa using hsingle
      _ = frameError XQ := rfl
      _ = frameError X := hframe_eq
  refine ⟨u, v, hAxes, hBlockData, ?_⟩
  linarith

end Sphere.Proofs
