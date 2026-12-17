import SphereTasks.Part3

noncomputable section

open Sphere Sphere.Tasks
open scoped RealInnerProductSpace BigOperators Matrix

namespace M355Matrix

private lemma signs4_sq (i : Fin 4) (a : Fin 3) : signs4 i a ^ 2 = 1 := by
  fin_cases i <;> fin_cases a <;> norm_num [signs4]

private lemma signs4_sum_zero (a : Fin 3) : (∑ i : Fin 4, signs4 i a) = 0 := by
  fin_cases a <;> simp [signs4, Fin.sum_univ_four]

private lemma signs4_col_dot (a b : Fin 3) :
    (∑ k : Fin 4, signs4 k a * signs4 k b) = if a = b then 4 else 0 := by
  by_cases h : a = b
  · subst h
    have hk : ∀ k : Fin 4, signs4 k a * signs4 k a = 1 := fun k => by
      rw [← sq]; exact signs4_sq k a
    simp [hk]
  · rw [ite_eq_right h]
    fin_cases a <;> fin_cases b
    all_goals first | exact absurd rfl h | simp [signs4, Fin.sum_univ_four]

private lemma signs4_row_dot (k l : Fin 4) :
    (∑ a : Fin 3, signs4 k a * signs4 l a) = 4 * (if k = l then (1 : ℝ) else 0) - 1 := by
  fin_cases k <;> fin_cases l <;> norm_num [signs4, Fin.sum_univ_three]

private lemma sum_sq_le_sq_sum_four (y : Fin 4 → ℝ) (hy : ∀ i, 0 ≤ y i) :
    (∑ i, y i ^ 2) ≤ (∑ i, y i) ^ 2 := by
  simp only [Fin.sum_univ_four]
  nlinarith [mul_nonneg (hy 0) (hy 1), mul_nonneg (hy 0) (hy 2),
    mul_nonneg (hy 0) (hy 3), mul_nonneg (hy 1) (hy 2),
    mul_nonneg (hy 1) (hy 3), mul_nonneg (hy 2) (hy 3)]

private lemma eq_zero_products_of_sq_eq_sq_four (y : Fin 4 → ℝ) (hy : ∀ i, 0 ≤ y i)
    (h : (∑ i, y i ^ 2) = (∑ i, y i) ^ 2) :
    y 0 * y 1 = 0 ∧ y 0 * y 2 = 0 ∧ y 0 * y 3 = 0 ∧
    y 1 * y 2 = 0 ∧ y 1 * y 3 = 0 ∧ y 2 * y 3 = 0 := by
  simp only [Fin.sum_univ_four] at h
  have h01 := mul_nonneg (hy 0) (hy 1)
  have h02 := mul_nonneg (hy 0) (hy 2)
  have h03 := mul_nonneg (hy 0) (hy 3)
  have h12 := mul_nonneg (hy 1) (hy 2)
  have h13 := mul_nonneg (hy 1) (hy 3)
  have h23 := mul_nonneg (hy 2) (hy 3)
  have hpairs : 2 * (y 0 * y 1 + y 0 * y 2 + y 0 * y 3 + y 1 * y 2 + y 1 * y 3 + y 2 * y 3) = 0 := by
    nlinarith [h]
  constructor
  · linarith [h01, h02, h03, h12, h13, h23, hpairs]
  constructor
  · linarith [h01, h02, h03, h12, h13, h23, hpairs]
  constructor
  · linarith [h01, h02, h03, h12, h13, h23, hpairs]
  constructor
  · linarith [h01, h02, h03, h12, h13, h23, hpairs]
  constructor
  · linarith [h01, h02, h03, h12, h13, h23, hpairs]
  · linarith [h01, h02, h03, h12, h13, h23, hpairs]

private lemma row_unique_four (y : Fin 4 → ℝ) (hy : ∀ i, 0 ≤ y i)
    (hsum : ∑ i, y i = 4) (hsq : ∑ i, y i ^ 2 = 16) :
    ∃ j : Fin 4, y j = 4 ∧ ∀ i, i ≠ j → y i = 0 := by
  have hsq_eq : (∑ i, y i ^ 2) = (∑ i, y i) ^ 2 := by rw [hsum]; linarith [hsq]
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ :=
    eq_zero_products_of_sq_eq_sq_four y hy hsq_eq
  have prod_zero (a b : Fin 4) (h : y a * y b = 0) (ha : 0 < y a) : y b = 0 := by
    by_contra hne
    have hpos : 0 < y b := lt_of_le_of_ne (hy b) (Ne.symm hne)
    have hp : 0 < y a * y b := mul_pos ha hpos
    linarith
  by_cases h0 : 0 < y 0
  · have h1 : y 1 = 0 := prod_zero 0 1 h01 h0
    have h2 : y 2 = 0 := prod_zero 0 2 h02 h0
    have h3 : y 3 = 0 := prod_zero 0 3 h03 h0
    refine ⟨0, ?_, ?_⟩
    · simp only [Fin.sum_univ_four, h1, h2, h3, add_zero] at hsum
      exact hsum
    · intro i hi
      fin_cases i <;> simp_all
  · have hy0 : y 0 = 0 := le_antisymm (le_of_not_gt h0) (hy 0)
    by_cases h1 : 0 < y 1
    · have h2 : y 2 = 0 := prod_zero 1 2 h12 h1
      have h3 : y 3 = 0 := prod_zero 1 3 h13 h1
      refine ⟨1, ?_, ?_⟩
      · simp only [Fin.sum_univ_four, hy0, h2, h3, add_zero, zero_add] at hsum
        exact hsum
      · intro i hi
        fin_cases i <;> simp_all
    · have hy1 : y 1 = 0 := le_antisymm (le_of_not_gt h1) (hy 1)
      by_cases h2 : 0 < y 2
      · have h3 : y 3 = 0 := prod_zero 2 3 h23 h2
        refine ⟨2, ?_, ?_⟩
        · simp only [Fin.sum_univ_four, hy0, hy1, h3, add_zero, zero_add] at hsum
          exact hsum
        · intro i hi
          fin_cases i <;> simp_all
      · have hy2 : y 2 = 0 := le_antisymm (le_of_not_gt h2) (hy 2)
        refine ⟨3, ?_, ?_⟩
        · simp only [Fin.sum_univ_four, hy0, hy1, hy2, zero_add] at hsum
          exact hsum
        · intro i hi
          fin_cases i <;> simp_all

private lemma rigidity_of_bound (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hrow : ∀ i, ∑ j, M i j = 0) (hcol : ∀ j, ∑ i, M i j = 0)
    (hfrob : ∑ i, ∑ j, M i j ^ 2 = 48)
    (hbound : ∀ i j, M i j ≤ 1) :
    ∃ π : Equiv.Perm (Fin 4), ∀ i j, M i j = 1 - (if j = π i then 4 else 0) := by
  let y : Fin 4 → Fin 4 → ℝ := fun i j => 1 - M i j
  have hy : ∀ i j, 0 ≤ y i j := fun i j => by dsimp [y]; linarith [hbound i j]
  have hyrow : ∀ i, ∑ j, y i j = 4 := by
    intro i
    dsimp [y]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [hrow i]
    norm_num
  have hycol : ∀ j, ∑ i, y i j = 4 := by
    intro j
    dsimp [y]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [hcol j]
    norm_num
  have hysq : ∑ i, ∑ j, y i j ^ 2 = 64 := by
    have hterm : ∀ i j, y i j ^ 2 = 1 - 2 * M i j + M i j ^ 2 := fun i j => by
      dsimp [y]; ring
    calc ∑ i, ∑ j, y i j ^ 2
        = ∑ i, ∑ j, (1 - 2 * M i j + M i j ^ 2) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j
      _ = ∑ i, ((∑ j, (1 : ℝ)) - (∑ j, 2 * M i j) + (∑ j, M i j ^ 2)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = ∑ i, (4 - 0 + ∑ j, M i j ^ 2) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have h1 : (∑ j : Fin 4, (1 : ℝ)) = 4 := by simp
          have h2 : (∑ j : Fin 4, 2 * M i j) = 0 := by
            rw [← Finset.mul_sum, hrow i, mul_zero]
          rw [h1, h2]
      _ = 64 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [hfrob]
          norm_num
  have hrow_le : ∀ i, ∑ j, y i j ^ 2 ≤ 16 := by
    intro i
    have h := sum_sq_le_sq_sum_four (y i) (fun j => hy i j)
    rw [hyrow i] at h
    linarith
  have hrow_eq : ∀ i, ∑ j, y i j ^ 2 = 16 := by
    intro i
    have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ 16 - ∑ j, y k j ^ 2 :=
      fun k _ => by linarith [hrow_le k]
    have hsum0 : (∑ k : Fin 4, (16 - ∑ j, y k j ^ 2)) = 0 := by
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hysq]
      norm_num
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 i (Finset.mem_univ i)
    linarith
  have hrow_uniq : ∀ i, ∃ j, y i j = 4 ∧ ∀ k, k ≠ j → y i k = 0 :=
    fun i => row_unique_four (y i) (fun j => hy i j) (hyrow i) (hrow_eq i)
  choose p hp4 hp0 using hrow_uniq
  have hp_inj : Function.Injective p := by
    intro i1 i2 hEq
    by_contra hne
    let l := p i1
    have h2mem : i2 ∈ (Finset.univ : Finset (Fin 4)).erase i1 := by
      simp [Ne.symm hne]
    have hle : y i2 l ≤ ∑ k ∈ (Finset.univ : Finset (Fin 4)).erase i1, y k l :=
      Finset.single_le_sum (fun k _ => hy k l) h2mem
    have hsplit : y i1 l + ∑ k ∈ (Finset.univ : Finset (Fin 4)).erase i1, y k l = ∑ k, y k l := by
      simpa using (Finset.add_sum_erase (Finset.univ : Finset (Fin 4)) (fun k => y k l)
        (Finset.mem_univ i1))
    have h4a : y i1 l = 4 := hp4 i1
    have h4b : y i2 l = 4 := by
      have := hp4 i2
      rw [← hEq] at this
      exact this
    linarith [hycol l, hsplit, hle, h4a, h4b]
  have hbij : Function.Bijective p := Finite.injective_iff_bijective.mp hp_inj
  let π : Equiv.Perm (Fin 4) := Equiv.ofBijective p hbij
  refine ⟨π, ?_⟩
  intro i j
  have hπ : π i = p i := by simp [π]
  have hyij : y i j = if j = p i then 4 else 0 := by
    by_cases hj : j = p i
    · rw [ite_eq_left hj]; simpa [hj] using hp4 i
    · rw [ite_eq_right hj]; exact hp0 i j hj
  dsimp [y] at hyij
  rw [hπ, ← hyij]
  ring

private lemma signs4_col_dot' (a b : Fin 3) :
    (∑ k : Fin 4, signs4 (Equiv.refl (Fin 4) k) a * signs4 k b) = if a = b then 4 else 0 := by
  simpa using signs4_col_dot a b

private lemma sum4_perm (f : Fin 4 → Fin 4 → Fin 3 → Fin 3 → ℝ) :
    (∑ k : Fin 4, ∑ l : Fin 4, ∑ j : Fin 3, ∑ j' : Fin 3, f k l j j') =
    (∑ j : Fin 3, ∑ j' : Fin 3, ∑ k : Fin 4, ∑ l : Fin 4, f k l j j') := by
  calc
    (∑ k : Fin 4, ∑ l : Fin 4, ∑ j : Fin 3, ∑ j' : Fin 3, f k l j j')
      = ∑ k : Fin 4, ∑ j : Fin 3, ∑ l : Fin 4, ∑ j' : Fin 3, f k l j j' := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ k : Fin 4, ∑ j : Fin 3, ∑ j' : Fin 3, ∑ l : Fin 4, f k l j j' := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ j : Fin 3, ∑ k : Fin 4, ∑ j' : Fin 3, ∑ l : Fin 4, f k l j j' := by
        rw [Finset.sum_comm]
    _ = ∑ j : Fin 3, ∑ j' : Fin 3, ∑ k : Fin 4, ∑ l : Fin 4, f k l j j' := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]

-- Matrix rigidity alignment lemma
private lemma align_matrix
    (A B : Matrix (Fin 4) (Fin 3) ℝ) (u v : Fin 3 → ℝ) (q : ℝ)
    (ρ : Equiv.Perm (Fin 4))
    (hA : ∀ k j, A k j = signs4 (ρ k) j * Real.sqrt (u j))
    (hBgram : ∀ j j', (∑ l : Fin 4, B l j * B l j') = if j = j' then 4 * v j else 0)
    (hBcol : ∀ j, (∑ l : Fin 4, B l j) = 0)
    (hbound : ∀ k l, (∑ j : Fin 3, A k j * B l j) ≤ q)
    (hu : ∀ j, 0 < u j)
    (hsat : ∀ j, u j * v j = q ^ 2)
    (hq : 0 < q) :
    ∃ π : Equiv.Perm (Fin 4),
      ∀ l j, B l j = -signs4 (ρ (π.symm l)) j * Real.sqrt (v j) := by
  let C : Matrix (Fin 4) (Fin 4) ℝ := A * Bᵀ
  let M : Matrix (Fin 4) (Fin 4) ℝ := fun i j => C i j / q
  have hCentry : ∀ k l, C k l = ∑ j : Fin 3, A k j * B l j := by
    intro k l; simp [C, Matrix.mul_apply, Matrix.transpose_apply]
  have hAcol : ∀ j, (∑ k : Fin 4, A k j) = 0 := by
    intro j
    calc (∑ k : Fin 4, A k j)
        = ∑ k : Fin 4, (signs4 (ρ k) j * Real.sqrt (u j)) := by
          refine Finset.sum_congr rfl fun k _ => hA k j
      _ = (∑ k : Fin 4, signs4 (ρ k) j) * Real.sqrt (u j) := by rw [Finset.sum_mul]
      _ = (∑ k : Fin 4, signs4 k j) * Real.sqrt (u j) := by
          congr 1
          exact Equiv.sum_comp ρ (fun k => signs4 k j)
      _ = 0 := by rw [signs4_sum_zero, zero_mul]
  have hAgram : ∀ j j', (∑ k : Fin 4, A k j * A k j') =
      if j = j' then 4 * u j else 0 := by
    intro j j'
    calc (∑ k : Fin 4, A k j * A k j')
        = ∑ k : Fin 4, (signs4 (ρ k) j * signs4 (ρ k) j') *
            (Real.sqrt (u j) * Real.sqrt (u j')) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hA k j, hA k j']; ring
      _ = (∑ k : Fin 4, signs4 (ρ k) j * signs4 (ρ k) j') *
            (Real.sqrt (u j) * Real.sqrt (u j')) := by rw [Finset.sum_mul]
      _ = (if j = j' then (4 : ℝ) else 0) *
            (Real.sqrt (u j) * Real.sqrt (u j')) := by
          congr 1
          calc (∑ k : Fin 4, signs4 (ρ k) j * signs4 (ρ k) j')
              = ∑ k : Fin 4, signs4 k j * signs4 k j' :=
                Equiv.sum_comp ρ (fun k => signs4 k j * signs4 k j')
            _ = if j = j' then (4 : ℝ) else 0 := signs4_col_dot j j'
      _ = if j = j' then 4 * u j else 0 := by
          by_cases hjj : j = j'
          · subst hjj
            simp only [↓reduceIte]
            have hsqrt : Real.sqrt (u j) * Real.sqrt (u j) = u j := by
              rw [← sq, Real.sq_sqrt (le_of_lt (hu j))]
            rw [hsqrt]
          · simp [hjj]
  have hrow : ∀ i, (∑ j : Fin 4, M i j) = 0 := by
    intro k
    dsimp [M]
    rw [← Finset.sum_div]
    have hsumC : (∑ l : Fin 4, C k l) = 0 := by
      calc (∑ l : Fin 4, C k l)
          = ∑ l : Fin 4, ∑ j : Fin 3, A k j * B l j := by
            refine Finset.sum_congr rfl fun l _ => hCentry k l
        _ = ∑ j : Fin 3, A k j * (∑ l : Fin 4, B l j) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
        _ = 0 := by simp [hBcol]
    rw [hsumC, zero_div]
  have hcol : ∀ l, (∑ k : Fin 4, M k l) = 0 := by
    intro l
    dsimp [M]
    rw [← Finset.sum_div]
    have hsumC : (∑ k : Fin 4, C k l) = 0 := by
      calc (∑ k : Fin 4, C k l)
          = ∑ k : Fin 4, ∑ j : Fin 3, A k j * B l j := by
            refine Finset.sum_congr rfl fun k _ => hCentry k l
        _ = ∑ j : Fin 3, (∑ k : Fin 4, A k j) * B l j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
        _ = 0 := by simp [hAcol]
    rw [hsumC, zero_div]
  have hfrob : (∑ i : Fin 4, ∑ j : Fin 4, M i j ^ 2) = 48 := by
    have hCsq : (∑ i : Fin 4, ∑ j : Fin 4, C i j ^ 2) = 48 * q ^ 2 := by
      have hexp : ∀ k l : Fin 4, C k l ^ 2 =
          ∑ j : Fin 3, ∑ j' : Fin 3,
            (A k j * A k j') * (B l j * B l j') := by
        intro k l
        rw [hCentry k l, sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by ring
      calc (∑ k : Fin 4, ∑ l : Fin 4, C k l ^ 2)
          = ∑ k : Fin 4, ∑ l : Fin 4, ∑ j : Fin 3, ∑ j' : Fin 3,
              (A k j * A k j') * (B l j * B l j') := by
            simp_rw [hexp]
        _ = ∑ j : Fin 3, ∑ j' : Fin 3, ∑ k : Fin 4, ∑ l : Fin 4,
              (A k j * A k j') * (B l j * B l j') := by
            rw [sum4_perm (fun k l j j' => (A k j * A k j') * (B l j * B l j'))]
        _ = ∑ j : Fin 3, ∑ j' : Fin 3,
              (∑ k : Fin 4, A k j * A k j') * (∑ l : Fin 4, B l j * B l j') := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
            rw [Finset.sum_mul_sum]
        _ = ∑ j : Fin 3, ∑ j' : Fin 3,
              (if j = j' then 4 * u j else 0) *
              (if j = j' then 4 * v j else 0) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
            rw [hAgram j j', hBgram j j']
        _ = 48 * q ^ 2 := by
            simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
              Finset.mem_univ, ↓reduceIte]
            have : ∀ j : Fin 3, (4 * u j) * (4 * v j) = 16 * (u j * v j) := fun j => by ring
            simp_rw [this, hsat]
            simp only [Fin.sum_univ_three]
            ring
    calc (∑ i : Fin 4, ∑ j : Fin 4, M i j ^ 2)
        = ∑ i : Fin 4, ∑ j : Fin 4, (C i j ^ 2 / q ^ 2) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          dsimp [M]; ring
      _ = (∑ i : Fin 4, ∑ j : Fin 4, C i j ^ 2) / q ^ 2 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_div]
      _ = 48 := by
          rw [hCsq]
          field_simp [hq.ne']
  have hboundM : ∀ i j, M i j ≤ 1 := by
    intro k l
    dsimp [M]
    rw [div_le_one hq]
    exact hbound k l
  obtain ⟨π, hπ⟩ := rigidity_of_bound M hrow hcol hfrob hboundM
  refine ⟨π, ?_⟩
  -- uniqueness
  let Bc : Matrix (Fin 4) (Fin 3) ℝ :=
    fun l j => -signs4 (ρ (π.symm l)) j * Real.sqrt (v j)
  have hsumBc : ∀ k l : Fin 4, (A * Bcᵀ) k l =
      q * (1 - (if l = π k then (4 : ℝ) else 0)) := by
    intro k l
    have hBcEntry : (A * Bcᵀ) k l = ∑ j : Fin 3, A k j * Bc l j := by
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [hBcEntry]
    have hterm : ∀ j : Fin 3, A k j * Bc l j =
        -(signs4 (ρ k) j * signs4 (ρ (π.symm l)) j) *
          (Real.sqrt (u j) * Real.sqrt (v j)) := by
      intro j
      dsimp [Bc]
      rw [hA k j]
      ring
    simp_rw [hterm]
    have hsqrtuv : ∀ j : Fin 3, Real.sqrt (u j) * Real.sqrt (v j) = q := by
      intro j
      rw [← Real.sqrt_mul (le_of_lt (hu j)), hsat j, Real.sqrt_sq (le_of_lt hq)]
    simp_rw [hsqrtuv]
    have hsum : (∑ j : Fin 3, signs4 (ρ k) j * signs4 (ρ (π.symm l)) j) =
        4 * (if k = π.symm l then (1 : ℝ) else 0) - 1 := by
      have h := signs4_row_dot (ρ k) (ρ (π.symm l))
      simpa [ρ.injective.eq_iff] using h
    calc (∑ j : Fin 3, -(signs4 (ρ k) j * signs4 (ρ (π.symm l)) j) * q)
        = -q * (∑ j : Fin 3, signs4 (ρ k) j * signs4 (ρ (π.symm l)) j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = -q * (4 * (if k = π.symm l then (1 : ℝ) else 0) - 1) := by rw [hsum]
      _ = q * (1 - (if l = π k then (4 : ℝ) else 0)) := by
          by_cases hlk : l = π k
          · have hkl : k = π.symm l := by
              simpa [hlk] using (Equiv.symm_apply_apply π k).symm
            rw [if_pos hlk, if_pos hkl]
            ring
          · have hkl : k ≠ π.symm l := by
              intro h
              apply hlk
              rw [h, Equiv.apply_symm_apply]
            rw [if_neg hlk, if_neg hkl]
            ring
  have hCeq : C = A * Bcᵀ := by
    ext k l
    have hCkl : C k l = q * (1 - (if l = π k then (4 : ℝ) else 0)) := by
      have := hπ k l
      dsimp [M] at this
      field_simp [hq.ne'] at this
      linarith
    rw [hCkl, hsumBc k l]
  -- uniqueness via rows of D orthogonal to columns of A
  let D : Matrix (Fin 4) (Fin 3) ℝ := B - Bc
  have hAD : A * Dᵀ = 0 := by
    have : A * Bᵀ - A * Bcᵀ = 0 := by
      rw [← hCeq]; simp [C]
    -- A * D^T = A*(B^T - Bc^T)
    simpa [D, Matrix.mul_sub, Matrix.transpose_sub] using this
  have hD : D = 0 := by
    ext l j
    have hrowzero : ∑ k : Fin 4, (A * Dᵀ) k l = 0 := by simp [hAD]
    -- instead use square sum of entries of A*D^T
    have hsqzero : ∑ k : Fin 4, ((A * Dᵀ) k l) ^ 2 = 0 := by
      have : ∀ k : Fin 4, (A * Dᵀ) k l = 0 := by
        intro k
        have := congr_fun (congr_fun hAD k) l
        simpa using this
      simp [this]
    have hExpand : ∑ k : Fin 4, ((A * Dᵀ) k l) ^ 2 =
        4 * ∑ j : Fin 3, u j * (D l j) ^ 2 := by
      have hrow : ∀ k : Fin 4, (A * Dᵀ) k l = ∑ j : Fin 3, A k j * D l j := by
        intro k; simp [Matrix.mul_apply, Matrix.transpose_apply]
      calc ∑ k : Fin 4, ((A * Dᵀ) k l) ^ 2
          = ∑ k : Fin 4, ∑ j : Fin 3, ∑ j' : Fin 3,
              (A k j * A k j') * (D l j * D l j') := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hrow k, sq, Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by ring
        _ = ∑ j : Fin 3, ∑ j' : Fin 3,
              (∑ k : Fin 4, A k j * A k j') * (D l j * D l j') := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j' _ => ?_
            rw [Finset.sum_mul]
        _ = ∑ j : Fin 3, ∑ j' : Fin 3,
              (if j = j' then 4 * u j else 0) * (D l j * D l j') := by
            simp_rw [hAgram]
        _ = 4 * ∑ j : Fin 3, u j * (D l j) ^ 2 := by
            simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
              Finset.mem_univ, ↓reduceIte]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
    have hsumD : ∑ j : Fin 3, u j * (D l j) ^ 2 = 0 := by linarith
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ u j * (D l j) ^ 2 := by
      intro j _; exact mul_nonneg (le_of_lt (hu j)) (sq_nonneg _)
    have hzeroj := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsumD j (Finset.mem_univ j)
    have huj : u j ≠ 0 := (hu j).ne'
    have := (mul_eq_zero.mp hzeroj).resolve_left huj
    exact sq_eq_zero_iff.mp this
  intro l j
  have hDlj : D l j = 0 := by simpa using congr_fun (congr_fun hD l) j
  have hBlj : B l j = Bc l j := sub_eq_zero.mp hDlj
  simpa [Bc] using hBlj

/-! Sign matrix normal form (adapted from standard 4x3 Hadamard rows). -/

private lemma sign_matrix_row_dot (E : Fin 4 → Fin 3 → ℝ)
    (hsign : ∀ i j, E i j = 1 ∨ E i j = -1)
    (hcolsum : ∀ j, ∑ i, E i j = 0)
    (hcolorth : ∀ j k, j ≠ k → ∑ i, E i j * E i k = 0) :
    ∀ i k : Fin 4, i ≠ k → ∑ j : Fin 3, E i j * E k j = -1 := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
    if hj : j = 0 then 1 else E i ⟨j.1 - 1, by omega⟩
  have hsq : ∀ i j, E i j * E i j = 1 := by
    intro i j
    rcases hsign i j with h | h <;> simp [h]
  have hM0 : ∀ i, M i 0 = 1 := by intro i; rfl
  have hM1 : ∀ i, M i 1 = E i 0 := by intro i; rfl
  have hM2 : ∀ i, M i 2 = E i 1 := by intro i; rfl
  have hM3 : ∀ i, M i 3 = E i 2 := by intro i; rfl
  have hMM : M.transpose * M = (4 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext j k
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simp_rw [Matrix.transpose_apply]
    fin_cases j <;> fin_cases k <;>
      simp [hM0, hM1, hM2, hM3, hsq, hcolsum, hcolorth, Fin.sum_univ_four]
  have hN : ((1 / 4 : ℝ) • M.transpose) * M = 1 := by
    rw [Matrix.smul_mul, hMM, smul_smul]
    norm_num
  have hMN : M * ((1 / 4 : ℝ) • M.transpose) = 1 :=
    (mul_eq_one_comm.mp hN)
  have hMMt : M * M.transpose = (4 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    have h := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => (4 : ℝ) • A) hMN
    simpa [Matrix.mul_smul, Matrix.smul_mul, smul_smul] using h
  intro i k hik
  have h := congr_fun (congr_fun hMMt i) k
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h
  simp_rw [Matrix.transpose_apply] at h
  have hsum4 : ∑ j : Fin 4, M i j * M k j = 1 + ∑ j : Fin 3, E i j * E k j := by
    rw [Fin.sum_univ_four]
    rw [hM0 i, hM0 k, one_mul, hM1 i, hM1 k, hM2 i, hM2 k, hM3 i, hM3 k]
    rw [Fin.sum_univ_three]
    ring
  rw [hsum4] at h
  have hik' : (if i = k then (1 : ℝ) else 0) = 0 := by simp [hik]
  rw [hik'] at h
  linarith

private lemma sign_vec_eq_signs4 (ε : Fin 3 → ℝ)
    (hsign : ∀ j, ε j = 1 ∨ ε j = -1)
    (hprod : (∏ j : Fin 3, ε j) = 1) :
    ∃ k : Fin 4, ∀ j, ε j = signs4 k j := by
  have h0 := hsign 0; have h1 := hsign 1; have h2 := hsign 2
  rw [Fin.prod_univ_three] at hprod
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · refine ⟨0, ?_⟩; intro j; fin_cases j <;> simp [signs4, h0, h1, h2]
  · exfalso; rw [h0, h1, h2] at hprod; norm_num at hprod
  · exfalso; rw [h0, h1, h2] at hprod; norm_num at hprod
  · refine ⟨1, ?_⟩; intro j; fin_cases j <;> simp [signs4, h0, h1, h2]
  · exfalso; rw [h0, h1, h2] at hprod; norm_num at hprod
  · refine ⟨2, ?_⟩; intro j; fin_cases j <;> simp [signs4, h0, h1, h2]
  · refine ⟨3, ?_⟩; intro j; fin_cases j <;> simp [signs4, h0, h1, h2]
  · exfalso; rw [h0, h1, h2] at hprod; norm_num at hprod

private lemma sign_prod_three {a b c : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) (hsum : a + b + c = -1) : a * b * c = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · exfalso; norm_num at hsum
  · exfalso; norm_num at hsum
  · exfalso; norm_num at hsum
  · norm_num
  · exfalso; norm_num at hsum
  · norm_num
  · norm_num
  · exfalso; norm_num at hsum

private lemma sign_matrix_row_prod_eq (E : Fin 4 → Fin 3 → ℝ)
    (hsign : ∀ i j, E i j = 1 ∨ E i j = -1)
    (hcolsum : ∀ j, ∑ i, E i j = 0)
    (hcolorth : ∀ j k, j ≠ k → ∑ i, E i j * E i k = 0) :
    ∀ i k : Fin 4, (∏ j : Fin 3, E i j) = (∏ j : Fin 3, E k j) := by
  have hdot := sign_matrix_row_dot E hsign hcolsum hcolorth
  have hprod_sign : ∀ i : Fin 4, (∏ j : Fin 3, E i j) = 1 ∨ (∏ j : Fin 3, E i j) = -1 := by
    intro i
    rw [Fin.prod_univ_three]
    rcases hsign i 0 with h0 | h0 <;> rcases hsign i 1 with h1 | h1 <;>
      rcases hsign i 2 with h2 | h2 <;> simp [h0, h1, h2]
  intro i k
  by_cases hik : i = k
  · subst hik; rfl
  · have hDsign : ∀ j : Fin 3, E i j * E k j = 1 ∨ E i j * E k j = -1 := by
      intro j
      rcases hsign i j with h1 | h1 <;> rcases hsign k j with h2 | h2 <;> simp [h1, h2]
    have hDsum : ∑ j : Fin 3, E i j * E k j = -1 := hdot i k hik
    rw [Fin.sum_univ_three] at hDsum
    have hDprod : (∏ j : Fin 3, E i j * E k j) = 1 := by
      rw [Fin.prod_univ_three]
      exact sign_prod_three (hDsign 0) (hDsign 1) (hDsign 2) hDsum
    have hsplit : (∏ j : Fin 3, E i j * E k j) =
        (∏ j : Fin 3, E i j) * (∏ j : Fin 3, E k j) := by
      rw [Finset.prod_mul_distrib]
    rw [hsplit] at hDprod
    rcases hprod_sign i with hi | hi <;> rcases hprod_sign k with hk | hk
    · simp [hi, hk] at hDprod ⊢
    · exfalso; norm_num [hi, hk] at hDprod
    · exfalso; norm_num [hi, hk] at hDprod
    · simp [hi, hk] at hDprod ⊢

private lemma sign_matrix_row_injective (E : Fin 4 → Fin 3 → ℝ)
    (hsign : ∀ i j, E i j = 1 ∨ E i j = -1)
    (hcolsum : ∀ j, ∑ i, E i j = 0)
    (hcolorth : ∀ j k, j ≠ k → ∑ i, E i j * E i k = 0) :
    Function.Injective (fun i : Fin 4 => fun j : Fin 3 => E i j) := by
  intro i k h_eq
  by_contra hik
  have hdot := sign_matrix_row_dot E hsign hcolsum hcolorth i k hik
  have : ∑ j : Fin 3, E i j * E k j = ∑ j : Fin 3, E i j * E i j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hjk : E i j = E k j := congr_fun h_eq j
    rw [← hjk]
  rw [this] at hdot
  have hsq : ∀ j : Fin 3, E i j * E i j = 1 := by
    intro j; rcases hsign i j with h | h <;> simp [h]
  have h1 : ∑ j : Fin 3, E i j * E i j = 3 := by
    simp [hsq]
  rw [h1] at hdot
  norm_num at hdot

private noncomputable def coordSignEquiv (δ : Fin 3 → ℝ) (hδ : ∀ j, δ j * δ j = 1) :
    E ≃ₗᵢ[ℝ] E :=
  LinearIsometryEquiv.mk
    { toFun := fun x => WithLp.toLp 2 (fun j => δ j * x j)
      invFun := fun x => WithLp.toLp 2 (fun j => δ j * x j)
      left_inv := by
        intro x
        ext j
        calc δ j * (δ j * x j) = (δ j * δ j) * x j := by ring
          _ = x j := by rw [hδ j, one_mul]
      right_inv := by
        intro x
        ext j
        calc δ j * (δ j * x j) = (δ j * δ j) * x j := by ring
          _ = x j := by rw [hδ j, one_mul]
      map_add' := by
        intro x y
        ext j
        simp [mul_add]
      map_smul' := by
        intro a x
        ext j
        simp [mul_left_comm] }
    (by
      intro x
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hdj : |δ j| = 1 := by
        have := hδ j
        nlinarith [sq_abs (δ j), abs_nonneg (δ j)]
      simp [Real.norm_eq_abs, hdj])

private lemma coordSignEquiv_apply (δ : Fin 3 → ℝ) (hδ : ∀ j, δ j * δ j = 1) (x : E) (j : Fin 3) :
    (coordSignEquiv δ hδ x) j = δ j * x j := by
  rfl

private lemma first_group_standard (A : Fin 4 → Fin 3 → ℝ) (u : Fin 3 → ℝ)
    (hu : ∀ j, 0 < u j)
    (hsq : ∀ k j, A k j ^ 2 = u j)
    (hcolsum : ∀ j, (∑ k : Fin 4, A k j) = 0)
    (hcolorth : ∀ j l, j ≠ l → (∑ k : Fin 4, A k j * A k l) = 0) :
    ∃ (δ : Fin 3 → ℝ) (ρ : Equiv.Perm (Fin 4)),
      (∀ j, δ j * δ j = 1) ∧
      ∀ k j, δ j * A k j = signs4 (ρ k) j * Real.sqrt (u j) := by
  let root : Fin 3 → ℝ := fun j => Real.sqrt (u j)
  have hroot_pos : ∀ j, 0 < root j := fun j => Real.sqrt_pos.mpr (hu j)
  have hroot_ne : ∀ j, root j ≠ 0 := fun j => (hroot_pos j).ne'
  let E : Fin 4 → Fin 3 → ℝ := fun k j => A k j / root j
  have hE_sq : ∀ k j, E k j = 1 ∨ E k j = -1 := by
    intro k j
    dsimp [E]
    have hsqkj := hsq k j
    have hroot_sq : root j ^ 2 = u j := Real.sq_sqrt (le_of_lt (hu j))
    have hdiv_sq : (A k j / root j) ^ 2 = 1 := by
      rw [div_pow, hsqkj, hroot_sq]
      exact div_self (ne_of_gt (hu j))
    exact sq_eq_one_iff.mp hdiv_sq
  have hE_colsum : ∀ j, (∑ k : Fin 4, E k j) = 0 := by
    intro j
    dsimp [E]
    rw [← Finset.sum_div, hcolsum j, zero_div]
  have hE_colorth : ∀ j l, j ≠ l → (∑ k : Fin 4, E k j * E k l) = 0 := by
    intro j l hjl
    dsimp [E]
    have : ∀ k : Fin 4, (A k j / root j) * (A k l / root l) =
        (A k j * A k l) / (root j * root l) := fun k => by ring
    simp_rw [this]
    rw [← Finset.sum_div, hcolorth j l hjl, zero_div]
  let p : ℝ := ∏ j : Fin 3, E 0 j
  have hp_sign : p = 1 ∨ p = -1 := by
    dsimp [p]
    rw [Fin.prod_univ_three]
    rcases hE_sq 0 0 with h0 | h0 <;> rcases hE_sq 0 1 with h1 | h1 <;>
      rcases hE_sq 0 2 with h2 | h2 <;> simp [h0, h1, h2]
  let δ : Fin 3 → ℝ := fun j => if p = 1 then 1 else if j = 0 then -1 else 1
  have hδsign : ∀ j, δ j = 1 ∨ δ j = -1 := by
    intro j
    by_cases hp : p = 1
    · left; simp [δ, hp]
    · by_cases hj : j = 0
      · right; simp [δ, hp, hj]
      · left; simp [δ, hp, hj]
  have hδsq : ∀ j, δ j * δ j = 1 := by
    intro j
    rcases hδsign j with h | h <;> simp [h]
  let E' : Fin 4 → Fin 3 → ℝ := fun k j => δ j * E k j
  have hE'_sign : ∀ k j, E' k j = 1 ∨ E' k j = -1 := by
    intro k j
    dsimp [E']
    rcases hδsign j with h1 | h1 <;> rcases hE_sq k j with h2 | h2 <;> simp [h1, h2]
  have hprodδ : (∏ j : Fin 3, δ j) = p := by
    by_cases hp : p = 1
    · dsimp [δ]
      simp [hp]
    · have hp' : p = -1 := by
        rcases hp_sign with h | h
        · exact absurd h hp
        · exact h
      dsimp [δ]
      simp only [hp, ↓reduceIte]
      rw [Fin.prod_univ_three]
      simp
      exact hp'.symm
  have hE'_prod : ∀ k, (∏ j : Fin 3, E' k j) = 1 := by
    intro k
    have hprodEk : (∏ j : Fin 3, E k j) = p :=
      sign_matrix_row_prod_eq E hE_sq hE_colsum hE_colorth k 0
    calc (∏ j : Fin 3, E' k j)
        = (∏ j : Fin 3, δ j) * (∏ j : Fin 3, E k j) := by
          dsimp [E']; rw [Finset.prod_mul_distrib]
      _ = p * p := by rw [hprodδ, hprodEk]
      _ = 1 := by
          rcases hp_sign with hp | hp <;> simp [hp]
  have hrow : ∀ k : Fin 4, ∃ r : Fin 4, ∀ j, E' k j = signs4 r j := by
    intro k
    obtain ⟨r, hr⟩ := sign_vec_eq_signs4 (fun j => E' k j)
      (fun j => hE'_sign k j) (hE'_prod k)
    exact ⟨r, hr⟩
  choose r hr using hrow
  have hrinj : Function.Injective r := by
    intro k l hkl
    apply sign_matrix_row_injective E hE_sq hE_colsum hE_colorth
    ext j
    have hk := hr k j
    have hl := hr l j
    rw [hkl] at hk
    have hδne : δ j ≠ 0 := by
      intro hzero
      have := hδsq j
      rw [hzero, zero_mul] at this
      norm_num at this
    have : δ j * E k j = δ j * E l j := by
      calc δ j * E k j = E' k j := rfl
        _ = signs4 (r k) j := hr k j
        _ = signs4 (r l) j := by rw [hkl]
        _ = E' l j := (hr l j).symm
        _ = δ j * E l j := rfl
    exact mul_left_cancel₀ hδne this
  have hr_bij : Function.Bijective r := Finite.injective_iff_bijective.mp hrinj
  let ρ : Equiv.Perm (Fin 4) := Equiv.ofBijective r hr_bij
  refine ⟨δ, ρ, hδsq, ?_⟩
  intro k j
  have hk := hr k j
  have hρ : ρ k = r k := rfl
  rw [hρ]
  have hEq : δ j * E k j = signs4 (r k) j := by
    calc δ j * E k j = E' k j := rfl
      _ = signs4 (r k) j := hk
  calc δ j * A k j
      = δ j * (root j * E k j) := by
          dsimp [E]
          field_simp [hroot_ne j]
      _ = root j * (δ j * E k j) := by ring
      _ = root j * signs4 (r k) j := by rw [hEq]
      _ = signs4 (r k) j * root j := by ring

private lemma signs4_sign (k : Fin 4) (j : Fin 3) : Sign (signs4 k j) := by
  have h := signs4_sq k j
  rw [sq_eq_one_iff] at h
  exact h

private lemma signs4_row_prod (k : Fin 4) : (∏ j : Fin 3, signs4 k j) = 1 := by
  fin_cases k <;> norm_num [signs4, Fin.prod_univ_three]

private lemma sign_vec_eq_neg_signs4 (ε : Fin 3 → ℝ)
    (hsign : ∀ j, ε j = 1 ∨ ε j = -1)
    (hprod : (∏ j : Fin 3, ε j) = -1) :
    ∃ k : Fin 4, ∀ j, ε j = -signs4 k j := by
  let ε' : Fin 3 → ℝ := fun j => -ε j
  have hsign' : ∀ j, ε' j = 1 ∨ ε' j = -1 := by
    intro j; rcases hsign j with h | h <;> simp [ε', h]
  have hprod' : (∏ j : Fin 3, ε' j) = 1 := by
    have h1 : ∀ j : Fin 3, ε' j = (-1) * ε j := fun j => by simp [ε']
    rw [Finset.prod_congr rfl (fun j _ => h1 j), Finset.prod_mul_distrib, Finset.prod_const]
    simp [hprod]
    norm_num
  obtain ⟨k, hk⟩ := sign_vec_eq_signs4 ε' hsign' hprod'
  refine ⟨k, fun j => ?_⟩
  have := hk j
  simp only [ε'] at this
  linarith

private lemma signedGroup_eq_range_pos (a : Fin 3 → ℝ) :
    signedGroup a 1 =
      Set.range (fun k : Fin 4 =>
        WithLp.toLp 2 (fun j : Fin 3 => signs4 k j * Real.sqrt (a j))) := by
  ext p
  constructor
  · rintro ⟨ε, hsign, hprod, hp⟩
    have hsign' : ∀ j, ε j = 1 ∨ ε j = -1 := hsign
    obtain ⟨k, hk⟩ := sign_vec_eq_signs4 ε hsign' hprod
    refine ⟨k, ?_⟩
    ext j
    simp only [WithLp.toLp, WithLp.ofLp_toLp]
    rw [hp j, hk j]
  · rintro ⟨k, rfl⟩
    refine ⟨fun j => signs4 k j, signs4_sign k, signs4_row_prod k, ?_⟩
    intro j
    rfl

private lemma signedGroup_eq_range_neg (a : Fin 3 → ℝ) :
    signedGroup a (-1) =
      Set.range (fun k : Fin 4 =>
        WithLp.toLp 2 (fun j : Fin 3 => -signs4 k j * Real.sqrt (a j))) := by
  ext p
  constructor
  · rintro ⟨ε, hsign, hprod, hp⟩
    have hsign' : ∀ j, ε j = 1 ∨ ε j = -1 := hsign
    obtain ⟨k, hk⟩ := sign_vec_eq_neg_signs4 ε hsign' hprod
    refine ⟨k, ?_⟩
    ext j
    simp only [WithLp.toLp, WithLp.ofLp_toLp]
    rw [hp j, hk j]
  · rintro ⟨k, rfl⟩
    refine ⟨fun j => -signs4 k j, ?_, ?_, ?_⟩
    · intro j
      rcases signs4_sign k j with h | h <;> simp [Sign, h]
    · have h1 : ∀ j : Fin 3, -signs4 k j = (-1) * signs4 k j := fun j => by ring
      rw [Finset.prod_congr rfl (fun j _ => h1 j), Finset.prod_mul_distrib, Finset.prod_const,
        signs4_row_prod k]
      norm_num
    · intro j
      rfl

private lemma inner_eq_sum_coord (x y : E) :
    ⟪x, y⟫ = ∑ a : Fin 3, x a * y a := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]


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



private lemma offdiag_moment_zero (Y : Points 8) (u v : Fin 3 → ℝ)
    (hdiag : ∀ a : Fin 3, (∑ i : Fin 8, Y i a * Y i a) = 4 * (u a + v a))
    (hframe : frameError Y = 16 * blockRadius u v) :
    ∀ a b : Fin 3, a ≠ b → (∑ i : Fin 8, Y i a * Y i b) = 0 := by
  let mom : Fin 3 → Fin 3 → ℝ := fun a b => ∑ i : Fin 8, Y i a * Y i b
  let E : Fin 3 → Fin 3 → ℝ := fun a b =>
    (mom a b - if a = b then (8 : ℝ) / 3 else 0) ^ 2
  have hframe' : (∑ a : Fin 3, ∑ b : Fin 3, E a b) = 16 * blockRadius u v := by
    simpa [E, mom, frameError] using hframe
  have hdiagSum : (∑ a : Fin 3, (mom a a - (8 : ℝ) / 3) ^ 2) =
      16 * blockRadius u v := by
    calc (∑ a : Fin 3, (mom a a - (8 : ℝ) / 3) ^ 2)
        = ∑ a : Fin 3, 16 * (u a + v a - 2 / 3) ^ 2 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          dsimp [mom]
          rw [hdiag a]
          ring
      _ = 16 * blockRadius u v := by
          dsimp [blockRadius]
          rw [Finset.mul_sum]
  have hsplit : (∑ a : Fin 3, ∑ b : Fin 3, E a b) =
      (∑ a : Fin 3, E a a) + ∑ a : Fin 3, ∑ b ∈ (Finset.univ : Finset (Fin 3)).erase a, E a b := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin 3)) (fun b => E a b) (Finset.mem_univ a)]
  have hdiagE : (∑ a : Fin 3, E a a) = 16 * blockRadius u v := by
    simpa [E] using hdiagSum
  have hoffsum : (∑ a : Fin 3, ∑ b ∈ (Finset.univ : Finset (Fin 3)).erase a, E a b) = 0 := by
    rw [hdiagE] at hsplit
    linarith [hframe', hsplit]
  have hoffE : ∀ a b : Fin 3, a ≠ b → E a b = (mom a b) ^ 2 := by
    intro a b hab
    dsimp [E]
    rw [if_neg hab]
    ring
  have hinner_nonneg : ∀ a ∈ (Finset.univ : Finset (Fin 3)),
      0 ≤ ∑ b ∈ (Finset.univ : Finset (Fin 3)).erase a, E a b := by
    intro a _
    refine Finset.sum_nonneg fun b _ => ?_
    dsimp [E]
    exact sq_nonneg _
  have hinner_zero : ∀ a : Fin 3,
      (∑ b ∈ (Finset.univ : Finset (Fin 3)).erase a, E a b) = 0 := by
    intro a
    exact (Finset.sum_eq_zero_iff_of_nonneg hinner_nonneg).mp hoffsum a (Finset.mem_univ a)
  intro a b hab
  have hbmem : b ∈ (Finset.univ : Finset (Fin 3)).erase a := by
    simp [Ne.symm hab]
  have hterm_nonneg : ∀ c ∈ (Finset.univ : Finset (Fin 3)).erase a, 0 ≤ E a c := by
    intro c _; dsimp [E]; exact sq_nonneg _
  have hEzero : E a b = 0 := by
    exact (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp (hinner_zero a) b hbmem
  rw [hoffE a b hab] at hEzero
  exact sq_eq_zero_iff.mp hEzero

private lemma sum_fin4_eq_sum_finset {I : Finset (Fin 8)} (e : Fin 4 ≃ I)
    {M : Type*} [AddCommMonoid M] (f : Fin 8 → M) :
    (∑ k : Fin 4, f (e k).1) = ∑ i ∈ I, f i := by
  calc (∑ k : Fin 4, f (e k).1) = ∑ x : I, f x.1 := Equiv.sum_comp e (fun x : I => f x.1)
    _ = ∑ i ∈ I, f i := Finset.sum_coe_sort I f

private lemma inner_le_of_ne {X : Points 8} {q : ℝ} (hMax : MaxLe X q)
    {i j : Fin 8} (hij : i ≠ j) : ⟪X i, X j⟫ ≤ q := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact hMax i j h
  · rw [real_inner_comm]
    exact hMax j i h

private lemma sqMin_pos_local : 0 < sqMin := by
  unfold sqMin
  positivity

private lemma separate_eq_of_sum_zero {X : Points 8} {I : Finset (Fin 8)}
    (hCent : Centered X) (hSumI : (∑ i ∈ I, X i) = 0) :
    (∑ i ∈ Iᶜ, X i) = 0 := by
  have htot : (∑ i ∈ I, X i) + (∑ i ∈ Iᶜ, X i) = 0 := by
    rw [Finset.sum_add_sum_compl]
    exact hCent
  simpa [hSumI] using htot

set_option maxHeartbeats 4000000 in
private theorem alignment_from_axes
    (X : Points 8) (q : ℝ) (u v : Fin 3 → ℝ)
    (hdom : blockDomain X q) (hAxes : blockAxes X u v)
    (hData : blockData u v q) (hSat : ∀ j, u j * v j = q ^ 2)
    (hRad : 8 * blockRadius u v = blockBound q)
    (hFrame : frameError X / 2 = blockBound q) (hq : 0 < q) :
    ∃ Q1 : O, Set.range (fun i : Fin 8 => Q1 (X i)) =
      signedGroup u 1 ∪ signedGroup v (-1) := by
  obtain ⟨hConf, hCent, hMax, hZero⟩ := hdom
  obtain ⟨hInj, hUnit⟩ := hConf
  obtain ⟨Q0, I, hI, hSumI, hSqL, hSqR, hCrossL⟩ := hAxes
  obtain ⟨hu_sum, hv_sum, hbounds, htri⟩ := hData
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
  have hSumJ : (∑ i ∈ J, X i) = 0 := separate_eq_of_sum_zero hCent hSumI
  have hu_nonneg : ∀ j, 0 ≤ u j := fun j => ((hbounds j).1).1
  have hv_nonneg : ∀ j, 0 ≤ v j := fun j => ((hbounds j).2.1).1
  have hu_pos : ∀ j, 0 < u j := by
    intro j
    have hle := hu_nonneg j
    have hne : u j ≠ 0 := by
      intro h0
      have hprod := hSat j
      rw [h0, zero_mul] at hprod
      have hq2 : 0 < q ^ 2 := by positivity
      linarith
    exact lt_of_le_of_ne hle (Ne.symm hne)
  have hv_pos : ∀ j, 0 < v j := by
    intro j
    have hle := hv_nonneg j
    have hne : v j ≠ 0 := by
      intro h0
      have hprod := hSat j
      rw [h0, mul_zero] at hprod
      have hq2 : 0 < q ^ 2 := by positivity
      linarith
    exact lt_of_le_of_ne hle (Ne.symm hne)
  let A0 : Fin 4 → Fin 3 → ℝ := fun k j => (Q0 (X (idxL k))) j
  let B0 : Fin 4 → Fin 3 → ℝ := fun l j => (Q0 (X (idxR l))) j
  have hA0_sq : ∀ k j, A0 k j ^ 2 = u j := by
    intro k j
    dsimp [A0]
    exact hSqL (idxL k) (eL k).2 j
  have hA0_colsum : ∀ j, (∑ k : Fin 4, A0 k j) = 0 := by
    intro j
    have hcoe : (∑ k : Fin 4, A0 k j) = (∑ k : Fin 4, Q0 (X (idxL k))) j := by
      dsimp [A0]
      rw [WithLp.ofLp_sum]
      simp [Finset.sum_apply]
    rw [hcoe, ← map_sum Q0 (fun k : Fin 4 => X (idxL k)) Finset.univ]
    have hsum : (∑ k : Fin 4, X (idxL k)) = ∑ i ∈ I, X i :=
      sum_fin4_eq_sum_finset eL X
    rw [hsum, hSumI]
    simp
  have hA0_colorth : ∀ j l, j ≠ l → (∑ k : Fin 4, A0 k j * A0 k l) = 0 := by
    intro j l hjl
    have hre : (∑ k : Fin 4, A0 k j * A0 k l) =
        ∑ i ∈ I, (Q0 (X i)) j * (Q0 (X i)) l := by
      dsimp [A0]
      exact sum_fin4_eq_sum_finset eL (fun i => (Q0 (X i)) j * (Q0 (X i)) l)
    rw [hre]
    exact hCrossL j l hjl
  obtain ⟨δ, ρ, hδsq, hAstd⟩ :=
    first_group_standard A0 u hu_pos hA0_sq hA0_colsum hA0_colorth
  let Q1 : O := Q0.trans (coordSignEquiv δ hδsq)
  let A1 : Fin 4 → Fin 3 → ℝ := fun k j => δ j * A0 k j
  let B1 : Fin 4 → Fin 3 → ℝ := fun l j => δ j * B0 l j
  have hQ1_coord : ∀ (x : E) (j : Fin 3), (Q1 x) j = δ j * (Q0 x) j := by
    intro x j
    dsimp [Q1]
    exact coordSignEquiv_apply δ hδsq (Q0 x) j
  have hA1_eq : ∀ k j, A1 k j = (Q1 (X (idxL k))) j := by
    intro k j; dsimp [A1, A0]; rw [hQ1_coord]
  have hB1_eq : ∀ l j, B1 l j = (Q1 (X (idxR l))) j := by
    intro l j; dsimp [B1, B0]; rw [hQ1_coord]
  have hA1_std : ∀ k j, A1 k j = signs4 (ρ k) j * Real.sqrt (u j) := hAstd
  -- frame diagonal and offdiagonal
  have hframeEq : frameError X = 16 * blockRadius u v := by linarith
  let Y : Points 8 := fun i => Q0 (X i)
  have hframeY : frameError Y = 16 * blockRadius u v := by
    dsimp [Y]
    rw [frameError_comp_orth X Q0 hUnit]
    exact hframeEq
  have hdiagY : ∀ a : Fin 3, (∑ i : Fin 8, Y i a * Y i a) = 4 * (u a + v a) := by
    intro a
    have hsplit : (∑ i : Fin 8, Y i a * Y i a) =
        (∑ i ∈ I, Y i a * Y i a) + (∑ i ∈ J, Y i a * Y i a) := by
      dsimp [J]
      rw [Finset.sum_add_sum_compl]
    rw [hsplit]
    have hL : (∑ i ∈ I, Y i a * Y i a) = 4 * u a := by
      have hre : (∑ i ∈ I, Y i a * Y i a) = ∑ k : Fin 4, A0 k a * A0 k a := by
        dsimp [Y, A0]
        exact (sum_fin4_eq_sum_finset eL (fun i => (Q0 (X i)) a * (Q0 (X i)) a)).symm
      rw [hre]
      have hsq : ∀ k : Fin 4, A0 k a * A0 k a = u a := by
        intro k; rw [← sq]; exact hA0_sq k a
      simp [hsq]
    have hR : (∑ i ∈ J, Y i a * Y i a) = 4 * v a := by
      dsimp [Y, J]
      simpa [sq] using hSqR a
    rw [hL, hR]
    ring
  have hoffY := offdiag_moment_zero Y u v hdiagY hframeY
  have hB1gram : ∀ j j', (∑ l : Fin 4, B1 l j * B1 l j') =
      if j = j' then 4 * v j else 0 := by
    intro j j'
    have hfactor : (∑ l : Fin 4, B1 l j * B1 l j') =
        δ j * δ j' * (∑ l : Fin 4, B0 l j * B0 l j') := by
      dsimp [B1]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [hfactor]
    by_cases hjj : j = j'
    · subst hjj
      have hsumB0 : (∑ l : Fin 4, B0 l j * B0 l j) = 4 * v j := by
        have hre : (∑ l : Fin 4, B0 l j * B0 l j) =
            ∑ i ∈ J, (Q0 (X i)) j * (Q0 (X i)) j := by
          dsimp [B0]
          exact sum_fin4_eq_sum_finset eR (fun i => (Q0 (X i)) j * (Q0 (X i)) j)
        rw [hre]
        dsimp [J]
        simpa [sq] using hSqR j
      rw [hsumB0, if_pos rfl]
      have hδsq' := hδsq j
      calc δ j * δ j * (4 * v j) = (δ j * δ j) * (4 * v j) := by ring
        _ = 4 * v j := by rw [hδsq', one_mul]
    · rw [if_neg hjj]
      have htotal : (∑ i : Fin 8, Y i j * Y i j') = 0 := hoffY j j' hjj
      have hsumI : (∑ i ∈ I, Y i j * Y i j') = 0 := by
        have hre : (∑ i ∈ I, Y i j * Y i j') = ∑ k : Fin 4, A0 k j * A0 k j' := by
          dsimp [Y, A0]
          exact (sum_fin4_eq_sum_finset eL (fun i => (Q0 (X i)) j * (Q0 (X i)) j')).symm
        rw [hre]
        exact hA0_colorth j j' hjj
      have hsumJ : (∑ i ∈ J, Y i j * Y i j') = 0 := by
        have hsplit : (∑ i : Fin 8, Y i j * Y i j') =
            (∑ i ∈ I, Y i j * Y i j') + (∑ i ∈ J, Y i j * Y i j') := by
          dsimp [J]
          rw [Finset.sum_add_sum_compl]
        linarith
      have hsumB0 : (∑ l : Fin 4, B0 l j * B0 l j') = 0 := by
        have hre : (∑ l : Fin 4, B0 l j * B0 l j') =
            ∑ i ∈ J, (Q0 (X i)) j * (Q0 (X i)) j' := by
          dsimp [B0]
          exact sum_fin4_eq_sum_finset eR (fun i => (Q0 (X i)) j * (Q0 (X i)) j')
        rw [hre]
        exact hsumJ
      rw [hsumB0, mul_zero]
  have hB1col : ∀ j, (∑ l : Fin 4, B1 l j) = 0 := by
    intro j
    have hfactor : (∑ l : Fin 4, B1 l j) = δ j * (∑ l : Fin 4, B0 l j) := by
      dsimp [B1]; rw [Finset.mul_sum]
    rw [hfactor]
    have hcol0 : (∑ l : Fin 4, B0 l j) = 0 := by
      have hcoe : (∑ l : Fin 4, B0 l j) = (∑ l : Fin 4, Q0 (X (idxR l))) j := by
        dsimp [B0]
        rw [WithLp.ofLp_sum]
        simp [Finset.sum_apply]
      rw [hcoe, ← map_sum Q0 (fun l : Fin 4 => X (idxR l)) Finset.univ]
      have hsum : (∑ l : Fin 4, X (idxR l)) = ∑ i ∈ J, X i :=
        sum_fin4_eq_sum_finset eR X
      rw [hsum, hSumJ]
      simp
    rw [hcol0, mul_zero]
  have hbound : ∀ k l, (∑ j : Fin 3, A1 k j * B1 l j) ≤ q := by
    intro k l
    have hδsq_sum : (∑ j : Fin 3, A1 k j * B1 l j) = ∑ j : Fin 3, A0 k j * B0 l j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [A1, B1]
      have := hδsq j
      calc δ j * A0 k j * (δ j * B0 l j) = (δ j * δ j) * (A0 k j * B0 l j) := by ring
        _ = A0 k j * B0 l j := by rw [this, one_mul]
    rw [hδsq_sum]
    have hinner : (∑ j : Fin 3, A0 k j * B0 l j) =
        ⟪X (idxL k), X (idxR l)⟫ := by
      dsimp [A0, B0]
      rw [← Q0.inner_map_map (X (idxL k)) (X (idxR l)), inner_eq_sum_coord]
    rw [hinner]
    have hmemL : idxL k ∈ I := (eL k).2
    have hmemR : idxR l ∈ J := (eR l).2
    have hnotI : idxR l ∉ I := by simpa [J] using hmemR
    have hne : idxL k ≠ idxR l := by
      intro h; exact hnotI (h ▸ hmemL)
    exact inner_le_of_ne hMax hne
  obtain ⟨π, hBform⟩ :=
    align_matrix A1 B1 u v q ρ hA1_std hB1gram hB1col hbound hu_pos hSat hq
  refine ⟨Q1, ?_⟩
  -- range equality
  have hptL : ∀ k : Fin 4, Q1 (X (idxL k)) =
      WithLp.toLp 2 (fun j : Fin 3 => signs4 (ρ k) j * Real.sqrt (u j)) := by
    intro k
    ext j
    rw [← hA1_eq k j]
    exact hA1_std k j
  have hptR : ∀ l : Fin 4, Q1 (X (idxR l)) =
      WithLp.toLp 2 (fun j : Fin 3 => -signs4 (ρ (π.symm l)) j * Real.sqrt (v j)) := by
    intro l
    ext j
    rw [← hB1_eq l j]
    exact hBform l j
  ext p
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i ∈ I
    · left
      obtain ⟨k, hk⟩ := eL.surjective ⟨i, hi⟩
      have hik : idxL k = i := congr_arg Subtype.val hk
      rw [← hik, signedGroup_eq_range_pos u]
      exact ⟨ρ k, (hptL k).symm⟩
    · right
      have hiJ : i ∈ J := by simpa [J] using hi
      obtain ⟨l, hl⟩ := eR.surjective ⟨i, hiJ⟩
      have hil : idxR l = i := congr_arg Subtype.val hl
      rw [← hil, signedGroup_eq_range_neg v]
      exact ⟨ρ (π.symm l), (hptR l).symm⟩
  · rintro (hp | hp)
    · rw [signedGroup_eq_range_pos u] at hp
      obtain ⟨k0, hk0⟩ := hp
      refine ⟨idxL (ρ.symm k0), ?_⟩
      have hk := hptL (ρ.symm k0)
      rw [Equiv.apply_symm_apply] at hk
      exact hk.trans hk0
    · rw [signedGroup_eq_range_neg v] at hp
      obtain ⟨k0, hk0⟩ := hp
      refine ⟨idxR (π (ρ.symm k0)), ?_⟩
      have hk := hptR (π (ρ.symm k0))
      have harg : ρ (π.symm (π (ρ.symm k0))) = k0 := by
        rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
      rw [harg] at hk
      exact hk.trans hk0

end M355Matrix

namespace Sphere.Proofs

open Sphere Sphere.Tasks

namespace M355Scalar

private lemma jointQ_pos : 0 < jointQ := by
  unfold jointQ
  have h17 : 3 < Real.sqrt 17 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

private lemma jointQ_lt_third : jointQ < 1 / 3 := by
  unfold jointQ
  have h17 : Real.sqrt 17 < 13 / 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

private lemma sqMin_pos : 0 < sqMin := by
  unfold sqMin
  positivity

private lemma sqMin_lt_jointQ : sqMin < jointQ := by
  unfold sqMin jointQ
  have hs2 : 7 / 5 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hs17 : 408 / 100 < Real.sqrt 17 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

private lemma jointQ_poly : 2 * jointQ ^ 2 + 3 * jointQ - 1 = 0 := by
  unfold jointQ
  have hsq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  nlinarith [show (4 * ((Real.sqrt 17 - 3) / 4) + 3) ^ 2 = Real.sqrt 17 ^ 2 by ring]

private lemma boundD_eq_boundZ_jointQ : boundD jointQ = boundZ jointQ := by
  have hjpos : 0 < jointQ := jointQ_pos
  have hden : (1 + jointQ) ^ 2 * (1 + 2 * jointQ) ≠ 0 := by positivity
  have hfac : boundD jointQ - boundZ jointQ =
      -4 * jointQ ^ 2 * (3 * jointQ + 1) ^ 3 * (2 * jointQ ^ 2 + 3 * jointQ - 1) /
        ((jointQ + 1) ^ 2 * (2 * jointQ + 1)) := by
    dsimp [boundD, boundZ]
    field_simp [hden]
    ring
  have hzero : boundD jointQ - boundZ jointQ = 0 := by rw [hfac, jointQ_poly]; ring
  linarith

private lemma blockRadius_formula (u v : Fin 3 → ℝ) (q : ℝ)
    (hu : ∑ i : Fin 3, u i = 1) (hv : ∑ i : Fin 3, v i = 1)
    (hprod : ∀ i : Fin 3, u i * v i = q ^ 2) (hq : q ≠ 0) :
    blockRadius u v = 2 / 3 + 6 * q ^ 2 - 2 * (u 0 * u 1 * u 2) / q ^ 2
      - 2 * q ^ 4 / (u 0 * u 1 * u 2) := by
  have hq2 : q ^ 2 ≠ 0 := by positivity
  have hu0 : u 0 ≠ 0 := by
    intro h; have := hprod 0; rw [h, zero_mul] at this; exact hq2 this.symm
  have hu1 : u 1 ≠ 0 := by
    intro h; have := hprod 1; rw [h, zero_mul] at this; exact hq2 this.symm
  have hu2 : u 2 ≠ 0 := by
    intro h; have := hprod 2; rw [h, zero_mul] at this; exact hq2 this.symm
  have hv0 : v 0 = q ^ 2 / u 0 := by
    rw [eq_div_iff hu0]; simpa [mul_comm] using hprod 0
  have hv1 : v 1 = q ^ 2 / u 1 := by
    rw [eq_div_iff hu1]; simpa [mul_comm] using hprod 1
  have hv2 : v 2 = q ^ 2 / u 2 := by
    rw [eq_div_iff hu2]; simpa [mul_comm] using hprod 2
  have hsumv : q ^ 2 / u 0 + q ^ 2 / u 1 + q ^ 2 / u 2 = 1 := by
    rw [← hv0, ← hv1, ← hv2, ← Fin.sum_univ_three]; exact hv
  have he2 : u 0 * u 1 + u 0 * u 2 + u 1 * u 2 = u 0 * u 1 * u 2 / q ^ 2 := by
    field_simp [hu0, hu1, hu2, hq2] at hsumv ⊢
    nlinarith [hsumv]
  have hu' : u 0 + u 1 + u 2 = 1 := by simpa [Fin.sum_univ_three] using hu
  let P := u 0 * u 1 * u 2
  have hP : P ≠ 0 := by
    dsimp [P]; exact mul_ne_zero (mul_ne_zero hu0 hu1) hu2
  have hsqsum : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 - 2 * (u 0 * u 1 + u 0 * u 2 + u 1 * u 2) := by
    nlinarith [show (u 0 + u 1 + u 2) ^ 2 = 1 by rw [hu']; ring]
  have hrecipsum : 1 / u 0 + 1 / u 1 + 1 / u 2 =
      (u 0 * u 1 + u 0 * u 2 + u 1 * u 2) / P := by
    dsimp [P]; field_simp [hu0, hu1, hu2]; ring
  have hrecipsq : (1 / u 0) ^ 2 + (1 / u 1) ^ 2 + (1 / u 2) ^ 2 =
      (1 / u 0 + 1 / u 1 + 1 / u 2) ^ 2 - 2 * ((u 0 + u 1 + u 2) / P) := by
    dsimp [P]; field_simp [hu0, hu1, hu2]; ring
  have hexpand :
      (u 0 + q ^ 2 / u 0 - 2 / 3) ^ 2 +
        (u 1 + q ^ 2 / u 1 - 2 / 3) ^ 2 +
        (u 2 + q ^ 2 / u 2 - 2 / 3) ^ 2 =
      (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) +
        q ^ 4 * ((1 / u 0) ^ 2 + (1 / u 1) ^ 2 + (1 / u 2) ^ 2) +
        6 * q ^ 2 - (4 / 3) * (u 0 + u 1 + u 2) -
        (4 * q ^ 2 / 3) * (1 / u 0 + 1 / u 1 + 1 / u 2) + 4 / 3 := by
    field_simp [hu0, hu1, hu2]; ring
  dsimp [blockRadius]
  rw [Fin.sum_univ_three, hv0, hv1, hv2, hexpand, hsqsum, hrecipsq, hu', hrecipsum, he2]
  field_simp [hP, hq2]
  ring

private lemma radius_poly (u v : Fin 3 → ℝ) (q B : ℝ)
    (hu : ∑ i : Fin 3, u i = 1) (hv : ∑ i : Fin 3, v i = 1)
    (hprod : ∀ i : Fin 3, u i * v i = q ^ 2) (hq : q ≠ 0)
    (hR : 8 * blockRadius u v = B) :
    (u 0 * u 1 * u 2) ^ 2
      - (1 / 3 + 3 * q ^ 2 - B / 16) * q ^ 2 * (u 0 * u 1 * u 2)
      + q ^ 6 = 0 := by
  have hq2 : q ^ 2 ≠ 0 := by positivity
  have hu0 : u 0 ≠ 0 := by
    intro h; have := hprod 0; rw [h, zero_mul] at this; exact hq2 this.symm
  have hu1 : u 1 ≠ 0 := by
    intro h; have := hprod 1; rw [h, zero_mul] at this; exact hq2 this.symm
  have hu2 : u 2 ≠ 0 := by
    intro h; have := hprod 2; rw [h, zero_mul] at this; exact hq2 this.symm
  have hP : u 0 * u 1 * u 2 ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero hu0 hu1) hu2
  have hRf := blockRadius_formula u v q hu hv hprod hq
  rw [hRf] at hR
  field_simp [hq2, hP] at hR
  field_simp [hq2, hP]
  nlinarith [hR]

private lemma PD_sum_eq (q : ℝ) (hq : q ≠ 0) (hq1 : 1 + q ≠ 0) (hq2 : 1 + 2 * q ≠ 0) :
    ((1 + q) ^ 2 * q ^ 2 / (4 * (1 + 2 * q))) +
        q ^ 6 / ((1 + q) ^ 2 * q ^ 2 / (4 * (1 + 2 * q))) =
      (1 / 3 + 3 * q ^ 2 - boundD q / 16) * q ^ 2 := by
  dsimp [boundD]
  have hq2' : 1 + q * 2 ≠ 0 := by simpa [mul_comm] using hq2
  field_simp [hq, hq1, hq2, hq2']
  ring

private lemma PD_algebra (q : ℝ) (hq : q ≠ 0) (_hq1 : 1 + q ≠ 0) (hq2 : 1 + 2 * q ≠ 0) :
    let a0 : ℝ := (1 + q) / 2
    let PD : ℝ := (1 + q) ^ 2 * q ^ 2 / (4 * (1 + 2 * q))
    a0 ^ 3 - a0 ^ 2 + (PD / q ^ 2) * a0 - PD = 0 := by
  intro a0 PD
  dsimp [a0, PD]
  have hq2' : 1 + q * 2 ≠ 0 := by simpa [mul_comm] using hq2
  field_simp [hq, _hq1, hq2, hq2']
  ring

private lemma PD_le_root (f : Fin 3 → ℝ) (q : ℝ) (hsum : ∑ i : Fin 3, f i = 1)
    (he2 : q ^ 2 * (f 0 * f 1 + f 0 * f 2 + f 1 * f 2) = f 0 * f 1 * f 2)
    (hq : q ≠ 0) (hq1 : 1 + q ≠ 0) (hq2 : 1 + 2 * q ≠ 0)
    (hP : f 0 * f 1 * f 2 = (1 + q) ^ 2 * q ^ 2 / (4 * (1 + 2 * q))) :
    ∃ i : Fin 3, f i = (1 + q) / 2 := by
  let a0 : ℝ := (1 + q) / 2
  let PD : ℝ := (1 + q) ^ 2 * q ^ 2 / (4 * (1 + 2 * q))
  have hfsum : f 0 + f 1 + f 2 = 1 := by simpa [Fin.sum_univ_three] using hsum
  have hprod0 : (a0 - f 0) * (a0 - f 1) * (a0 - f 2) = 0 := by
    have hP' : f 0 * f 1 * f 2 = PD := hP
    have hexp : (a0 - f 0) * (a0 - f 1) * (a0 - f 2) =
        a0 ^ 3 - a0 ^ 2 * (f 0 + f 1 + f 2) +
          a0 * (f 0 * f 1 + f 0 * f 2 + f 1 * f 2) - f 0 * f 1 * f 2 := by ring
    rw [hexp, hfsum, mul_one, hP']
    have he2eq : q ^ 2 * (f 0 * f 1 + f 0 * f 2 + f 1 * f 2) = PD := by rw [he2, hP]
    have he2' : f 0 * f 1 + f 0 * f 2 + f 1 * f 2 = PD / q ^ 2 := by
      field_simp [hq] at he2eq ⊢
      exact he2eq
    rw [he2']
    dsimp [a0, PD]
    simpa [mul_comm] using PD_algebra q hq hq1 hq2
  rcases mul_eq_zero.mp hprod0 with h | h
  · rcases mul_eq_zero.mp h with h0 | h1
    · exact ⟨0, (sub_eq_zero.mp h0).symm⟩
    · exact ⟨1, (sub_eq_zero.mp h1).symm⟩
  · exact ⟨2, (sub_eq_zero.mp h).symm⟩

private lemma fin3_perm_of_root (f : Fin 3 → ℝ) (i : Fin 3) (q : ℝ)
    (hsum : ∑ j : Fin 3, f j = 1) (hfi : f i = (1 + q) / 2) :
    ∃ σ : Equiv.Perm (Fin 3),
      f (σ 0) = (1 + q) / 2 ∧
      f (σ 1) + f (σ 2) = 1 - (1 + q) / 2 ∧
      f (σ 2) ≤ f (σ 1) := by
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 i
  have hτ0 : τ 0 = i := Equiv.swap_apply_left _ _
  have hfs : f 0 + f 1 + f 2 = 1 := by simpa [Fin.sum_univ_three] using hsum
  have hτsum_all : f (τ 0) + f (τ 1) + f (τ 2) = 1 := by
    have h := Equiv.sum_comp τ (fun j : Fin 3 => f j)
    simpa [Fin.sum_univ_three, hfs] using h
  have hτsum : f (τ 1) + f (τ 2) = 1 - (1 + q) / 2 := by
    rw [hτ0, hfi] at hτsum_all
    linarith
  by_cases hle : f (τ 2) ≤ f (τ 1)
  · refine ⟨τ, ?_, hτsum, hle⟩
    rw [hτ0, hfi]
  · have hlt : f (τ 1) < f (τ 2) := lt_of_not_ge hle
    let σ : Equiv.Perm (Fin 3) := τ * Equiv.swap 1 2
    have hσ0 : σ 0 = τ 0 := by
      rw [Equiv.Perm.mul_apply]
      rfl
    have hσ1 : σ 1 = τ 2 := by
      rw [Equiv.Perm.mul_apply]
      rfl
    have hσ2 : σ 2 = τ 1 := by
      rw [Equiv.Perm.mul_apply]
      rfl
    refine ⟨σ, ?_, ?_, ?_⟩
    · rw [hσ0, hτ0, hfi]
    · rw [hσ1, hσ2]
      linarith [hτsum]
    · rw [hσ2, hσ1]
      exact hlt.le

private lemma D_extract (f : Fin 3 → ℝ) (q : ℝ)
    (hsum : ∑ i : Fin 3, f i = 1)
    (he2 : q ^ 2 * (f 0 * f 1 + f 0 * f 2 + f 1 * f 2) = f 0 * f 1 * f 2)
    (hq : q ≠ 0) (hq1 : 1 + q ≠ 0) (hq2 : 1 + 2 * q ≠ 0)
    (hP : f 0 * f 1 * f 2 = (1 + q) ^ 2 * q ^ 2 / (4 * (1 + 2 * q))) :
    ∃ σ : Equiv.Perm (Fin 3),
      f (σ 0) = (1 + q) / 2 ∧
      f (σ 1) + f (σ 2) = 1 - (1 + q) / 2 ∧
      f (σ 2) ≤ f (σ 1) ∧
      f (σ 1) * f (σ 2) = (1 + q) * q ^ 2 / (2 * (1 + 2 * q)) := by
  obtain ⟨i, hi⟩ := PD_le_root f q hsum he2 hq hq1 hq2 hP
  obtain ⟨σ, h0, hsum12, hle⟩ := fin3_perm_of_root f i q hsum hi
  refine ⟨σ, h0, hsum12, hle, ?_⟩
  have hprod_perm : f (σ 0) * f (σ 1) * f (σ 2) = f 0 * f 1 * f 2 := by
    have h := Equiv.prod_comp σ (fun j : Fin 3 => f j)
    simpa [Fin.prod_univ_three] using h
  have hprod01 : f (σ 0) * (f (σ 1) * f (σ 2)) =
      (1 + q) ^ 2 * q ^ 2 / (4 * (1 + 2 * q)) := by
    rw [← mul_assoc, hprod_perm, hP]
  have hf0 : f (σ 0) = (1 + q) / 2 := h0
  have hf0ne : f (σ 0) ≠ 0 := by
    rw [hf0]
    exact div_ne_zero hq1 (by norm_num)
  apply mul_left_cancel₀ hf0ne
  rw [hprod01, hf0]
  have hq2' : 1 + q * 2 ≠ 0 := by simpa [mul_comm] using hq2
  field_simp [hq1, hq2, hq2']
  ring

private lemma Z_exists (q : ℝ) (hlo : jointQ ≤ q) (hhi : q < 1 / 3) :
    ∃ a b : ℝ, b ≤ a ∧ 0 < b ∧ a * b = q ∧ a ^ 2 + b ^ 2 = 1 - 3 * q ^ 2 := by
  have hq0 : 0 < q := lt_of_lt_of_le jointQ_pos hlo
  have hd_nn : 0 ≤ 1 - 3 * q ^ 2 - 2 * q := by
    have hfac : 1 - 3 * q ^ 2 - 2 * q = (1 - 3 * q) * (1 + q) := by ring
    rw [hfac]
    exact mul_nonneg (by linarith) (by linarith)
  have hs_pos : 0 < 1 - 3 * q ^ 2 + 2 * q := by
    have hp : 0 < q * (1 - 3 * q) := mul_pos hq0 (by linarith)
    nlinarith [hp]
  let s := Real.sqrt (1 - 3 * q ^ 2 + 2 * q)
  let d := Real.sqrt (1 - 3 * q ^ 2 - 2 * q)
  have hs_sq : s ^ 2 = 1 - 3 * q ^ 2 + 2 * q := Real.sq_sqrt hs_pos.le
  have hd_sq : d ^ 2 = 1 - 3 * q ^ 2 - 2 * q := Real.sq_sqrt hd_nn
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hd_nn' : 0 ≤ d := Real.sqrt_nonneg _
  have hd_lt_s : d < s := by
    have hsq : d ^ 2 < s ^ 2 := by rw [hs_sq, hd_sq]; linarith
    nlinarith [sq_nonneg (s - d), hs_nn, hd_nn']
  let a := (s + d) / 2
  let b := (s - d) / 2
  refine ⟨a, b, ?_, ?_, ?_, ?_⟩
  · dsimp [a, b]; linarith
  · dsimp [a, b]; linarith
  · dsimp [a, b]; nlinarith [hs_sq, hd_sq]
  · dsimp [a, b]; nlinarith [hs_sq, hd_sq]

private lemma Z_sum_eq (a b q : ℝ) (hmul : a * b = q)
    (hsq : a ^ 2 + b ^ 2 = 1 - 3 * q ^ 2) :
    a ^ 2 * ((1 - a ^ 2) / 2) ^ 2 + b ^ 2 * ((1 - b ^ 2) / 2) ^ 2 =
      (1 / 3 + 3 * q ^ 2 - boundZ q / 16) * q ^ 2 := by
  dsimp [boundZ]
  have hq2 : a ^ 2 * b ^ 2 = q ^ 2 := by rw [← mul_pow, hmul]
  have hmain : a ^ 2 * ((1 - a ^ 2) / 2) ^ 2 + b ^ 2 * ((1 - b ^ 2) / 2) ^ 2 =
      ((a ^ 2 + b ^ 2) - 2 * (a ^ 2 + b ^ 2) ^ 2 + 4 * (a ^ 2 * b ^ 2) +
        (a ^ 2 + b ^ 2) ^ 3 - 3 * (a ^ 2 + b ^ 2) * (a ^ 2 * b ^ 2)) / 4 := by ring
  rw [hmain, hsq, hq2]
  ring

private lemma Z_prod_eq (a b q : ℝ) (hmul : a * b = q)
    (hsq : a ^ 2 + b ^ 2 = 1 - 3 * q ^ 2) :
    (a ^ 2 * ((1 - a ^ 2) / 2) ^ 2) * (b ^ 2 * ((1 - b ^ 2) / 2) ^ 2) = q ^ 6 := by
  have hq2 : q ^ 2 = a ^ 2 * b ^ 2 := by rw [← hmul]; ring
  have hprod : (1 - a ^ 2) * (1 - b ^ 2) = 4 * q ^ 2 := by nlinarith [hsq, hq2]
  have hid : (a ^ 2 * ((1 - a ^ 2) / 2) ^ 2) * (b ^ 2 * ((1 - b ^ 2) / 2) ^ 2) =
      (a ^ 2 * b ^ 2) * ((1 - a ^ 2) * (1 - b ^ 2)) ^ 2 / 16 := by ring
  rw [hid, hprod, hq2]
  have hq6 : q ^ 6 = (a ^ 2 * b ^ 2) ^ 3 := by rw [← hq2]; ring
  rw [hq6]
  ring

private lemma Z_poly_eval (a b q : ℝ) (hmul : a * b = q) (hq : q ≠ 0)
    (hsq : a ^ 2 + b ^ 2 = 1 - 3 * q ^ 2) :
    let A := a ^ 2
    let PZa := a ^ 2 * ((1 - a ^ 2) / 2) ^ 2
    A ^ 3 - A ^ 2 + (PZa / q ^ 2) * A - PZa = 0 := by
  intro A PZa
  have ha : a ≠ 0 := by
    intro h; apply hq; rw [← hmul, h, zero_mul]
  have hb : b ≠ 0 := by
    intro h; apply hq; rw [← hmul, h, mul_zero]
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  have hq2 : q ^ 2 = a ^ 2 * b ^ 2 := by rw [← hmul]; ring
  have hrel : a ^ 2 + b ^ 2 + 3 * a ^ 2 * b ^ 2 - 1 = 0 := by nlinarith [hsq, hq2]
  have hfac : A ^ 3 - A ^ 2 + (PZa / q ^ 2) * A - PZa =
      A * (A - 1) * (a ^ 2 + b ^ 2 + 3 * a ^ 2 * b ^ 2 - 1) / (4 * b ^ 2) := by
    dsimp [A, PZa]
    rw [hq2]
    field_simp [ha2, hb2]
    ring
  rw [hfac, hrel]
  ring

private lemma Z_extract (f : Fin 3 → ℝ) (a b q : ℝ) (hmul : a * b = q) (hq : q ≠ 0)
    (hsq : a ^ 2 + b ^ 2 = 1 - 3 * q ^ 2)
    (hsum : ∑ i : Fin 3, f i = 1)
    (he2 : q ^ 2 * (f 0 * f 1 + f 0 * f 2 + f 1 * f 2) = f 0 * f 1 * f 2)
    (hP : f 0 * f 1 * f 2 = a ^ 2 * ((1 - a ^ 2) / 2) ^ 2) :
    ∃ σ : Equiv.Perm (Fin 3),
      f (σ 0) = (1 - a ^ 2) / 2 ∧
      f (σ 1) = (1 - a ^ 2) / 2 ∧
      f (σ 2) = a ^ 2 := by
  let A : ℝ := a ^ 2
  let c : ℝ := (1 - a ^ 2) / 2
  let PZa : ℝ := a ^ 2 * ((1 - a ^ 2) / 2) ^ 2
  have ha : a ≠ 0 := by
    intro h; apply hq; rw [← hmul, h, zero_mul]
  have hAne : A ≠ 0 := pow_ne_zero 2 ha
  have hfsum : f 0 + f 1 + f 2 = 1 := by simpa [Fin.sum_univ_three] using hsum
  have hprod0 : (A - f 0) * (A - f 1) * (A - f 2) = 0 := by
    have hexp : (A - f 0) * (A - f 1) * (A - f 2) =
        A ^ 3 - A ^ 2 * (f 0 + f 1 + f 2) +
          A * (f 0 * f 1 + f 0 * f 2 + f 1 * f 2) - f 0 * f 1 * f 2 := by ring
    have hP' : f 0 * f 1 * f 2 = PZa := hP
    have he2eq : q ^ 2 * (f 0 * f 1 + f 0 * f 2 + f 1 * f 2) = PZa := by rw [he2, hP]
    have he2' : f 0 * f 1 + f 0 * f 2 + f 1 * f 2 = PZa / q ^ 2 := by
      field_simp [hq] at he2eq ⊢
      exact he2eq
    rw [hexp, hfsum, mul_one, hP', he2']
    dsimp [A, PZa]
    simpa [mul_comm, mul_left_comm, mul_assoc] using Z_poly_eval a b q hmul hq hsq
  have hroot : ∃ i : Fin 3, f i = A := by
    rcases mul_eq_zero.mp hprod0 with h | h
    · rcases mul_eq_zero.mp h with h0 | h1
      · exact ⟨0, (sub_eq_zero.mp h0).symm⟩
      · exact ⟨1, (sub_eq_zero.mp h1).symm⟩
    · exact ⟨2, (sub_eq_zero.mp h).symm⟩
  obtain ⟨i, hi⟩ := hroot
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 2 i
  have hτ2 : τ 2 = i := Equiv.swap_apply_left _ _
  have hsum_all : f (τ 0) + f (τ 1) + f (τ 2) = 1 := by
    have h := Equiv.sum_comp τ (fun j : Fin 3 => f j)
    simpa [Fin.sum_univ_three, hfsum] using h
  have hprod_all : f (τ 0) * f (τ 1) * f (τ 2) = PZa := by
    have h := Equiv.prod_comp τ (fun j : Fin 3 => f j)
    have h' : f (τ 0) * f (τ 1) * f (τ 2) = f 0 * f 1 * f 2 := by
      simpa [Fin.prod_univ_three] using h
    rw [h', hP]
  rw [hτ2, hi] at hsum_all hprod_all
  have hxy_sum : f (τ 0) + f (τ 1) = 2 * c := by
    dsimp [c]; linarith
  have hxy_prod : f (τ 0) * f (τ 1) = c ^ 2 := by
    have h2 : PZa = c ^ 2 * A := by dsimp [PZa, c, A]; ring
    rw [h2] at hprod_all
    exact mul_right_cancel₀ hAne hprod_all
  have heq_sq : (f (τ 0) - f (τ 1)) ^ 2 = 0 := by
    nlinarith [hxy_sum, hxy_prod]
  have heq : f (τ 0) = f (τ 1) := sub_eq_zero.mp (sq_eq_zero_iff.mp heq_sq)
  have hval : f (τ 0) = c := by nlinarith [hxy_sum, heq]
  have hval1 : f (τ 1) = c := by rw [← heq, hval]
  refine ⟨τ, ?_, ?_, ?_⟩
  · rw [hval]
  · rw [hval1]
  · rw [hτ2, hi]


private lemma e2_relations (u v : Fin 3 → ℝ) (q : ℝ)
    (hu : ∑ i : Fin 3, u i = 1) (hv : ∑ i : Fin 3, v i = 1)
    (hprod : ∀ i : Fin 3, u i * v i = q ^ 2) (hq : q ≠ 0) :
    q ^ 2 * (u 0 * u 1 + u 0 * u 2 + u 1 * u 2) = u 0 * u 1 * u 2 ∧
    q ^ 2 * (v 0 * v 1 + v 0 * v 2 + v 1 * v 2) = v 0 * v 1 * v 2 ∧
    v 0 * v 1 * v 2 = q ^ 6 / (u 0 * u 1 * u 2) := by
  have hq2 : q ^ 2 ≠ 0 := by positivity
  have hu0 : u 0 ≠ 0 := by intro h; have := hprod 0; rw [h, zero_mul] at this; exact hq2 this.symm
  have hu1 : u 1 ≠ 0 := by intro h; have := hprod 1; rw [h, zero_mul] at this; exact hq2 this.symm
  have hu2 : u 2 ≠ 0 := by intro h; have := hprod 2; rw [h, zero_mul] at this; exact hq2 this.symm
  have hv0 : v 0 ≠ 0 := by intro h; have := hprod 0; rw [h, mul_zero] at this; exact hq2 this.symm
  have hv1 : v 1 ≠ 0 := by intro h; have := hprod 1; rw [h, mul_zero] at this; exact hq2 this.symm
  have hv2 : v 2 ≠ 0 := by intro h; have := hprod 2; rw [h, mul_zero] at this; exact hq2 this.symm
  have hfu : q ^ 2 / u 0 + q ^ 2 / u 1 + q ^ 2 / u 2 = 1 := by
    have hv' : v 0 + v 1 + v 2 = 1 := by simpa [Fin.sum_univ_three] using hv
    have hv0' : v 0 = q ^ 2 / u 0 := by rw [eq_div_iff hu0]; simpa [mul_comm] using hprod 0
    have hv1' : v 1 = q ^ 2 / u 1 := by rw [eq_div_iff hu1]; simpa [mul_comm] using hprod 1
    have hv2' : v 2 = q ^ 2 / u 2 := by rw [eq_div_iff hu2]; simpa [mul_comm] using hprod 2
    simpa [hv0', hv1', hv2'] using hv'
  have hfv : q ^ 2 / v 0 + q ^ 2 / v 1 + q ^ 2 / v 2 = 1 := by
    have hu' : u 0 + u 1 + u 2 = 1 := by simpa [Fin.sum_univ_three] using hu
    have hu0' : u 0 = q ^ 2 / v 0 := by rw [eq_div_iff hv0]; simpa [mul_comm] using hprod 0
    have hu1' : u 1 = q ^ 2 / v 1 := by rw [eq_div_iff hv1]; simpa [mul_comm] using hprod 1
    have hu2' : u 2 = q ^ 2 / v 2 := by rw [eq_div_iff hv2]; simpa [mul_comm] using hprod 2
    simpa [hu0', hu1', hu2'] using hu'
  have he2u : q ^ 2 * (u 0 * u 1 + u 0 * u 2 + u 1 * u 2) = u 0 * u 1 * u 2 := by
    field_simp [hu0, hu1, hu2, hq2] at hfu ⊢
    nlinarith [hfu]
  have he2v : q ^ 2 * (v 0 * v 1 + v 0 * v 2 + v 1 * v 2) = v 0 * v 1 * v 2 := by
    field_simp [hv0, hv1, hv2, hq2] at hfv ⊢
    nlinarith [hfv]
  have hPv : v 0 * v 1 * v 2 = q ^ 6 / (u 0 * u 1 * u 2) := by
    have hv0' : v 0 = q ^ 2 / u 0 := by rw [eq_div_iff hu0]; simpa [mul_comm] using hprod 0
    have hv1' : v 1 = q ^ 2 / u 1 := by rw [eq_div_iff hu1]; simpa [mul_comm] using hprod 1
    have hv2' : v 2 = q ^ 2 / u 2 := by rw [eq_div_iff hu2]; simpa [mul_comm] using hprod 2
    rw [hv0', hv1', hv2']
    field_simp [hu0, hu1, hu2]
  exact ⟨he2u, he2v, hPv⟩

private lemma D_root_cases (u v : Fin 3 → ℝ) (q : ℝ)
    (hu : ∑ i : Fin 3, u i = 1) (hv : ∑ i : Fin 3, v i = 1)
    (hprod : ∀ i : Fin 3, u i * v i = q ^ 2) (hq : q ≠ 0)
    (hq1 : 1 + q ≠ 0) (hq2 : 1 + 2 * q ≠ 0)
    (hR : 8 * blockRadius u v = boundD q) :
    u 0 * u 1 * u 2 = (1 + q) ^ 2 * q ^ 2 / (4 * (1 + 2 * q)) ∨
    v 0 * v 1 * v 2 = (1 + q) ^ 2 * q ^ 2 / (4 * (1 + 2 * q)) := by
  let Pu := u 0 * u 1 * u 2
  let Pv := v 0 * v 1 * v 2
  let PD := (1 + q) ^ 2 * q ^ 2 / (4 * (1 + 2 * q))
  have hpoly := radius_poly u v q (boundD q) hu hv hprod hq hR
  have hrel := e2_relations u v q hu hv hprod hq
  have hPDsum := PD_sum_eq q hq hq1 hq2
  have hPDne : PD ≠ 0 := by
    dsimp [PD]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 hq1) (pow_ne_zero 2 hq))
      (mul_ne_zero (by norm_num) hq2)
  have hfac : (Pu - PD) * (Pu - q ^ 6 / PD) = 0 := by
    have hprodPD : PD * (q ^ 6 / PD) = q ^ 6 := by field_simp [hPDne]
    calc (Pu - PD) * (Pu - q ^ 6 / PD)
        = Pu ^ 2 - (PD + q ^ 6 / PD) * Pu + PD * (q ^ 6 / PD) := by ring
      _ = Pu ^ 2 - (1 / 3 + 3 * q ^ 2 - boundD q / 16) * q ^ 2 * Pu + q ^ 6 := by
          rw [hPDsum, hprodPD]
      _ = 0 := hpoly
  rcases mul_eq_zero.mp hfac with h | h
  · left; exact sub_eq_zero.mp h
  · right
    have hPu : Pu = q ^ 6 / PD := sub_eq_zero.mp h
    have hPv : Pv = q ^ 6 / Pu := hrel.2.2
    change Pv = PD
    rw [hPv, hPu]
    field_simp [hPDne]

private lemma Z_root_cases (u v : Fin 3 → ℝ) (q a b : ℝ)
    (hu : ∑ i : Fin 3, u i = 1) (hv : ∑ i : Fin 3, v i = 1)
    (hprod : ∀ i : Fin 3, u i * v i = q ^ 2) (hq : q ≠ 0)
    (hmul : a * b = q) (hsq : a ^ 2 + b ^ 2 = 1 - 3 * q ^ 2)
    (hR : 8 * blockRadius u v = boundZ q) :
    u 0 * u 1 * u 2 = a ^ 2 * ((1 - a ^ 2) / 2) ^ 2 ∨
    v 0 * v 1 * v 2 = a ^ 2 * ((1 - a ^ 2) / 2) ^ 2 := by
  let Pu := u 0 * u 1 * u 2
  let Pv := v 0 * v 1 * v 2
  let PZa := a ^ 2 * ((1 - a ^ 2) / 2) ^ 2
  let PZb := b ^ 2 * ((1 - b ^ 2) / 2) ^ 2
  have hpoly := radius_poly u v q (boundZ q) hu hv hprod hq hR
  have hrel := e2_relations u v q hu hv hprod hq
  have hsumZ := Z_sum_eq a b q hmul hsq
  have hprodZ := Z_prod_eq a b q hmul hsq
  have hPZane : PZa ≠ 0 := by
    intro h
    have := hprodZ
    rw [show a ^ 2 * ((1 - a ^ 2) / 2) ^ 2 = PZa from rfl, h, zero_mul] at this
    exact pow_ne_zero 6 hq this.symm
  have hfac : (Pu - PZa) * (Pu - PZb) = 0 := by
    calc (Pu - PZa) * (Pu - PZb)
        = Pu ^ 2 - (PZa + PZb) * Pu + PZa * PZb := by ring
      _ = Pu ^ 2 - (1 / 3 + 3 * q ^ 2 - boundZ q / 16) * q ^ 2 * Pu + q ^ 6 := by
          rw [hsumZ, hprodZ]
      _ = 0 := hpoly
  rcases mul_eq_zero.mp hfac with h | h
  · left; exact sub_eq_zero.mp h
  · right
    have hPu : Pu = PZb := sub_eq_zero.mp h
    have hPv : Pv = q ^ 6 / Pu := hrel.2.2
    have hPZbne : PZb ≠ 0 := by
      intro hb0
      have := hprodZ
      rw [show b ^ 2 * ((1 - b ^ 2) / 2) ^ 2 = PZb from rfl, hb0, mul_zero] at this
      exact pow_ne_zero 6 hq this.symm
    have hPZa_eq : PZa = q ^ 6 / PZb := by
      rw [eq_div_iff hPZbne]
      simpa [mul_comm] using (show PZa * PZb = q ^ 6 from hprodZ)
    change Pv = PZa
    rw [hPv, hPu, hPZa_eq]

end M355Scalar



namespace M355Align

open Sphere Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

private noncomputable def coordPermEquiv (σ : Equiv.Perm (Fin 3)) : O :=
  LinearIsometryEquiv.mk
    { toFun := fun x => WithLp.toLp 2 (fun j => x (σ j))
      invFun := fun x => WithLp.toLp 2 (fun j => x (σ.symm j))
      left_inv := by
        intro x
        ext j
        simp
      right_inv := by
        intro x
        ext j
        simp
      map_add' := by
        intro x y
        ext j
        simp
      map_smul' := by
        intro a x
        ext j
        simp }
    (by
      intro x
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      exact Equiv.sum_comp σ (fun j => ‖x j‖ ^ 2))

private lemma coordPermEquiv_apply (σ : Equiv.Perm (Fin 3)) (x : E) (j : Fin 3) :
    (coordPermEquiv σ x) j = x (σ j) := by
  rfl

private lemma signedGroup_coordPerm_image (σ : Equiv.Perm (Fin 3))
    (a : Fin 3 → ℝ) (s : ℝ) :
    (fun p : E => coordPermEquiv σ p) '' signedGroup a s =
      signedGroup (fun j => a (σ j)) s := by
  ext q
  constructor
  · rintro ⟨p, ⟨ε, hε, hprod, hp⟩, rfl⟩
    refine ⟨fun j => ε (σ j), ?_, ?_, ?_⟩
    · intro j; exact hε (σ j)
    · have h := Equiv.prod_comp σ (fun j => ε j)
      exact h.trans hprod
    · intro j
      rw [coordPermEquiv_apply, hp (σ j)]
  · rintro ⟨ε, hε, hprod, hq⟩
    let p : E := WithLp.toLp 2 (fun k => ε (σ.symm k) * Real.sqrt (a k))
    refine ⟨p, ?_, ?_⟩
    · refine ⟨fun k => ε (σ.symm k), fun k => hε (σ.symm k), ?_, fun k => rfl⟩
      have h := Equiv.prod_comp σ.symm (fun k => ε k)
      exact h.trans hprod
    · ext j
      rw [coordPermEquiv_apply]
      dsimp [p]
      rw [Equiv.symm_apply_apply]
      exact (hq j).symm

private lemma signedGroup_neg_image (a : Fin 3 → ℝ) (s : ℝ) :
    (fun p : E => -p) '' signedGroup a s = signedGroup a (-s) := by
  ext q
  constructor
  · rintro ⟨p, ⟨ε, hε, hprod, hp⟩, rfl⟩
    refine ⟨fun j => -ε j, ?_, ?_, ?_⟩
    · intro j
      change (-ε j) = 1 ∨ (-ε j) = -1
      rcases hε j with h | h
      · right; rw [h]
      · left; rw [h]; norm_num
    · have hneg : ∀ j : Fin 3, (-ε j) = (-1) * ε j := fun j => by ring
      rw [Finset.prod_congr rfl (fun j _ => hneg j), Finset.prod_mul_distrib, Finset.prod_const,
        hprod]
      norm_num
    · intro j
      have hcoord : ((-p : E) j) = -(p j) := by simp
      rw [hcoord, hp j]
      ring
  · rintro ⟨ε, hε, hprod, hq⟩
    let p : E := WithLp.toLp 2 (fun j => (-ε j) * Real.sqrt (a j))
    refine ⟨p, ?_, ?_⟩
    · refine ⟨fun j => -ε j, ?_, ?_, fun j => rfl⟩
      · intro j
        change (-ε j) = 1 ∨ (-ε j) = -1
        rcases hε j with h | h
        · right; rw [h]
        · left; rw [h]; norm_num
      · have hneg : ∀ j : Fin 3, (-ε j) = (-1) * ε j := fun j => by ring
        rw [Finset.prod_congr rfl (fun j _ => hneg j), Finset.prod_mul_distrib,
          Finset.prod_const, hprod]
        norm_num
    · ext j
      have hcoord : ((-p : E) j) = -(p j) := by simp
      have hpj : p j = (-ε j) * Real.sqrt (a j) := rfl
      rw [hcoord, hpj, hq j]
      ring

private lemma range_comp_orth (Q : O) (e : O) (X : Points 8) :
    Set.range (fun i : Fin 8 => (Q.trans e) (X i)) =
      e '' Set.range (fun i : Fin 8 => Q (X i)) := by
  ext p
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨Q (X i), ⟨i, rfl⟩, rfl⟩
  · rintro ⟨q, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩

end M355Align
end Sphere.Proofs

namespace Sphere.Proofs
open Sphere Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

namespace M355Final

private noncomputable def negO : O :=
  LinearIsometryEquiv.mk
    { toFun := fun x : E => -x
      invFun := fun x : E => -x
      left_inv := by intro x; simp
      right_inv := by intro x; simp
      map_add' := by intro x y; abel
      map_smul' := by intro a x; simp }
    (by intro x; simp)

private lemma negO_apply (x : E) : negO x = -x := rfl

private lemma image_negO_signedGroup (a : Fin 3 → ℝ) (s : ℝ) :
    negO '' signedGroup a s = signedGroup a (-s) := by
  calc negO '' signedGroup a s = (fun p : E => -p) '' signedGroup a s := by
        refine Set.image_congr ?_
        intro p _
        exact negO_apply p
    _ = signedGroup a (-s) := M355Align.signedGroup_neg_image a s

private lemma range_perm (Q1 : O) (X : Points 8) (u v : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3))
    (hr : Set.range (fun i : Fin 8 => Q1 (X i)) = signedGroup u 1 ∪ signedGroup v (-1)) :
    Set.range (fun i : Fin 8 => (Q1.trans (M355Align.coordPermEquiv σ)) (X i))
      = signedGroup (fun j => u (σ j)) 1 ∪ signedGroup (fun j => v (σ j)) (-1) := by
  rw [M355Align.range_comp_orth, hr, Set.image_union]
  rw [M355Align.signedGroup_coordPerm_image σ u 1,
    M355Align.signedGroup_coordPerm_image σ v (-1)]

private lemma range_neg (Q1 : O) (X : Points 8) (u v : Fin 3 → ℝ)
    (hr : Set.range (fun i : Fin 8 => Q1 (X i)) = signedGroup u 1 ∪ signedGroup v (-1)) :
    Set.range (fun i : Fin 8 => (Q1.trans negO) (X i))
      = signedGroup v 1 ∪ signedGroup u (-1) := by
  rw [M355Align.range_comp_orth, hr, Set.image_union]
  rw [image_negO_signedGroup u 1, image_negO_signedGroup v (-1)]
  simp only [neg_neg]
  rw [Set.union_comm]

private lemma comp_div_of_prod (u v : Fin 3 → ℝ) (q : ℝ)
    (hprod : ∀ i, u i * v i = q ^ 2) (hu : ∀ i, 0 < u i) (σ : Equiv.Perm (Fin 3)) :
    (fun j => v (σ j)) = fun j => q ^ 2 / (fun j => u (σ j)) j := by
  funext j
  rw [eq_div_iff (ne_of_gt (hu (σ j)))]
  simpa [mul_comm] using hprod (σ j)

private lemma z_complement (a b q : ℝ) (hmul : a * b = q)
    (hsq : a ^ 2 + b ^ 2 = 1 - 3 * q ^ 2)
    (ha : a ≠ 0) (hb : b ≠ 0) (h1a : 1 - a ^ 2 ≠ 0) :
    q ^ 2 / ((1 - a ^ 2) / 2) = (1 - b ^ 2) / 2 ∧ q ^ 2 / a ^ 2 = b ^ 2 := by
  have hq2 : q ^ 2 = a ^ 2 * b ^ 2 := by rw [← hmul]; ring
  have hrel : (1 - a ^ 2) * (1 - b ^ 2) = 4 * (a ^ 2 * b ^ 2) := by
    nlinarith [hsq, hq2]
  constructor
  · field_simp [h1a]
    nlinarith [hrel, hq2]
  · rw [hq2]
    field_simp [ha]

private lemma z_comp_b (f g : Fin 3 → ℝ) (a b q : ℝ)
    (hprod : ∀ i, f i * g i = q ^ 2) (hf : ∀ i, 0 < f i)
    (hq : q ≠ 0) (hmul : a * b = q) (hsq : a ^ 2 + b ^ 2 = 1 - 3 * q ^ 2)
    (σ : Equiv.Perm (Fin 3))
    (h0 : f (σ 0) = (1 - a ^ 2) / 2) (h1 : f (σ 1) = (1 - a ^ 2) / 2)
    (h2 : f (σ 2) = a ^ 2) :
    (fun j => g (σ j)) = ![(1 - b ^ 2) / 2, (1 - b ^ 2) / 2, b ^ 2] := by
  have h1a : 1 - a ^ 2 ≠ 0 := by
    intro h
    have := hf (σ 0)
    rw [h0, h] at this
    norm_num at this
  have ha2 : a ^ 2 ≠ 0 := by
    intro h
    have := hf (σ 2)
    rw [h2, h] at this
    linarith
  have ha : a ≠ 0 := by
    intro h
    apply ha2
    rw [h]
    norm_num
  have hb : b ≠ 0 := by
    intro h
    apply hq
    rw [← hmul, h, mul_zero]
  have hc := z_complement a b q hmul hsq ha hb h1a
  have hdiv : ∀ i, g i = q ^ 2 / f i := by
    intro i
    rw [eq_div_iff (ne_of_gt (hf i))]
    simpa [mul_comm] using hprod i
  funext j
  fin_cases j
  · simpa [hdiv, h0] using hc.1
  · simpa [hdiv, h1] using hc.1
  · simpa [hdiv, h2] using hc.2

private lemma asd_of_perm_first (X : Points 8) (Q1 : O) (u v : Fin 3 → ℝ) (q : ℝ)
    (hprod : ∀ j, u j * v j = q ^ 2) (hu_pos : ∀ j, 0 < u j)
    (σ : Equiv.Perm (Fin 3))
    (hr : Set.range (fun i : Fin 8 => (Q1.trans (M355Align.coordPermEquiv σ)) (X i))
      = signedGroup (fun j => u (σ j)) 1 ∪ signedGroup (fun j => v (σ j)) (-1))
    (h0 : u (σ 0) = (1 + q) / 2)
    (h12 : u (σ 1) + u (σ 2) = 1 - (1 + q) / 2)
    (hle : u (σ 2) ≤ u (σ 1))
    (hpr : u (σ 1) * u (σ 2) = (1 + q) * q ^ 2 / (2 * (1 + 2 * q))) :
    AsD X q := by
  let a : Fin 3 → ℝ := fun j => u (σ j)
  have hvb : (fun j => v (σ j)) = fun j => q ^ 2 / a j := by
    funext j
    exact congr_fun (comp_div_of_prod u v q hprod hu_pos σ) j
  refine ⟨Q1.trans (M355Align.coordPermEquiv σ), a, h0, ?_, hle, hpr, ?_⟩
  · show u (σ 1) + u (σ 2) = 1 - u (σ 0)
    rw [h0]
    exact h12
  · rw [hvb] at hr
    exact hr

private lemma asd_of_perm_second (X : Points 8) (Q1 : O) (u v : Fin 3 → ℝ) (q : ℝ)
    (hprod : ∀ j, u j * v j = q ^ 2) (hv_pos : ∀ j, 0 < v j)
    (σ : Equiv.Perm (Fin 3))
    (hr : Set.range (fun i : Fin 8 => (Q1.trans (M355Align.coordPermEquiv σ)) (X i))
      = signedGroup (fun j => u (σ j)) 1 ∪ signedGroup (fun j => v (σ j)) (-1))
    (h0 : v (σ 0) = (1 + q) / 2)
    (h12 : v (σ 1) + v (σ 2) = 1 - (1 + q) / 2)
    (hle : v (σ 2) ≤ v (σ 1))
    (hpr : v (σ 1) * v (σ 2) = (1 + q) * q ^ 2 / (2 * (1 + 2 * q))) :
    AsD X q := by
  let a : Fin 3 → ℝ := fun j => v (σ j)
  have hub : (fun j => u (σ j)) = fun j => q ^ 2 / a j := by
    funext j
    rw [eq_div_iff (ne_of_gt (hv_pos (σ j)))]
    simpa [mul_comm] using hprod (σ j)
  have hr' : Set.range (fun i : Fin 8 =>
      ((Q1.trans (M355Align.coordPermEquiv σ)).trans negO) (X i))
      = signedGroup a 1 ∪ signedGroup (fun j => q ^ 2 / a j) (-1) := by
    have h1 := range_neg (Q1.trans (M355Align.coordPermEquiv σ)) X
      (fun j => u (σ j)) (fun j => v (σ j)) hr
    rw [hub] at h1
    exact h1
  refine ⟨(Q1.trans (M355Align.coordPermEquiv σ)).trans negO, a, h0, ?_, hle, hpr, hr'⟩
  · show v (σ 1) + v (σ 2) = 1 - v (σ 0)
    rw [h0]
    exact h12

private lemma asz_of_perm_first (X : Points 8) (Q1 : O) (u v : Fin 3 → ℝ) (q a b : ℝ)
    (hprod : ∀ j, u j * v j = q ^ 2) (hu_pos : ∀ j, 0 < u j)
    (hmul : a * b = q) (hsq : a ^ 2 + b ^ 2 = 1 - 3 * q ^ 2)
    (hblea : b ≤ a) (hbpos : 0 < b) (hq : q ≠ 0)
    (σ : Equiv.Perm (Fin 3))
    (hr : Set.range (fun i : Fin 8 => (Q1.trans (M355Align.coordPermEquiv σ)) (X i))
      = signedGroup (fun j => u (σ j)) 1 ∪ signedGroup (fun j => v (σ j)) (-1))
    (h0 : u (σ 0) = (1 - a ^ 2) / 2) (h1 : u (σ 1) = (1 - a ^ 2) / 2)
    (h2 : u (σ 2) = a ^ 2) :
    AsZ X q := by
  have hu_eq : (fun j => u (σ j)) = ![(1 - a ^ 2) / 2, (1 - a ^ 2) / 2, a ^ 2] := by
    funext j
    fin_cases j <;> simp [h0, h1, h2]
  have hv_eq : (fun j => v (σ j)) = ![(1 - b ^ 2) / 2, (1 - b ^ 2) / 2, b ^ 2] :=
    z_comp_b u v a b q hprod hu_pos hq hmul hsq σ h0 h1 h2
  refine ⟨Q1.trans (M355Align.coordPermEquiv σ), a, b, hblea, hbpos, hmul, hsq, ?_⟩
  rw [hr, hu_eq, hv_eq]

private lemma asz_of_perm_second (X : Points 8) (Q1 : O) (u v : Fin 3 → ℝ) (q a b : ℝ)
    (hprod : ∀ j, u j * v j = q ^ 2) (hv_pos : ∀ j, 0 < v j)
    (hmul : a * b = q) (hsq : a ^ 2 + b ^ 2 = 1 - 3 * q ^ 2)
    (hblea : b ≤ a) (hbpos : 0 < b) (hq : q ≠ 0)
    (σ : Equiv.Perm (Fin 3))
    (hr : Set.range (fun i : Fin 8 => (Q1.trans (M355Align.coordPermEquiv σ)) (X i))
      = signedGroup (fun j => u (σ j)) 1 ∪ signedGroup (fun j => v (σ j)) (-1))
    (h0 : v (σ 0) = (1 - a ^ 2) / 2) (h1 : v (σ 1) = (1 - a ^ 2) / 2)
    (h2 : v (σ 2) = a ^ 2) :
    AsZ X q := by
  have hv_eq : (fun j => v (σ j)) = ![(1 - a ^ 2) / 2, (1 - a ^ 2) / 2, a ^ 2] := by
    funext j
    fin_cases j <;> simp [h0, h1, h2]
  have hprod' : ∀ j, v j * u j = q ^ 2 := by
    intro j
    rw [mul_comm]
    exact hprod j
  have hu_eq : (fun j => u (σ j)) = ![(1 - b ^ 2) / 2, (1 - b ^ 2) / 2, b ^ 2] :=
    z_comp_b v u a b q hprod' hv_pos hq hmul hsq σ h0 h1 h2
  have hr' := range_neg (Q1.trans (M355Align.coordPermEquiv σ)) X
    (fun j => u (σ j)) (fun j => v (σ j)) hr
  rw [hv_eq, hu_eq] at hr'
  exact ⟨(Q1.trans (M355Align.coordPermEquiv σ)).trans negO, a, b, hblea, hbpos, hmul, hsq, hr'⟩

end M355Final

theorem verifiedM355 (hM307 : M307) : M355 := by
  intro X q u v hDom hsqMin hqlt hAxes hData hProd hRad hFrame
  have hqpos : 0 < q := lt_of_lt_of_le M355Scalar.sqMin_pos hsqMin
  have hqne : q ≠ 0 := ne_of_gt hqpos
  have hq1 : 1 + q ≠ 0 := by positivity
  have hq2 : 1 + 2 * q ≠ 0 := by positivity
  have hDataKeep := hData
  obtain ⟨hu_sum, hv_sum, hbounds, htri⟩ := hData
  have hupos : ∀ j, 0 < u j := by
    intro j
    have hnn : 0 ≤ u j := ((hbounds j).1).1
    have hne : u j ≠ 0 := by
      intro h0
      have hp := hProd j
      rw [h0, zero_mul] at hp
      have hq2pos : 0 < q ^ 2 := by positivity
      linarith
    exact lt_of_le_of_ne hnn (Ne.symm hne)
  have hvpos : ∀ j, 0 < v j := by
    intro j
    have hnn : 0 ≤ v j := ((hbounds j).2.1).1
    have hne : v j ≠ 0 := by
      intro h0
      have hp := hProd j
      rw [h0, mul_zero] at hp
      have hq2pos : 0 < q ^ 2 := by positivity
      linarith
    exact lt_of_le_of_ne hnn (Ne.symm hne)
  obtain ⟨Q1, hRange⟩ :=
    M355Matrix.alignment_from_axes X q u v hDom hAxes hDataKeep hProd hRad hFrame hqpos
  obtain ⟨he2u, he2v, hPvrel⟩ := M355Scalar.e2_relations u v q hu_sum hv_sum hProd hqne
  constructor
  · intro hleJ
    have hRadD : 8 * blockRadius u v = boundD q := by
      have h := hRad
      unfold blockBound at h
      rwa [if_pos hleJ] at h
    rcases M355Scalar.D_root_cases u v q hu_sum hv_sum hProd hqne hq1 hq2 hRadD with huP | hvP
    · obtain ⟨σ, h0, h12, hle, hpr⟩ :=
        M355Scalar.D_extract u q hu_sum he2u hqne hq1 hq2 huP
      have hr' := M355Final.range_perm Q1 X u v σ hRange
      exact M355Final.asd_of_perm_first X Q1 u v q hProd hupos σ hr' h0 h12 hle hpr
    · obtain ⟨σ, h0, h12, hle, hpr⟩ :=
        M355Scalar.D_extract v q hv_sum he2v hqne hq1 hq2 hvP
      have hr' := M355Final.range_perm Q1 X u v σ hRange
      exact M355Final.asd_of_perm_second X Q1 u v q hProd hvpos σ hr' h0 h12 hle hpr
  · intro hgeJ
    have hRadZ : 8 * blockRadius u v = boundZ q := by
      by_cases hleJ : q ≤ jointQ
      · have hqeq : q = jointQ := le_antisymm hleJ hgeJ
        have h := hRad
        unfold blockBound at h
        rw [if_pos hleJ] at h
        rw [hqeq] at h ⊢
        rw [h, M355Scalar.boundD_eq_boundZ_jointQ]
      · have h := hRad
        unfold blockBound at h
        rwa [if_neg hleJ] at h
    obtain ⟨a, b, hblea, hbpos, hmul, hsq⟩ := M355Scalar.Z_exists q hgeJ hqlt
    have hcases := M355Scalar.Z_root_cases u v q a b hu_sum hv_sum hProd hqne hmul hsq hRadZ
    rcases hcases with huP | hvP
    · obtain ⟨σ, h0, h1, h2⟩ :=
        M355Scalar.Z_extract u a b q hmul hqne hsq hu_sum he2u huP
      have hr' := M355Final.range_perm Q1 X u v σ hRange
      exact M355Final.asz_of_perm_first X Q1 u v q a b hProd hupos hmul hsq hblea hbpos hqne
        σ hr' h0 h1 h2
    · obtain ⟨σ, h0, h1, h2⟩ :=
        M355Scalar.Z_extract v a b q hmul hqne hsq hv_sum he2v hvP
      have hr' := M355Final.range_perm Q1 X u v σ hRange
      exact M355Final.asz_of_perm_second X Q1 u v q a b hProd hvpos hmul hsq hblea hbpos hqne
        σ hr' h0 h1 h2

end Sphere.Proofs
