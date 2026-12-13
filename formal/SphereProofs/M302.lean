import SphereTasks.Part3

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

namespace M302Work

private lemma inner_eq_sum_fin3 (x y : E) : ⟪x, y⟫ = ∑ a : Fin 3, x a * y a := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma sum_inner_sq_eq {n : ℕ} (X : Points n) :
    ∑ i : Fin n, ∑ j : Fin n, ⟪X i, X j⟫ ^ 2 =
      ∑ a : Fin 3, ∑ b : Fin 3, (∑ i : Fin n, X i a * X i b) ^ 2 := by
  have hexp (i j : Fin n) :
      ⟪X i, X j⟫ ^ 2 = ∑ a : Fin 3, ∑ b : Fin 3, (X i a * X i b) * (X j a * X j b) := by
    simp only [inner_eq_sum_fin3, Fin.sum_univ_three]
    ring
  simp_rw [hexp]
  trans ∑ i : Fin n, ∑ a : Fin 3, ∑ j : Fin n, ∑ b : Fin 3, (X i a * X i b) * (X j a * X j b)
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  trans ∑ i : Fin n, ∑ b : Fin 3, ∑ j : Fin n, (X i a * X i b) * (X j a * X j b)
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]

end M302Work
open M302Work

theorem verifiedM302 (hM301 : M301) : M302 := by
  intro n hn X q hunit _
  dsimp only
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hdiag (i : Fin n) : dGram X i i = 1 := by
    unfold dGram
    rw [real_inner_self_eq_norm_sq, hunit i, one_pow]
  have hD_sub1 (i k : Fin n) :
      gapEntry X q i k - (if i = k then 1 - q else 0) = q - dGram X i k := by
    by_cases hik : i = k
    · subst hik; simp [gapEntry, hdiag]
    · simp [gapEntry, hik]
  have hD_sub2 (k j : Fin n) :
      gapEntry X q k j - (if k = j then 1 - q - (n : ℝ) / 3 else 0) =
        (q - dGram X k j) + (if k = j then (n : ℝ) / 3 else 0) := by
    by_cases hkj : k = j
    · subst hkj; simp [gapEntry, hdiag]; ring
    · simp [gapEntry, hkj]
  have hD_entry (i j : Fin n) :
      gapEntry X q i j = (q - dGram X i j) + (if i = j then 1 - q else 0) := by
    by_cases hij : i = j
    · subst hij; simp [gapEntry, hdiag]
    · simp [gapEntry, hij]
  have hrow_eq (i : Fin n) :
      ∑ j : Fin n, gapEntry X q i j = 1 + ((n : ℝ) - 1) * q - ∑ j : Fin n, dGram X i j := by
    simp_rw [hD_entry]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hid : ∑ j : Fin n, (if i = j then 1 - q else 0) = 1 - q := by simp
    rw [hid]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hquad_eq (hsum0 : ∀ i : Fin n, ∑ j : Fin n, dGram X i j = 0) (i j : Fin n) :
      ∑ k : Fin n, (gapEntry X q i k - if i = k then 1 - q else 0) *
          (gapEntry X q k j - if k = j then 1 - q - (n : ℝ) / 3 else 0) =
        q * ((n : ℝ) * q + (n : ℝ) / 3) +
          (∑ k : Fin n, dGram X i k * dGram X k j) - (n : ℝ) / 3 * dGram X i j := by
    simp_rw [hD_sub1, hD_sub2]
    have hexp (k : Fin n) :
        (q - dGram X i k) * ((q - dGram X k j) + (if k = j then (n : ℝ) / 3 else 0)) =
          (q ^ 2 - q * dGram X i k - q * dGram X k j) +
            dGram X i k * dGram X k j +
            (if k = j then q * ((n : ℝ) / 3) - (n : ℝ) / 3 * dGram X i j else 0) := by
      by_cases hkj : k = j
      · subst hkj; simp; ring
      · simp [hkj]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hc1 : ∑ _k : Fin n, q ^ 2 = (n : ℝ) * q ^ 2 := by simp
    have hc2 : ∑ k : Fin n, q * dGram X i k = 0 := by
      rw [← Finset.mul_sum, hsum0 i, mul_zero]
    have hc3 : ∑ k : Fin n, q * dGram X k j = 0 := by
      have hs : ∑ k : Fin n, dGram X k j = 0 := by
        simpa [dGram, real_inner_comm] using hsum0 j
      rw [← Finset.mul_sum, hs, mul_zero]
    have hc4 :
        ∑ k : Fin n, (if k = j then q * ((n : ℝ) / 3) - (n : ℝ) / 3 * dGram X i j else 0) =
          q * ((n : ℝ) / 3) - (n : ℝ) / 3 * dGram X i j := by simp
    rw [hc1, hc2, hc3, hc4]
    ring
  constructor
  · intro hdes
    let P : Fin n → Fin n → ℝ := fun i j => 3 / (n : ℝ) * dGram X i j
    have hP : projCondition n P := (hM301 n hn P).mpr ⟨X, hunit, hdes, fun _ _ => rfl⟩
    obtain ⟨_, hidem, hrowP, _⟩ := hP
    have hsum0 : ∀ i : Fin n, ∑ j : Fin n, dGram X i j = 0 := by
      intro i
      have h := hrowP i
      simp only [P, ← Finset.mul_sum, mul_eq_zero] at h
      rcases h with h3 | hs
      · exfalso
        have : (3 : ℝ) / (n : ℝ) ≠ 0 := by positivity
        exact this h3
      · exact hs
    refine ⟨fun i => ?_, fun i j => ?_⟩
    · rw [hrow_eq i, hsum0 i, sub_zero]
    · rw [hquad_eq hsum0 i j]
      have hid := hidem i j
      simp only [P] at hid
      have hsq : ∑ k : Fin n, dGram X i k * dGram X k j = (n : ℝ) / 3 * dGram X i j := by
        have hid' : (9 / (n : ℝ) ^ 2) * ∑ k : Fin n, dGram X i k * dGram X k j =
            3 / (n : ℝ) * dGram X i j := by
          calc
            (9 / (n : ℝ) ^ 2) * ∑ k : Fin n, dGram X i k * dGram X k j =
                ∑ k : Fin n, (3 / (n : ℝ) * dGram X i k) * (3 / (n : ℝ) * dGram X k j) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              ring
            _ = 3 / (n : ℝ) * dGram X i j := hid
        have hmul := congrArg (fun z : ℝ => ((n : ℝ) ^ 2 / 9) * z) hid'
        field_simp [hn_ne] at hmul ⊢
        linarith
      rw [hsq]
      ring
  · rintro ⟨hrowD, hquadD⟩
    have hsum0 : ∀ i : Fin n, ∑ j : Fin n, dGram X i j = 0 := by
      intro i
      have h := hrowD i
      rw [hrow_eq i] at h
      linarith
    have hcent : Centered X := by
      have hnsq : ‖∑ i : Fin n, X i‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        simp_rw [inner_sum]
        exact Finset.sum_eq_zero fun i _ => hsum0 i
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnsq)
    have hgram_diag : ∑ i : Fin n, ∑ j : Fin n, dGram X i j ^ 2 = (n : ℝ) ^ 2 / 3 := by
      have hi (i : Fin n) : ∑ k : Fin n, dGram X i k ^ 2 = (n : ℝ) / 3 := by
        have hq := hquadD i i
        rw [hquad_eq hsum0 i i, hdiag i] at hq
        have hs : ∑ k : Fin n, dGram X i k ^ 2 = ∑ k : Fin n, dGram X i k * dGram X k i := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [dGram, sq, real_inner_comm (X k) (X i)]
        rw [hs]
        linarith
      calc
        ∑ i : Fin n, ∑ j : Fin n, dGram X i j ^ 2 = ∑ _i : Fin n, ((n : ℝ) / 3) :=
          Finset.sum_congr rfl fun i _ => hi i
        _ = (n : ℝ) ^ 2 / 3 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
    let M : Fin 3 → Fin 3 → ℝ := fun a b => ∑ i : Fin n, X i a * X i b
    have htr : ∑ a : Fin 3, M a a = (n : ℝ) := by
      simp only [M]
      rw [Finset.sum_comm]
      calc
        ∑ i : Fin n, ∑ a : Fin 3, X i a * X i a = ∑ i : Fin n, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← inner_eq_sum_fin3, real_inner_self_eq_norm_sq, hunit i, one_pow]
        _ = (n : ℝ) := by simp
    have hfro : ∑ a : Fin 3, ∑ b : Fin 3, M a b ^ 2 = (n : ℝ) ^ 2 / 3 := by
      rw [← sum_inner_sq_eq X]
      exact hgram_diag
    have hsq_sum :
        ∑ a : Fin 3, ∑ b : Fin 3, (M a b - (if a = b then (n : ℝ) / 3 else 0)) ^ 2 = 0 := by
      have hexp (a b : Fin 3) :
          (M a b - (if a = b then (n : ℝ) / 3 else 0)) ^ 2 =
            M a b ^ 2 - 2 * ((n : ℝ) / 3) * (if a = b then M a a else 0) +
              (if a = b then ((n : ℝ) / 3) ^ 2 else 0) := by
        by_cases hab : a = b
        · subst hab; simp; ring
        · simp [hab]
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hmid :
          ∑ a : Fin 3, ∑ b : Fin 3, 2 * ((n : ℝ) / 3) * (if a = b then M a a else 0) =
            2 * ((n : ℝ) / 3) * (n : ℝ) := by
        have hi (a : Fin 3) :
            ∑ b : Fin 3, 2 * ((n : ℝ) / 3) * (if a = b then M a a else 0) =
              2 * ((n : ℝ) / 3) * M a a := by
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · simp
        simp_rw [hi, ← Finset.mul_sum, htr]
      have hlast :
          ∑ a : Fin 3, ∑ b : Fin 3, (if a = b then ((n : ℝ) / 3) ^ 2 else 0) =
            3 * ((n : ℝ) / 3) ^ 2 := by
        have hi (a : Fin 3) :
            ∑ b : Fin 3, (if a = b then ((n : ℝ) / 3) ^ 2 else 0) = ((n : ℝ) / 3) ^ 2 := by
          simp
        simp_rw [hi]
        simp
      rw [hfro, hmid, hlast]
      ring
    refine ⟨hcent, fun a b => ?_⟩
    have ha0 : ∑ b' : Fin 3, (M a b' - (if a = b' then (n : ℝ) / 3 else 0)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
        Finset.sum_nonneg fun y _ => sq_nonneg (M x y - if x = y then (n : ℝ) / 3 else 0)).mp
        hsq_sum a (Finset.mem_univ a)
    have hab0 : (M a b - (if a = b then (n : ℝ) / 3 else 0)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ =>
        sq_nonneg (M a y - if a = y then (n : ℝ) / 3 else 0)).mp ha0 b (Finset.mem_univ b)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hab0)

end Sphere.Proofs
