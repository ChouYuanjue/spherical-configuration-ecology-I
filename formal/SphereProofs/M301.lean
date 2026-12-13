import SphereTasks.Part3
import Mathlib.Analysis.Matrix.Spectrum

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

namespace M301Work

private lemma inner_eq_sum_fin3 (x y : E) : ⟪x, y⟫ = ∑ a : Fin 3, x a * y a := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma spectral_data {n : ℕ} (P : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, P i j = P j i) (hidem : ∀ i j, ∑ k, P i k * P k j = P i j) :
    ∃ (U : Fin n → Fin n → ℝ) (μ : Fin n → ℝ),
      (∀ k, μ k = 0 ∨ μ k = 1) ∧
      (∀ k l, ∑ i, U i k * U i l = if k = l then 1 else 0) ∧
      (∀ i j, P i j = ∑ k, μ k * U i k * U j k) := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of P
  have hM : M.IsHermitian := by
    ext i j
    exact hsym j i
  let Um : Matrix (Fin n) (Fin n) ℝ := (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let μ : Fin n → ℝ := hM.eigenvalues
  have hU_star : star Um = Um.transpose := by
    ext i j
    simp [Matrix.star_apply, Matrix.transpose_apply]
  have hU_mem := hM.eigenvectorUnitary.prop
  rw [Matrix.mem_unitaryGroup_iff'] at hU_mem
  have hU_left : Um.transpose * Um = 1 := by
    simpa [Um, hU_star] using hU_mem
  have hspec : M = Um * Matrix.diagonal μ * Um.transpose := by
    have h := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    have hmu : RCLike.ofReal ∘ μ = μ := by funext k; simp
    rw [hmu] at h
    change M = Um * Matrix.diagonal μ * star Um at h
    rwa [hU_star] at h
  have hM_sq : M * M = M := by
    ext i j
    simpa [M, Matrix.mul_apply] using hidem i j
  have hD_sq : Matrix.diagonal μ * Matrix.diagonal μ = Matrix.diagonal μ := by
    have h1 : Um.transpose * (M * M) * Um = Um.transpose * M * Um := by rw [hM_sq]
    calc
      Matrix.diagonal μ * Matrix.diagonal μ =
          (Um.transpose * Um) * Matrix.diagonal μ * (Um.transpose * Um) *
            Matrix.diagonal μ * (Um.transpose * Um) := by
        rw [hU_left]; simp
      _ = Um.transpose * ((Um * Matrix.diagonal μ * Um.transpose) *
            (Um * Matrix.diagonal μ * Um.transpose)) * Um := by
        simp only [Matrix.mul_assoc]
      _ = Um.transpose * (M * M) * Um := by rw [← hspec]
      _ = Um.transpose * M * Um := h1
      _ = Um.transpose * (Um * Matrix.diagonal μ * Um.transpose) * Um := by rw [← hspec]
      _ = (Um.transpose * Um) * Matrix.diagonal μ * (Um.transpose * Um) := by
        simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal μ := by rw [hU_left]; simp
  refine ⟨fun i k => Um i k, μ, ?_, ?_, ?_⟩
  · intro k
    have hkk := congrArg (fun Z : Matrix (Fin n) (Fin n) ℝ => Z k k) hD_sq
    simp only [Matrix.mul_apply, Matrix.diagonal_apply] at hkk
    have hk : μ k * μ k = μ k := by simpa using hkk
    have : μ k * (μ k - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  · intro k l
    have h := congrArg (fun Z : Matrix (Fin n) (Fin n) ℝ => Z k l) hU_left
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  · intro i j
    have h := congrArg (fun Z : Matrix (Fin n) (Fin n) ℝ => Z i j) hspec
    change P i j = ((Um * Matrix.diagonal μ) * Um.transpose) i j at h
    rw [h, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · rw [Matrix.diagonal_apply_eq, Matrix.transpose_apply]
      ring
    · intro l _ hl
      rw [Matrix.diagonal_apply_ne _ hl, mul_zero]
    · simp

private lemma build_from_spec {n : ℕ} (hn_ne : (n : ℝ) ≠ 0)
    (P : Fin n → Fin n → ℝ) (hrow : ∀ i, ∑ j, P i j = 0) (hdiag : ∀ i, P i i = 3 / (n : ℝ))
    (U : Fin n → Fin n → ℝ) (μ : Fin n → ℝ)
    (hμ_bool : ∀ k, μ k = 0 ∨ μ k = 1)
    (hU_ortho1 : ∀ k l, ∑ i, U i k * U i l = if k = l then 1 else 0)
    (hP_entry : ∀ i j, P i j = ∑ k, μ k * U i k * U j k) :
    ∃ X : Points n, UnitPoints X ∧ IsDesign2 X ∧ ∀ i j, P i j = 3 / (n : ℝ) * dGram X i j := by
  have hμ_sum : ∑ k : Fin n, μ k = 3 := by
    have htr1 : ∑ i : Fin n, P i i = 3 := by
      calc
        ∑ i : Fin n, P i i = ∑ _i : Fin n, (3 / (n : ℝ)) :=
          Finset.sum_congr rfl fun i _ => hdiag i
        _ = (n : ℝ) * (3 / (n : ℝ)) := by simp
        _ = 3 := by field_simp [hn_ne]
    have htr2 : ∑ i : Fin n, P i i = ∑ k : Fin n, μ k := by
      simp_rw [hP_entry]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : (∑ i : Fin n, μ k * U i k * U i k) = μ k * ∑ i : Fin n, U i k * U i k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hk, hU_ortho1 k k]
      simp
    linarith
  let S : Finset (Fin n) := Finset.univ.filter (fun k => μ k = 1)
  have hS_sum : ((S.card : ℕ) : ℝ) = ∑ k : Fin n, μ k := by
    have h1 : ∀ k : Fin n, μ k = if k ∈ S then 1 else 0 := by
      intro k
      rcases hμ_bool k with hk | hk
      · simp [S, hk]
      · simp [S, hk]
    calc
      ((S.card : ℕ) : ℝ) = ∑ k : Fin n, (if k ∈ S then (1 : ℝ) else 0) := by
        rw [← Finset.sum_filter]
        simp
      _ = ∑ k : Fin n, μ k := Finset.sum_congr rfl fun k _ => (h1 k).symm
  have hS_card : S.card = 3 := by
    have h3 : (S.card : ℝ) = (3 : ℝ) := by linarith
    exact Nat.cast_injective (by simpa using h3 : (S.card : ℝ) = ((3 : ℕ) : ℝ))
  obtain ⟨k0, k1, k2, h01, h02, h12, hS⟩ := Finset.card_eq_three.mp hS_card
  let idx : Fin 3 → Fin n := ![k0, k1, k2]
  have hidx_inj : Function.Injective idx := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp [idx, h01, h01.symm, h02, h02.symm, h12, h12.symm] at hab ⊢
  have hidx_μ (a : Fin 3) : μ (idx a) = 1 := by
    have ha : idx a ∈ S := by
      rw [hS]
      fin_cases a <;> simp [idx]
    exact (Finset.mem_filter.mp ha).2
  have hsum_S (f : Fin n → ℝ) : ∑ k ∈ S, f k = ∑ a : Fin 3, f (idx a) := by
    rw [hS, Finset.sum_insert (by simp [h01, h02]),
      Finset.sum_insert (by simp [h12]), Finset.sum_singleton, Fin.sum_univ_three]
    simp [idx, add_assoc]
  let r : ℝ := Real.sqrt ((n : ℝ) / 3)
  have hr_sq : r ^ 2 = (n : ℝ) / 3 := Real.sq_sqrt (by positivity)
  let X : Points n := fun i => WithLp.toLp 2 (fun a : Fin 3 => r * U i (idx a))
  have hX_entry (i : Fin n) (a : Fin 3) : X i a = r * U i (idx a) := rfl
  have hP_X (i j : Fin n) : P i j = 3 / (n : ℝ) * dGram X i j := by
    unfold dGram
    rw [inner_eq_sum_fin3]
    have hgram :
        ∑ a : Fin 3, X i a * X j a = ((n : ℝ) / 3) * ∑ k : Fin n, μ k * U i k * U j k := by
      have h1 :
          ∑ a : Fin 3, X i a * X j a = (n : ℝ) / 3 * ∑ a : Fin 3, U i (idx a) * U j (idx a) := by
        calc
          ∑ a : Fin 3, X i a * X j a = ∑ a : Fin 3, r ^ 2 * (U i (idx a) * U j (idx a)) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [hX_entry, hX_entry]
            ring
          _ = (n : ℝ) / 3 * ∑ a : Fin 3, U i (idx a) * U j (idx a) := by
            rw [← Finset.mul_sum, hr_sq]
      have h2 : ∑ k : Fin n, μ k * U i k * U j k = ∑ k ∈ S, U i k * U j k := by
        have hk (k : Fin n) : μ k * U i k * U j k = if k ∈ S then U i k * U j k else 0 := by
          rcases hμ_bool k with h0 | h1k
          · simp [S, h0]
          · simp [S, h1k]
        rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_ite_mem, Finset.univ_inter]
      rw [h1, h2, hsum_S]
    rw [hgram, ← hP_entry i j]
    field_simp [hn_ne]
  have hunit : UnitPoints X := by
    intro i
    have hnsq : ‖X i‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      change dGram X i i = 1
      have h := hP_X i i
      rw [hdiag i] at h
      have hc := congrArg (fun z : ℝ => ((n : ℝ) / 3) * z) h
      field_simp [hn_ne] at hc
      linarith
    exact (sq_eq_one_iff.mp hnsq).resolve_right (by linarith [norm_nonneg (X i)])
  have hU_col_sum (a : Fin 3) : ∑ i : Fin n, U i (idx a) = 0 := by
    have hzero : ∑ k : Fin n, μ k * (∑ i : Fin n, U i k) ^ 2 = 0 := by
      have h1 : ∑ i : Fin n, ∑ j : Fin n, P i j = 0 :=
        Finset.sum_eq_zero fun i _ => hrow i
      have h2 : ∑ i : Fin n, ∑ j : Fin n, P i j =
          ∑ k : Fin n, μ k * (∑ i : Fin n, U i k) ^ 2 := by
        simp_rw [hP_entry]
        trans ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, μ k * U i k * U j k
        · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hrow_k (i : Fin n) :
            ∑ j : Fin n, μ k * U i k * U j k = (μ k * U i k) * ∑ j : Fin n, U j k := by
          rw [← Finset.mul_sum]
        simp_rw [hrow_k, ← Finset.sum_mul, ← Finset.mul_sum, sq]
        ring
      linarith
    have hterm : μ (idx a) * (∑ i : Fin n, U i (idx a)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
        mul_nonneg (by rcases hμ_bool k with h0 | h1 <;> linarith) (sq_nonneg _)).mp
        hzero (idx a) (Finset.mem_univ (idx a))
    rw [hidx_μ a, one_mul] at hterm
    exact sq_eq_zero_iff.mp hterm
  have hcent : Centered X := by
    ext a
    have hsum_apply : ∀ s : Finset (Fin n), (∑ i ∈ s, X i) a = ∑ i ∈ s, X i a := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [PiLp.zero_apply]
      | @insert i s hi ih => simp [Finset.sum_insert hi, PiLp.add_apply, ih]
    change (∑ i : Fin n, X i) a = (0 : E) a
    rw [hsum_apply Finset.univ, PiLp.zero_apply]
    simp_rw [hX_entry, ← Finset.mul_sum, hU_col_sum a, mul_zero]
  have hiso (a b : Fin 3) :
      ∑ i : Fin n, (X i).ofLp a * (X i).ofLp b = if a = b then (n : ℝ) / 3 else 0 := by
    have hl (i : Fin n) (c : Fin 3) : (X i).ofLp c = r * U i (idx c) := rfl
    simp_rw [hl]
    calc
      ∑ i : Fin n, (r * U i (idx a)) * (r * U i (idx b)) =
          r ^ 2 * ∑ i : Fin n, U i (idx a) * U i (idx b) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      _ = (n : ℝ) / 3 * (if idx a = idx b then 1 else 0) := by
        rw [hr_sq, hU_ortho1 (idx a) (idx b)]
      _ = if a = b then (n : ℝ) / 3 else 0 := by
        by_cases hab : a = b
        · subst hab; simp
        · have : idx a ≠ idx b := fun h => hab (hidx_inj h)
          simp [hab, this]
  exact ⟨X, hunit, ⟨hcent, hiso⟩, hP_X⟩

end M301Work
open M301Work

theorem verifiedM301 : M301 := by
  intro n hn P
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  constructor
  · rintro ⟨hsym, hidem, hrow, hdiag⟩
    obtain ⟨U, μ, hμ_bool, hU_ortho1, hP_entry⟩ := spectral_data P hsym hidem
    exact build_from_spec hn_ne P hrow hdiag U μ hμ_bool hU_ortho1 hP_entry
  · rintro ⟨X, hunit, ⟨hcent, hiso⟩, hP⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j
      rw [hP i j, hP j i]
      unfold dGram
      rw [real_inner_comm]
    · intro i j
      have hid :
          ∑ k : Fin n, (3 / (n : ℝ) * dGram X i k) * (3 / (n : ℝ) * dGram X k j) =
            (3 / (n : ℝ)) ^ 2 * ∑ a : Fin 3, ∑ b : Fin 3,
              X i a * X j b * ∑ k : Fin n, X k a * X k b := by
        have hterm (k : Fin n) :
            (3 / (n : ℝ) * dGram X i k) * (3 / (n : ℝ) * dGram X k j) =
              (3 / (n : ℝ)) ^ 2 * ∑ a : Fin 3, ∑ b : Fin 3, (X i a * X j b) * (X k a * X k b) := by
          unfold dGram
          rw [inner_eq_sum_fin3 (X i) (X k), inner_eq_sum_fin3 (X k) (X j)]
          simp only [Fin.sum_univ_three]
          ring
        simp_rw [hterm, ← Finset.mul_sum]
        congr 1
        trans ∑ k : Fin n, ∑ a : Fin 3, ∑ b : Fin 3, X i a * X j b * (X k a * X k b)
        · rfl
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
      calc
        ∑ k : Fin n, P i k * P k j =
            ∑ k : Fin n, (3 / (n : ℝ) * dGram X i k) * (3 / (n : ℝ) * dGram X k j) := by
          refine Finset.sum_congr rfl fun k _ => by rw [hP i k, hP k j]
        _ = (3 / (n : ℝ)) ^ 2 * ∑ a : Fin 3, ∑ b : Fin 3,
              X i a * X j b * ∑ k : Fin n, X k a * X k b := hid
        _ = (3 / (n : ℝ)) ^ 2 * ∑ a : Fin 3, ∑ b : Fin 3,
              X i a * X j b * (if a = b then (n : ℝ) / 3 else 0) := by
          congr 1
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [hiso a b]
        _ = (3 / (n : ℝ)) ^ 2 * (((n : ℝ) / 3) * dGram X i j) := by
          congr 1
          have ha (a : Fin 3) :
              ∑ b : Fin 3, X i a * X j b * (if a = b then (n : ℝ) / 3 else 0) =
                (n : ℝ) / 3 * (X i a * X j a) := by
            rw [Finset.sum_eq_single a]
            · simp; ring
            · intro b _ hb; simp [Ne.symm hb]
            · simp
          simp_rw [ha, ← Finset.mul_sum]
          congr 1
          unfold dGram
          rw [inner_eq_sum_fin3]
        _ = 3 / (n : ℝ) * dGram X i j := by field_simp [hn_ne]
        _ = P i j := (hP i j).symm
    · intro i
      calc
        ∑ j : Fin n, P i j = ∑ j : Fin n, (3 / (n : ℝ) * dGram X i j) :=
          Finset.sum_congr rfl fun j _ => hP i j
        _ = 3 / (n : ℝ) * ⟪X i, ∑ j : Fin n, X j⟫ := by
          rw [← Finset.mul_sum, inner_sum]
          rfl
        _ = 0 := by rw [hcent, inner_zero_right, mul_zero]
    · intro i
      rw [hP i i]
      unfold dGram
      rw [real_inner_self_eq_norm_sq, hunit i, one_pow, mul_one]

end Sphere.Proofs
