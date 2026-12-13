import SphereTasks.Part6
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

namespace M602Work

private lemma projectedPower_comm (u v t : ℝ) :
    ∀ k : ℕ, projectedPower u v t k = projectedPower v u t k
  | 0 => rfl
  | 1 => by simp [projectedPower, mul_comm]
  | k + 2 => by
      simp only [projectedPower]
      rw [projectedPower_comm u v t (k + 1), projectedPower_comm u v t k]
      ring

private lemma projectedPower_one_left (v : ℝ) :
    ∀ k : ℕ, 1 ≤ k → projectedPower 1 v v k = 0 := by
  intro k hk
  induction k using Nat.twoStepInduction with
  | zero => omega
  | one => simp [projectedPower]
  | more k _ ih1 =>
    simp only [projectedPower]
    have ih := ih1 (Nat.le_add_left 1 k)
    rw [ih]
    ring

private lemma projectedPower_diag (u : ℝ) :
    ∀ k : ℕ, projectedPower u u 1 k = (1 - u ^ 2) ^ k := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero => simp [projectedPower]
  | one => simp [projectedPower]; ring
  | more k ih0 ih1 =>
    simp only [projectedPower, ih0, ih1]
    ring

private lemma triKernel_symm_12 (n k : ℕ) (p : ℝ → ℝ) (C a b c : ℝ) :
    triKernel n k p C a b c = triKernel n k p C b a c := by
  simp only [triKernel, projectedPower_comm a b c k]
  ring

private lemma triKernel_symm_23 (n k : ℕ) (p : ℝ → ℝ) (C a b c : ℝ) :
    triKernel n k p C a b c = triKernel n k p C a c b := by
  simp only [triKernel, projectedPower_comm b c a k]
  ring

private lemma sum_erase_eq_sum_ite {n : ℕ} (i : Fin n) (f : Fin n → ℝ) :
    ∑ j ∈ Finset.univ.erase i, f j = ∑ j : Fin n, if i ≠ j then f j else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp [Finset.mem_erase, ne_comm]

private lemma sum_erase_erase_eq_sum_ite {n : ℕ} (i j : Fin n) (f : Fin n → ℝ) :
    ∑ l ∈ (Finset.univ.erase i).erase j, f l =
      ∑ l : Fin n, if i ≠ l ∧ j ≠ l then f l else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext l
  simp [Finset.mem_erase, ne_comm, and_comm]

private lemma sum_distinct_eq_sum_ite {n : ℕ} (F : Fin n → Fin n → Fin n → ℝ) :
    ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j, F i j l =
      ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
        if i ≠ j ∧ i ≠ l ∧ j ≠ l then F i j l else 0 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_erase_eq_sum_ite]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i ≠ j
  · rw [sum_erase_erase_eq_sum_ite]
    simp [hij]
  · simp [hij]

private lemma sum_perm3_eq {n : ℕ} (F G : Fin n → Fin n → Fin n → ℝ)
    (e : (Fin n × Fin n × Fin n) ≃ (Fin n × Fin n × Fin n))
    (he : ∀ p : Fin n × Fin n × Fin n, F p.1 p.2.1 p.2.2 = G (e p).1 (e p).2.1 (e p).2.2) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, F i j l) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, G i j l := by
  have h1 :
      (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, F i j l) =
        ∑ p : Fin n × Fin n × Fin n, F p.1 p.2.1 p.2.2 := by
    simp [Fintype.sum_prod_type]
  have h2 :
      (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, G i j l) =
        ∑ p : Fin n × Fin n × Fin n, G p.1 p.2.1 p.2.2 := by
    simp [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv e _ _ he

private lemma sum_distinct_eq_six_triples {n : ℕ} (F : Fin n → Fin n → Fin n → ℝ)
    (hsym12 : ∀ i j l, F i j l = F j i l)
    (hsym23 : ∀ i j l, F i j l = F i l j) :
    ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j, F i j l =
      6 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        ∑ l ∈ Finset.univ.filter (fun l => j < l), F i j l := by
  have hsym13 (i j l : Fin n) : F i j l = F l j i := by
    rw [hsym23, hsym12, hsym23]
  have hcanon :
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        ∑ l ∈ Finset.univ.filter (fun l => j < l), F i j l =
      ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
        if i < j ∧ j < l then F i j l else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · simp [hij, Finset.sum_filter]
    · simp [hij]
  rw [sum_distinct_eq_sum_ite, hcanon]
  have hsplit (i j l : Fin n) :
      (if i ≠ j ∧ i ≠ l ∧ j ≠ l then F i j l else 0) =
        (if i < j ∧ j < l then F i j l else 0) +
        (if i < l ∧ l < j then F i j l else 0) +
        (if j < i ∧ i < l then F i j l else 0) +
        (if j < l ∧ l < i then F i j l else 0) +
        (if l < i ∧ i < j then F i j l else 0) +
        (if l < j ∧ j < i then F i j l else 0) := by
    rcases lt_trichotomy i j with hij | hij | hij <;>
      rcases lt_trichotomy j l with hjl | hjl | hjl <;>
      rcases lt_trichotomy i l with hil | hil | hil <;>
      simp_all [lt_asymm, ne_of_lt, ne_of_gt]
    · exfalso; exact (lt_trans hij hjl).asymm hil
    · exfalso; exact (lt_trans hjl hij).asymm hil
  simp_rw [hsplit, Finset.sum_add_distrib]
  let C := fun i j l : Fin n => if i < j ∧ j < l then F i j l else 0
  have t1 : (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, if i < l ∧ l < j then F i j l else 0) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, C i j l :=
    sum_perm3_eq _ _
      { toFun := fun p => (p.1, p.2.2, p.2.1)
        invFun := fun p => (p.1, p.2.2, p.2.1)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
      fun ⟨i, j, l⟩ => by dsimp [C]; by_cases h : i < l ∧ l < j <;> simp [h, hsym23]
  have t2 : (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, if j < i ∧ i < l then F i j l else 0) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, C i j l :=
    sum_perm3_eq _ _
      { toFun := fun p => (p.2.1, p.1, p.2.2)
        invFun := fun p => (p.2.1, p.1, p.2.2)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
      fun ⟨i, j, l⟩ => by dsimp [C]; by_cases h : j < i ∧ i < l <;> simp [h, hsym12]
  have t3 : (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, if j < l ∧ l < i then F i j l else 0) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, C i j l :=
    sum_perm3_eq _ _
      { toFun := fun p => (p.2.1, p.2.2, p.1)
        invFun := fun p => (p.2.2, p.1, p.2.1)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
      fun ⟨i, j, l⟩ => by
        dsimp [C]
        by_cases h : j < l ∧ l < i
        · simp [h, hsym12, hsym23]
        · simp [h]
  have t4 : (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, if l < i ∧ i < j then F i j l else 0) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, C i j l :=
    sum_perm3_eq _ _
      { toFun := fun p => (p.2.2, p.1, p.2.1)
        invFun := fun p => (p.2.1, p.2.2, p.1)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
      fun ⟨i, j, l⟩ => by
        dsimp [C]
        by_cases h : l < i ∧ i < j
        · simp [h, hsym23, hsym12]
        · simp [h]
  have t5 : (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, if l < j ∧ j < i then F i j l else 0) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, C i j l :=
    sum_perm3_eq _ _
      { toFun := fun p => (p.2.2, p.2.1, p.1)
        invFun := fun p => (p.2.2, p.2.1, p.1)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
      fun ⟨i, j, l⟩ => by dsimp [C]; by_cases h : l < j ∧ j < i <;> simp [h, hsym13]
  rw [t1, t2, t3, t4, t5]
  ring

private lemma lagrange_poly_exists (S : Finset ℝ) (hSne : S.Nonempty) (g : ℝ → ℝ) :
    ∃ Q : Polynomial ℝ, Q.natDegree < S.card ∧ ∀ u ∈ S, Q.eval u = g u := by
  let L : ℝ → Polynomial ℝ := fun s =>
    ∏ t ∈ S.erase s, Polynomial.C (s - t)⁻¹ * (Polynomial.X - Polynomial.C t)
  let Q : Polynomial ℝ := ∑ s ∈ S, Polynomial.C (g s) * L s
  have hdegL (s : ℝ) : (L s).natDegree ≤ (S.erase s).card := by
    have h1 (t : ℝ) :
        (Polynomial.C (s - t)⁻¹ * (Polynomial.X - Polynomial.C t)).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      simp [Polynomial.natDegree_C]
    have hsum :
        (∑ t ∈ S.erase s, (Polynomial.C (s - t)⁻¹ * (Polynomial.X - Polynomial.C t)).natDegree) ≤
          ∑ _t ∈ S.erase s, (1 : ℕ) :=
      Finset.sum_le_sum fun t _ => h1 t
    exact (Polynomial.natDegree_prod_le (S.erase s) fun t =>
      Polynomial.C (s - t)⁻¹ * (Polynomial.X - Polynomial.C t)).trans (hsum.trans (by simp))
  have hdegQ : Q.natDegree < S.card := by
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
    apply (Finset.sup_lt_iff (Finset.card_pos.mpr hSne)).mpr
    intro s hs
    refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le (g s) (L s)) ?_
    exact lt_of_le_of_lt (hdegL s) (Finset.card_erase_lt_of_mem hs)
  have hevalL_self (s : ℝ) : (L s).eval s = 1 := by
    simp only [L, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X]
    refine Finset.prod_eq_one fun t ht => ?_
    have hne : s - t ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase ht).symm
    exact inv_mul_cancel₀ hne
  have hevalL_other (s u : ℝ) (hu : u ∈ S) (hsu : u ≠ s) : (L s).eval u = 0 := by
    simp only [L, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hsu, hu⟩) ?_
    simp
  refine ⟨Q, hdegQ, fun u hu => ?_⟩
  simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  rw [Finset.sum_eq_single u]
  · rw [hevalL_self, mul_one]
  · intro s hs hsu
    rw [hevalL_other s u hu hsu.symm, mul_zero]
  · intro hnu; exact (hnu hu).elim

private lemma eval_eq_sum_fin {m : ℕ} (Q : Polynomial ℝ) (hdeg : Q.natDegree < m) (t : ℝ) :
    Q.eval t = ∑ a : Fin m, Q.coeff a.val * t ^ a.val := by
  rw [Polynomial.eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range]

end M602Work
open M602Work

theorem verifiedM602 (hM601 : M601) : M602 := by
  intro n k X p C hn hX hkC
  have hn_pos : 0 < n := by omega
  have h1ne : (n : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h2ne : (n : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  let H : ℝ → ℝ := fun t => (1 - t ^ 2) ^ k * p t ^ 2 + 2 * C * p t
  have hcore :
      0 ≤ (n : ℝ) * C ^ 2 +
        (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, H ⟪X i, X j⟫) +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j,
          p ⟪X i, X j⟫ * p ⟪X i, X l⟫ * projectedPower ⟪X i, X j⟫ ⟪X i, X l⟫ ⟪X j, X l⟫ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hsq : 0 ≤ ∑ i : Fin n, (C + ∑ j ∈ Finset.univ.erase i, p ⟪X i, X j⟫) ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg _
      have hexp (i : Fin n) :
          (C + ∑ j ∈ Finset.univ.erase i, p ⟪X i, X j⟫) ^ 2 =
          C ^ 2 +
            (∑ j ∈ Finset.univ.erase i, H ⟪X i, X j⟫) +
            ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j,
              p ⟪X i, X j⟫ * p ⟪X i, X l⟫ := by
        have hprod :
            (∑ j ∈ Finset.univ.erase i, p ⟪X i, X j⟫) ^ 2 =
            (∑ j ∈ Finset.univ.erase i, p ⟪X i, X j⟫ ^ 2) +
            ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j,
              p ⟪X i, X j⟫ * p ⟪X i, X l⟫ := by
          rw [sq, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          have hrow (j : Fin n) (hj : j ∈ Finset.univ.erase i) :
              ∑ l ∈ Finset.univ.erase i, p ⟪X i, X j⟫ * p ⟪X i, X l⟫ =
              p ⟪X i, X j⟫ ^ 2 +
                ∑ l ∈ (Finset.univ.erase i).erase j, p ⟪X i, X j⟫ * p ⟪X i, X l⟫ := by
            rw [← Finset.add_sum_erase _ _ hj, sq]
          rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib]
        have hH0 :
            ∑ j ∈ Finset.univ.erase i, H ⟪X i, X j⟫ =
              (∑ j ∈ Finset.univ.erase i, p ⟪X i, X j⟫ ^ 2) +
              2 * C * ∑ j ∈ Finset.univ.erase i, p ⟪X i, X j⟫ := by
          simp only [H, pow_zero, one_mul, Finset.sum_add_distrib, Finset.mul_sum]
        rw [add_sq, hprod, hH0]
        ring
      simp_rw [hexp, Finset.sum_add_distrib] at hsq
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        projectedPower, mul_one] using hsq
    · have hC0 : C = 0 := hkC hk
      subst hC0
      have hcenter (i : Fin n) :
          0 ≤ ∑ j : Fin n, ∑ l : Fin n,
            p ⟪X i, X j⟫ * p ⟪X i, X l⟫ *
              projectedPower ⟪X i, X j⟫ ⟪X i, X l⟫ ⟪X j, X l⟫ k := by
        let S : Finset ℝ := Finset.univ.image (fun j : Fin n => ⟪X i, X j⟫)
        have hSne : S.Nonempty := ⟨⟪X i, X ⟨0, hn_pos⟩⟫, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
        obtain ⟨Q, hdeg, heval⟩ := lagrange_poly_exists S hSne p
        let m := S.card
        let F : Fin m → Fin m → ℝ := fun a b => Q.coeff a.val * Q.coeff b.val
        have hF : ∀ w : Fin m → ℝ, 0 ≤ ∑ a, ∑ b, F a b * w a * w b := by
          intro w
          have hsq : ∑ a, ∑ b, F a b * w a * w b = (∑ a : Fin m, Q.coeff a.val * w a) ^ 2 := by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            simp only [F]; ring
          rw [hsq]
          exact sq_nonneg _
        have h601 := hM601 n m k X i F hX hF
        refine h601.trans_eq ?_
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        have hpj : p ⟪X i, X j⟫ = Q.eval ⟪X i, X j⟫ :=
          (heval _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))).symm
        have hpl : p ⟪X i, X l⟫ = Q.eval ⟪X i, X l⟫ :=
          (heval _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))).symm
        rw [hpj, hpl, eval_eq_sum_fin Q hdeg, eval_eq_sum_fin Q hdeg, Finset.sum_mul, Finset.sum_mul]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        simp only [F]; ring
      have htot :
          0 ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
            p ⟪X i, X j⟫ * p ⟪X i, X l⟫ *
              projectedPower ⟪X i, X j⟫ ⟪X i, X l⟫ ⟪X j, X l⟫ k :=
        Finset.sum_nonneg fun i _ => hcenter i
      have hsplit_center (i : Fin n) :
          ∑ j : Fin n, ∑ l : Fin n,
            p ⟪X i, X j⟫ * p ⟪X i, X l⟫ *
              projectedPower ⟪X i, X j⟫ ⟪X i, X l⟫ ⟪X j, X l⟫ k =
          (∑ j ∈ Finset.univ.erase i, H ⟪X i, X j⟫) +
            ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j,
              p ⟪X i, X j⟫ * p ⟪X i, X l⟫ *
                projectedPower ⟪X i, X j⟫ ⟪X i, X l⟫ ⟪X j, X l⟫ k := by
        have hXi : ⟪X i, X i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hX i, one_pow]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hi0 :
            ∑ l : Fin n, p ⟪X i, X i⟫ * p ⟪X i, X l⟫ *
              projectedPower ⟪X i, X i⟫ ⟪X i, X l⟫ ⟪X i, X l⟫ k = 0 := by
          refine Finset.sum_eq_zero fun l _ => ?_
          rw [hXi, projectedPower_one_left _ k hk, mul_zero]
        rw [hi0, zero_add]
        have hrow (j : Fin n) (hj : j ∈ Finset.univ.erase i) :
            ∑ l : Fin n, p ⟪X i, X j⟫ * p ⟪X i, X l⟫ *
              projectedPower ⟪X i, X j⟫ ⟪X i, X l⟫ ⟪X j, X l⟫ k =
            H ⟪X i, X j⟫ +
              ∑ l ∈ (Finset.univ.erase i).erase j,
                p ⟪X i, X j⟫ * p ⟪X i, X l⟫ *
                  projectedPower ⟪X i, X j⟫ ⟪X i, X l⟫ ⟪X j, X l⟫ k := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have hli :
              p ⟪X i, X j⟫ * p ⟪X i, X i⟫ *
                projectedPower ⟪X i, X j⟫ ⟪X i, X i⟫ ⟪X j, X i⟫ k = 0 := by
            rw [hXi, real_inner_comm (X j) (X i), projectedPower_comm,
              projectedPower_one_left _ k hk, mul_zero]
          rw [hli, zero_add, ← Finset.add_sum_erase _ _ hj]
          have hXj : ⟪X j, X j⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hX j, one_pow]
          have hdiag :
              p ⟪X i, X j⟫ * p ⟪X i, X j⟫ *
                projectedPower ⟪X i, X j⟫ ⟪X i, X j⟫ ⟪X j, X j⟫ k = H ⟪X i, X j⟫ := by
            rw [hXj, projectedPower_diag]
            simp only [H]
            ring
          rw [hdiag]
        rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib]
      simp_rw [hsplit_center, Finset.sum_add_distrib] at htot
      simpa using htot
  have hsix :
      6 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        ∑ l ∈ Finset.univ.filter (fun l => j < l),
          triKernel n k p C ⟪X i, X j⟫ ⟪X i, X l⟫ ⟪X j, X l⟫ =
      3 * ((n : ℝ) * C ^ 2 +
        (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, H ⟪X i, X j⟫) +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j,
          p ⟪X i, X j⟫ * p ⟪X i, X l⟫ *
            projectedPower ⟪X i, X j⟫ ⟪X i, X l⟫ ⟪X j, X l⟫ k) := by
    let F : Fin n → Fin n → Fin n → ℝ := fun i j l =>
      triKernel n k p C ⟪X i, X j⟫ ⟪X i, X l⟫ ⟪X j, X l⟫
    have hF12 (i j l : Fin n) : F i j l = F j i l := by
      simp only [F, real_inner_comm (X i) (X j)]
      exact triKernel_symm_23 n k p C ⟪X i, X j⟫ ⟪X i, X l⟫ ⟪X j, X l⟫
    have hF23 (i j l : Fin n) : F i j l = F i l j := by
      simp only [F, real_inner_comm (X j) (X l)]
      exact triKernel_symm_12 n k p C ⟪X i, X j⟫ ⟪X i, X l⟫ ⟪X j, X l⟫
    rw [← sum_distinct_eq_six_triples F hF12 hF23]
    simp only [F, triKernel]
    simp_rw [Finset.sum_add_distrib]
    have hconst :
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j,
          3 * C ^ 2 / (((n : ℝ) - 1) * (n - 2)) =
        3 * ((n : ℝ) * C ^ 2) := by
      have hcard : ∀ i : Fin n, ∀ j ∈ Finset.univ.erase i,
          ((Finset.univ.erase i).erase j).card = n - 2 := by
        intro i j hj
        rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin]
        omega
      have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
      have hcast1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
      simp_rw [Finset.sum_const, nsmul_eq_mul]
      have hinner (i : Fin n) :
          ∑ j ∈ Finset.univ.erase i,
            (((Finset.univ.erase i).erase j).card : ℝ) * (3 * C ^ 2 / (((n : ℝ) - 1) * (n - 2))) =
          ((n : ℝ) - 1) * (((n : ℝ) - 2) * (3 * C ^ 2 / (((n : ℝ) - 1) * (n - 2)))) := by
        have hs :
            ∑ j ∈ Finset.univ.erase i,
              (((Finset.univ.erase i).erase j).card : ℝ) * (3 * C ^ 2 / (((n : ℝ) - 1) * (n - 2))) =
            ∑ j ∈ Finset.univ.erase i,
              ((n : ℝ) - 2) * (3 * C ^ 2 / (((n : ℝ) - 1) * (n - 2))) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [hcard i j hj, hcast]
        rw [hs, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, hcast1]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [h1ne, h2ne]
    have hHsum :
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j,
          (H ⟪X i, X j⟫ + H ⟪X i, X l⟫ + H ⟪X j, X l⟫) / ((n : ℝ) - 2) =
        3 * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, H ⟪X i, X j⟫ := by
      have hdiv (i j l : Fin n) :
          (H ⟪X i, X j⟫ + H ⟪X i, X l⟫ + H ⟪X j, X l⟫) / ((n : ℝ) - 2) =
          H ⟪X i, X j⟫ / ((n : ℝ) - 2) + H ⟪X i, X l⟫ / ((n : ℝ) - 2) +
            H ⟪X j, X l⟫ / ((n : ℝ) - 2) := by ring
      simp_rw [hdiv, Finset.sum_add_distrib]
      have h1 :
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j,
            H ⟪X i, X j⟫ / ((n : ℝ) - 2) =
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, H ⟪X i, X j⟫ := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
        have hc2 : ((Finset.univ.erase i).erase j).card = n - 2 := by
          rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin]
          omega
        have hcast2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
        rw [Finset.sum_const, nsmul_eq_mul, hc2, hcast2]
        field_simp [h2ne]
      have h2 :
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j,
            H ⟪X i, X l⟫ / ((n : ℝ) - 2) =
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, H ⟪X i, X j⟫ := by
        have hswap := sum_distinct_eq_sum_ite (fun i j l => H ⟪X i, X l⟫ / ((n : ℝ) - 2))
        rw [hswap]
        have hp :
            (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
              if i ≠ j ∧ i ≠ l ∧ j ≠ l then H ⟪X i, X l⟫ / ((n : ℝ) - 2) else 0) =
            ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
              if i ≠ j ∧ i ≠ l ∧ j ≠ l then H ⟪X i, X j⟫ / ((n : ℝ) - 2) else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
          by_cases hc : i ≠ l ∧ i ≠ j ∧ l ≠ j
          · have hc' : i ≠ j ∧ i ≠ l ∧ j ≠ l := ⟨hc.2.1, hc.1, hc.2.2.symm⟩
            simp [hc, hc']
          · have hc' : ¬ (i ≠ j ∧ i ≠ l ∧ j ≠ l) := fun h => hc ⟨h.2.1, h.1, h.2.2.symm⟩
            simp [hc, hc']
        rw [hp, ← sum_distinct_eq_sum_ite]
        exact h1
      have h3 :
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j,
            H ⟪X j, X l⟫ / ((n : ℝ) - 2) =
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, H ⟪X i, X j⟫ := by
        rw [sum_distinct_eq_sum_ite]
        have hp :
            (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
              if i ≠ j ∧ i ≠ l ∧ j ≠ l then H ⟪X j, X l⟫ / ((n : ℝ) - 2) else 0) =
            ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
              if i ≠ j ∧ i ≠ l ∧ j ≠ l then H ⟪X i, X j⟫ / ((n : ℝ) - 2) else 0 :=
          sum_perm3_eq _ _
            { toFun := fun p => (p.2.1, p.2.2, p.1)
              invFun := fun p => (p.2.2, p.1, p.2.1)
              left_inv := fun ⟨_, _, _⟩ => rfl
              right_inv := fun ⟨_, _, _⟩ => rfl }
            fun ⟨i, j, l⟩ => by
              by_cases hc : i ≠ j ∧ i ≠ l ∧ j ≠ l
              · have hc' : j ≠ l ∧ j ≠ i ∧ l ≠ i := ⟨hc.2.2, hc.1.symm, hc.2.1.symm⟩
                simp [hc, hc']
              · have hc' : ¬ (j ≠ l ∧ j ≠ i ∧ l ≠ i) := fun h => hc ⟨h.2.1.symm, h.2.2.symm, h.1⟩
                simp [hc, hc']
        rw [hp, ← sum_distinct_eq_sum_ite]
        exact h1
      rw [h1, h2, h3]
      ring
    have hP2 :
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j,
          p ⟪X i, X j⟫ * p ⟪X j, X l⟫ *
            projectedPower ⟪X i, X j⟫ ⟪X j, X l⟫ ⟪X i, X l⟫ k =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j,
          p ⟪X i, X j⟫ * p ⟪X i, X l⟫ *
            projectedPower ⟪X i, X j⟫ ⟪X i, X l⟫ ⟪X j, X l⟫ k := by
      rw [sum_distinct_eq_sum_ite, sum_distinct_eq_sum_ite]
      exact sum_perm3_eq _ _
        { toFun := fun p => (p.2.1, p.1, p.2.2)
          invFun := fun p => (p.2.1, p.1, p.2.2)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
        fun ⟨i, j, l⟩ => by
          by_cases hc : i ≠ j ∧ i ≠ l ∧ j ≠ l
          · have hc' : j ≠ i ∧ j ≠ l ∧ i ≠ l := ⟨hc.1.symm, hc.2.2, hc.2.1⟩
            simp [hc, hc', real_inner_comm (X i) (X j)]
          · have hc' : ¬ (j ≠ i ∧ j ≠ l ∧ i ≠ l) := fun h => hc ⟨h.1.symm, h.2.2, h.2.1⟩
            simp [hc, hc']
    have hP3 :
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j,
          p ⟪X i, X l⟫ * p ⟪X j, X l⟫ *
            projectedPower ⟪X i, X l⟫ ⟪X j, X l⟫ ⟪X i, X j⟫ k =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j,
          p ⟪X i, X j⟫ * p ⟪X i, X l⟫ *
            projectedPower ⟪X i, X j⟫ ⟪X i, X l⟫ ⟪X j, X l⟫ k := by
      rw [sum_distinct_eq_sum_ite, sum_distinct_eq_sum_ite]
      exact sum_perm3_eq _ _
        { toFun := fun p => (p.2.2, p.1, p.2.1)
          invFun := fun p => (p.2.1, p.2.2, p.1)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
        fun ⟨i, j, l⟩ => by
          by_cases hc : i ≠ j ∧ i ≠ l ∧ j ≠ l
          · have hc' : l ≠ i ∧ l ≠ j ∧ i ≠ j := ⟨hc.2.1.symm, hc.2.2.symm, hc.1⟩
            simp [hc, hc', real_inner_comm (X i) (X l), real_inner_comm (X j) (X l)]
          · have hc' : ¬ (l ≠ i ∧ l ≠ j ∧ i ≠ j) := fun h => hc ⟨h.2.2, h.1.symm, h.2.1.symm⟩
            simp [hc, hc']
    rw [hconst, hHsum, hP2, hP3]
    ring
  linarith [hcore, hsix]

end Sphere.Proofs
