import SphereTasks.Part3
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Operations

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

namespace M308Work

private lemma inner_eq_sum_fin3 (x y : E) : ⟪x, y⟫ = ∑ a : Fin 3, x a * y a := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma span_repr_orthonormal {m : ℕ} (u : Fin m → E) (hu : Orthonormal ℝ u)
    (x : E) (hx : x ∈ Submodule.span ℝ (Set.range u)) :
    x = ∑ a : Fin m, ⟪u a, x⟫ • u a := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a, rfl⟩
    rw [Finset.sum_eq_single a]
    · rw [orthonormal_iff_ite.mp hu a a]
      simp
    · intro b _ hba
      rw [orthonormal_iff_ite.mp hu b a]
      simp [hba]
    · simp
  · simp
  · intro x y _ _ ihx ihy
    simp_rw [inner_add_right, add_smul, Finset.sum_add_distrib]
    conv_lhs => rw [ihx, ihy]
  · intro r x _ ihx
    simp_rw [inner_smul_right, mul_smul, ← Finset.smul_sum]
    conv_lhs => rw [ihx]

private lemma norm_sq_of_mem_span {m : ℕ} (u : Fin m → E) (hu : Orthonormal ℝ u)
    (x : E) (hx : x ∈ Submodule.span ℝ (Set.range u)) :
    ‖x‖ ^ 2 = ∑ a : Fin m, ⟪x, u a⟫ ^ 2 := by
  have hrep := span_repr_orthonormal u hu x hx
  have hl : ⟪∑ a : Fin m, ⟪u a, x⟫ • u a, x⟫ = ∑ a : Fin m, ⟪x, u a⟫ ^ 2 := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [inner_smul_left, conj_trivial, real_inner_comm (u a) x, sq]
  calc ‖x‖ ^ 2 = ⟪x, x⟫ := (real_inner_self_eq_norm_sq x).symm
    _ = ⟪∑ a : Fin m, ⟪u a, x⟫ • u a, x⟫ := congrArg (fun y : E => ⟪y, x⟫) hrep
    _ = ∑ a : Fin m, ⟪x, u a⟫ ^ 2 := hl

private lemma eq_of_coords_eq {m : ℕ} (u : Fin m → E) (hu : Orthonormal ℝ u)
    {x y : E} (hx : x ∈ Submodule.span ℝ (Set.range u)) (hy : y ∈ Submodule.span ℝ (Set.range u))
    (hcoord : ∀ a : Fin m, ⟪x, u a⟫ = ⟪y, u a⟫) : x = y := by
  rw [span_repr_orthonormal u hu x hx, span_repr_orthonormal u hu y hy]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [real_inner_comm x (u a), real_inner_comm y (u a), hcoord a]

private lemma card_sphere_roots_le {m : ℕ} (hm : 2 * m < 7)
    (u : Fin m → E) (hu : Orthonormal ℝ u) (lam beta : Fin m → ℝ)
    (X : Points 7) (hunit : UnitPoints X) (hinj : Function.Injective X)
    (hspan : ∀ i : Fin 7, X i ∈ Submodule.span ℝ (Set.range u))
    (hpair : Pairwise (fun a b => lam a ≠ lam b))
    (heq : ∀ i : Fin 7, ∃ t : ℝ, ∀ a : Fin m, (t - lam a) * ⟪X i, u a⟫ = beta a) :
    False := by
  let t : Fin 7 → ℝ := fun i => Classical.choose (heq i)
  have ht (i : Fin 7) (a : Fin m) : (t i - lam a) * ⟪X i, u a⟫ = beta a :=
    Classical.choose_spec (heq i) a
  let S_good : Finset (Fin 7) := Finset.univ.filter (fun i => ∀ a : Fin m, t i ≠ lam a)
  let K : Finset (Fin m) := Finset.univ.filter (fun a => beta a ≠ 0)
  let S_hit : Fin m → Finset (Fin 7) := fun a => Finset.univ.filter (fun i => t i = lam a)
  have hcover : Finset.univ ⊆ S_good ∪ (Finset.univ \ K).biUnion S_hit := by
    intro i _
    rw [Finset.mem_union]
    by_cases hall : ∀ a : Fin m, t i ≠ lam a
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hall⟩)
    · push Not at hall
      obtain ⟨a, ha⟩ := hall
      right
      rw [Finset.mem_biUnion]
      refine ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, ha⟩⟩
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
      have hta := ht i a
      rw [ha, sub_self, zero_mul] at hta
      exact hta.symm
  have hS_good_inj : Set.InjOn t S_good := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_filter] at hi hj
    refine hinj (eq_of_coords_eq u hu (hspan i) (hspan j) fun a => ?_)
    have hti := ht i a
    have htj := ht j a
    have hnz : t i - lam a ≠ 0 := sub_ne_zero.mpr (hi.2 a)
    rw [← hij] at htj
    exact mul_left_cancel₀ hnz (hti.trans htj.symm)
  have hS_hit_le (a : Fin m) : (S_hit a).card ≤ 2 := by
    by_contra hgt
    have h2 : 2 < (S_hit a).card := Nat.lt_of_not_le hgt
    obtain ⟨i1, hi1, i2, hi2, i3, hi3, h12, h13, h23⟩ := Finset.two_lt_card.mp h2
    have hti1 : t i1 = lam a := (Finset.mem_filter.mp hi1).2
    have hti2 : t i2 = lam a := (Finset.mem_filter.mp hi2).2
    have hti3 : t i3 = lam a := (Finset.mem_filter.mp hi3).2
    have hother (i j : Fin 7) (hi : t i = lam a) (hj : t j = lam a) (b : Fin m) (hba : b ≠ a) :
        ⟪X i, u b⟫ = ⟪X j, u b⟫ := by
      have hne : lam a - lam b ≠ 0 := sub_ne_zero.mpr (hpair hba.symm)
      have hi' := ht i b
      have hj' := ht j b
      rw [hi] at hi'
      rw [hj] at hj'
      exact mul_left_cancel₀ hne (hi'.trans hj'.symm)
    have hsq (i j : Fin 7) (hi : t i = lam a) (hj : t j = lam a) :
        ⟪X i, u a⟫ ^ 2 = ⟪X j, u a⟫ ^ 2 := by
      have hni := norm_sq_of_mem_span u hu (X i) (hspan i)
      have hnj := norm_sq_of_mem_span u hu (X j) (hspan j)
      rw [hunit i, one_pow] at hni
      rw [hunit j, one_pow] at hnj
      have hsplit (k : Fin 7) :
          ∑ b : Fin m, ⟪X k, u b⟫ ^ 2 =
            ⟪X k, u a⟫ ^ 2 + ∑ b ∈ Finset.univ.erase a, ⟪X k, u b⟫ ^ 2 :=
        (Finset.add_sum_erase Finset.univ (fun b => ⟪X k, u b⟫ ^ 2) (Finset.mem_univ a)).symm
      rw [hsplit i] at hni
      rw [hsplit j] at hnj
      have heq_rest :
          ∑ b ∈ Finset.univ.erase a, ⟪X i, u b⟫ ^ 2 =
            ∑ b ∈ Finset.univ.erase a, ⟪X j, u b⟫ ^ 2 := by
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [hother i j hi hj b (Finset.ne_of_mem_erase hb)]
      linarith
    have hs12 := sq_eq_sq_iff_eq_or_eq_neg.mp (hsq i1 i2 hti1 hti2)
    have hs13 := sq_eq_sq_iff_eq_or_eq_neg.mp (hsq i1 i3 hti1 hti3)
    have hs23 := sq_eq_sq_iff_eq_or_eq_neg.mp (hsq i2 i3 hti2 hti3)
    have step (i j : Fin 7) (hi : t i = lam a) (hj : t j = lam a)
        (ha_eq : ⟪X i, u a⟫ = ⟪X j, u a⟫) : i = j := by
      refine hinj (eq_of_coords_eq u hu (hspan i) (hspan j) fun b => ?_)
      by_cases hba : b = a
      · subst hba; exact ha_eq
      · exact hother i j hi hj b hba
    rcases hs12 with heq12 | heqn12
    · exact h12 (step i1 i2 hti1 hti2 heq12)
    · rcases hs13 with heq13 | heqn13
      · exact h13 (step i1 i3 hti1 hti3 heq13)
      · have heq23 : ⟪X i2, u a⟫ = ⟪X i3, u a⟫ := by linarith
        exact h23 (step i2 i3 hti2 hti3 heq23)
  let Q : Polynomial ℝ := ∏ a ∈ K, (Polynomial.X - Polynomial.C (lam a)) ^ 2
  let R : Polynomial ℝ :=
    ∑ a ∈ K, Polynomial.C (beta a ^ 2) * ∏ b ∈ K.erase a, (Polynomial.X - Polynomial.C (lam b)) ^ 2
  let P : Polynomial ℝ := Q - R
  have hQ_monic : Q.Monic :=
    Polynomial.monic_prod_of_monic K _ fun a _ => (Polynomial.monic_X_sub_C (lam a)).pow 2
  have hQ_deg : Q.natDegree = 2 * K.card := by
    have hprod := Polynomial.natDegree_prod_of_monic K
      (fun a => (Polynomial.X - Polynomial.C (lam a)) ^ 2)
      (fun a _ => (Polynomial.monic_X_sub_C (lam a)).pow 2)
    rw [hprod]
    have hdeg (a : Fin m) : ((Polynomial.X - Polynomial.C (lam a)) ^ 2).natDegree = 2 := by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    simp_rw [hdeg, Finset.sum_const, smul_eq_mul]
    ring
  have hP_ne_and_deg : P ≠ 0 ∧ P.natDegree = 2 * K.card := by
    by_cases hK : K = ∅
    · have hQ1 : Q = 1 := by simp [Q, hK]
      have hR0 : R = 0 := by simp [R, hK]
      have hP1 : P = 1 := by simp [P, hQ1, hR0]
      simp [hP1, hK]
    · have hK_ne : K.Nonempty := Finset.nonempty_iff_ne_empty.mpr hK
      have hR_le : R.natDegree ≤ 2 * (K.card - 1) := by
        refine (Polynomial.natDegree_sum_le K _).trans (Finset.sup_le fun a ha => ?_)
        calc
          (Polynomial.C (beta a ^ 2) * ∏ b ∈ K.erase a, (Polynomial.X - Polynomial.C (lam b)) ^ 2).natDegree ≤
              (Polynomial.C (beta a ^ 2)).natDegree +
                (∏ b ∈ K.erase a, (Polynomial.X - Polynomial.C (lam b)) ^ 2).natDegree :=
            Polynomial.natDegree_mul_le
          _ = 0 + (∏ b ∈ K.erase a, (Polynomial.X - Polynomial.C (lam b)) ^ 2).natDegree := by
            rw [Polynomial.natDegree_C]
          _ ≤ ∑ b ∈ K.erase a, ((Polynomial.X - Polynomial.C (lam b)) ^ 2).natDegree := by
            rw [zero_add]
            exact Polynomial.natDegree_prod_le _ _
          _ = 2 * (K.card - 1) := by
            have hdeg (b : Fin m) : ((Polynomial.X - Polynomial.C (lam b)) ^ 2).natDegree = 2 := by
              rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
            simp_rw [hdeg, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem ha]
            ring
      have hR_lt : R.natDegree < Q.natDegree := by
        rw [hQ_deg]
        have hpos : 0 < K.card := hK_ne.card_pos
        omega
      have hP_deg : P.natDegree = Q.natDegree := Polynomial.natDegree_sub_eq_left_of_natDegree_lt hR_lt
      have hP_monic : P.Monic := by
        by_cases hR0 : R = 0
        · simp [P, hR0, hQ_monic]
        · have hdeg_lt : R.degree < Q.degree := by
            rw [Polynomial.degree_eq_natDegree hR0, Polynomial.degree_eq_natDegree hQ_monic.ne_zero]
            exact WithBot.coe_lt_coe.mpr hR_lt
          exact hQ_monic.sub_of_left hdeg_lt
      exact ⟨hP_monic.ne_zero, hP_deg.trans hQ_deg⟩
  have heval_zero : ∀ i ∈ S_good, P.eval (t i) = 0 := by
    intro i hi
    have hi_good := (Finset.mem_filter.mp hi).2
    have hzero_off : ∀ a : Fin m, a ∉ K → ⟪X i, u a⟫ = 0 := by
      intro a ha
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at ha
      have hta := ht i a
      rw [ha] at hta
      exact (mul_eq_zero.mp hta).resolve_left (sub_ne_zero.mpr (hi_good a))
    have hnormK : ∑ a ∈ K, ⟪X i, u a⟫ ^ 2 = 1 := by
      have hns := norm_sq_of_mem_span u hu (X i) (hspan i)
      rw [hunit i, one_pow] at hns
      have hsplit : ∑ a : Fin m, ⟪X i, u a⟫ ^ 2 = ∑ a ∈ K, ⟪X i, u a⟫ ^ 2 := by
        refine (Finset.sum_subset (Finset.subset_univ K) fun a _ ha => ?_).symm
        rw [hzero_off a ha]
        norm_num
      linarith
    have hQeval : Q.eval (t i) = ∏ a ∈ K, (t i - lam a) ^ 2 := by
      simp [Q, Polynomial.eval_prod]
    have hReval : R.eval (t i) = ∑ a ∈ K, beta a ^ 2 * ∏ b ∈ K.erase a, (t i - lam b) ^ 2 := by
      have hevalC (c : ℝ) : (Polynomial.evalRingHom (t i)) (Polynomial.C c) = c := Polynomial.eval_C
      have hevalLin (c : ℝ) :
          (Polynomial.evalRingHom (t i)) (Polynomial.X - Polynomial.C c) = t i - c := by
        simp
      change (Polynomial.evalRingHom (t i)) R = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, hevalC, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun b _ => ?_
      rw [map_pow, hevalLin]
    have hReval2 : R.eval (t i) = (∑ a ∈ K, ⟪X i, u a⟫ ^ 2) * ∏ b ∈ K, (t i - lam b) ^ 2 := by
      rw [hReval, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hmul : ∏ b ∈ K, (t i - lam b) ^ 2 =
          (t i - lam a) ^ 2 * ∏ b ∈ K.erase a, (t i - lam b) ^ 2 :=
        (Finset.mul_prod_erase K (fun b => (t i - lam b) ^ 2) ha).symm
      rw [hmul, ← ht i a]
      ring
    rw [hnormK, one_mul] at hReval2
    simp only [P, Polynomial.eval_sub]
    rw [hQeval, hReval2, sub_self]
  have hS_good_le : S_good.card ≤ 2 * K.card := by
    have himg : (S_good.image t).card ≤ P.roots.card := by
      have hsub : S_good.image t ⊆ P.roots.toFinset := by
        intro r hr
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne_and_deg.1).mpr (heval_zero i hi))
      exact (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le P.roots)
    rw [Finset.card_image_of_injOn hS_good_inj] at himg
    exact himg.trans ((Polynomial.card_roots' P).trans hP_ne_and_deg.2.le)
  have h7 : 7 ≤ 2 * K.card + 2 * (Finset.univ \ K).card := by
    calc
      7 = (Finset.univ : Finset (Fin 7)).card := (Fintype.card_fin 7).symm
      _ ≤ (S_good ∪ (Finset.univ \ K).biUnion S_hit).card := Finset.card_le_card hcover
      _ ≤ S_good.card + ((Finset.univ \ K).biUnion S_hit).card := Finset.card_union_le _ _
      _ ≤ 2 * K.card + ∑ a ∈ Finset.univ \ K, (S_hit a).card :=
        Nat.add_le_add hS_good_le Finset.card_biUnion_le
      _ ≤ 2 * K.card + ∑ _a ∈ Finset.univ \ K, 2 :=
        Nat.add_le_add_left (Finset.sum_le_sum fun a _ => hS_hit_le a) _
      _ = 2 * K.card + 2 * (Finset.univ \ K).card := by
        simp [Nat.mul_comm]
  have hsumK : K.card + (Finset.univ \ K).card = m := by
    have := Finset.card_sdiff_add_card_inter Finset.univ K
    rw [Finset.univ_inter, add_comm] at this
    simpa using this
  omega

end M308Work
open M308Work

theorem verifiedM308 : M308 := by
  intro X A bvec hconfig ⟨hAsym, hAtr⟩ hne hstat
  have hinj := hconfig.1
  have hunit := hconfig.2
  let Am : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of A
  have hAm : Am.IsHermitian := by ext i j; exact hAsym j i
  let Um : Matrix (Fin 3) (Fin 3) ℝ := (hAm.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  let lam : Fin 3 → ℝ := hAm.eigenvalues
  have hU_star : star Um = Um.transpose := by
    ext i j
    simp [Matrix.star_apply, Matrix.transpose_apply]
  have hU_mem := hAm.eigenvectorUnitary.prop
  rw [Matrix.mem_unitaryGroup_iff'] at hU_mem
  have hU_left : Um.transpose * Um = 1 := by simpa [Um, hU_star] using hU_mem
  have hspec : Am = Um * Matrix.diagonal lam * Um.transpose := by
    have h := hAm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    have hmu : RCLike.ofReal ∘ lam = lam := by funext k; simp
    rw [hmu] at h
    change Am = Um * Matrix.diagonal lam * star Um at h
    rwa [hU_star] at h
  have hU_ortho : ∀ k l : Fin 3, ∑ i : Fin 3, Um i k * Um i l = if k = l then 1 else 0 := by
    intro k l
    have h := congrArg (fun Z : Matrix (Fin 3) (Fin 3) ℝ => Z k l) hU_left
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have hA_entry (i j : Fin 3) : A i j = ∑ k : Fin 3, lam k * Um i k * Um j k := by
    have h := congrArg (fun Z : Matrix (Fin 3) (Fin 3) ℝ => Z i j) hspec
    change A i j = ((Um * Matrix.diagonal lam) * Um.transpose) i j at h
    rw [h, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · rw [Matrix.diagonal_apply_eq, Matrix.transpose_apply]; ring
    · intro l _ hl; rw [Matrix.diagonal_apply_ne _ hl, mul_zero]
    · simp
  have hlam_sum : lam 0 + lam 1 + lam 2 = 0 := by
    have htr : ∑ i : Fin 3, A i i = ∑ k : Fin 3, lam k := by
      simp_rw [hA_entry]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : (∑ i : Fin 3, lam k * Um i k * Um i k) = lam k * ∑ i : Fin 3, Um i k * Um i k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hk, hU_ortho k k]
      simp
    rw [hAtr] at htr
    rw [← Fin.sum_univ_three]
    exact htr.symm
  let u : Fin 3 → E := fun k => WithLp.toLp 2 (fun i : Fin 3 => Um i k)
  have hu_ortho : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    intro k l
    rw [inner_eq_sum_fin3]
    exact hU_ortho k l
  have hu_span : ∀ x : E, x ∈ Submodule.span ℝ (Set.range u) := by
    intro x
    have hfull : Submodule.span ℝ (Set.range u) = ⊤ := by
      have hli := hu_ortho.linearIndependent
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin]
    rw [hfull]
    trivial
  have hqact_eigen (k : Fin 3) (x : E) : ⟪qact A x, u k⟫ = lam k * ⟪x, u k⟫ := by
    have hcoord (y : E) (a : Fin 3) : (qact A y).ofLp a = ∑ b : Fin 3, A a b * y.ofLp b := rfl
    calc
      ⟪qact A x, u k⟫ = ∑ a : Fin 3, (∑ b : Fin 3, A a b * x b) * Um a k := by
        rw [inner_eq_sum_fin3]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hcoord x a]
      _ = ∑ a : Fin 3, ∑ l : Fin 3, ∑ b : Fin 3, lam l * Um a l * Um b l * x b * Um a k := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        trans ∑ b : Fin 3, ∑ l : Fin 3, lam l * Um a l * Um b l * x b * Um a k
        · refine Finset.sum_congr rfl fun b _ => ?_
          rw [hA_entry a b]
          simp only [Finset.sum_mul]
        · exact Finset.sum_comm
      _ = ∑ l : Fin 3, lam l * (∑ b : Fin 3, x b * Um b l) * (∑ a : Fin 3, Um a l * Um a k) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hl (a : Fin 3) :
            (∑ b : Fin 3, lam l * Um a l * Um b l * x b * Um a k) =
              lam l * (∑ b : Fin 3, x b * Um b l) * (Um a l * Um a k) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => by ring
        simp_rw [hl, ← Finset.mul_sum]
      _ = lam k * ⟪x, u k⟫ := by
        rw [Finset.sum_eq_single k]
        · rw [hU_ortho k k]
          simp only [↓reduceIte, mul_one]
          congr 1
          rw [inner_eq_sum_fin3]
        · intro l _ hlk
          rw [hU_ortho l k]
          simp only [hlk, ↓reduceIte, mul_zero]
        · simp
  have heq_coord : ∀ i : Fin 7, ∃ t : ℝ, ∀ k : Fin 3, (t - lam k) * ⟪X i, u k⟫ = ⟪bvec, u k⟫ := by
    intro i
    obtain ⟨t, ht⟩ := hstat i
    refine ⟨t, fun k => ?_⟩
    have hk := congrArg (fun y : E => ⟪y, u k⟫) ht
    rw [inner_add_left, hqact_eigen k (X i), inner_smul_left, conj_trivial] at hk
    linarith
  have hu_norm (k : Fin 3) : ‖u k‖ = 1 := by
    have h := (orthonormal_iff_ite.mp hu_ortho) k k
    simp only [↓reduceIte, real_inner_self_eq_norm_sq] at h
    exact (sq_eq_one_iff.mp h).resolve_right (by linarith [norm_nonneg (u k)])
  have handle_pair :
      ∀ (a b c : Fin 3), a ≠ b → c ≠ a → c ≠ b → lam a = lam b → lam c ≠ lam a →
        ∃ e z, ‖e‖ = 1 ∧ ∀ (i : Fin 7), X i = e ∨ X i = -e ∨ ⟪X i, e⟫ = z := by
    intro a b c hab hca hcb hle hdiff
    have hsum_3 (f : Fin 3 → E) : ∑ k : Fin 3, f k = f a + f b + f c := by
      have hfin : (Finset.univ : Finset (Fin 3)) = {a, b, c} := by
        fin_cases a <;> fin_cases b <;> fin_cases c <;>
          first | exact absurd rfl hab | exact absurd rfl hca | exact absurd rfl hcb | decide
      rw [hfin, Finset.sum_insert (by simp [hab, hca.symm]),
        Finset.sum_insert (by simp [hcb.symm]), Finset.sum_singleton]
      abel
    have hrep3 (x : E) : x = ⟪x, u a⟫ • u a + ⟪x, u b⟫ • u b + ⟪x, u c⟫ • u c := by
      have h := span_repr_orthonormal u hu_ortho x (hu_span x)
      rw [hsum_3] at h
      conv_lhs => rw [h]
      simp only [real_inner_comm]
    let ba : ℝ := ⟪bvec, u a⟫
    let bb : ℝ := ⟪bvec, u b⟫
    let w : E := ba • u a + bb • u b
    have hw_norm_sq : ‖w‖ ^ 2 = ba ^ 2 + bb ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [w, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
        orthonormal_iff_ite.mp hu_ortho, hab, hab.symm, ↓reduceIte]
      ring
    by_cases hw : w = 0
    · have hua_ua : ⟪u a, u a⟫ = 1 := by
        have h := (orthonormal_iff_ite.mp hu_ortho) a a; simpa using h
      have hub_ub : ⟪u b, u b⟫ = 1 := by
        have h := (orthonormal_iff_ite.mp hu_ortho) b b; simpa using h
      have hua_ub : ⟪u a, u b⟫ = 0 := by
        have h := (orthonormal_iff_ite.mp hu_ortho) a b; simpa [hab] using h
      have hub_ua : ⟪u b, u a⟫ = 0 := by rw [real_inner_comm, hua_ub]
      have hba0 : ba = 0 := by
        have h := congrArg (fun y : E => ⟪y, u a⟫) hw
        rw [inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial,
          hua_ua, hub_ua, inner_zero_left] at h
        linarith
      have hbb0 : bb = 0 := by
        have h := congrArg (fun y : E => ⟪y, u b⟫) hw
        rw [inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial,
          hua_ub, hub_ub, inner_zero_left] at h
        linarith
      have huc_norm : ‖u c‖ = 1 := hu_norm c
      refine ⟨u c, ⟪bvec, u c⟫ / (lam a - lam c), huc_norm, fun i => ?_⟩
      obtain ⟨t, ht⟩ := heq_coord i
      by_cases hta : t = lam a
      · right; right
        have htc := ht c
        rw [hta] at htc
        have hnz : lam a - lam c ≠ 0 := sub_ne_zero.mpr hdiff.symm
        exact eq_div_of_mul_eq hnz (by linarith [htc])
      · have hxa0 : ⟪X i, u a⟫ = 0 := by
          have h := ht a
          rw [show ⟪bvec, u a⟫ = ba from rfl, hba0] at h
          exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hta)
        have hxb0 : ⟪X i, u b⟫ = 0 := by
          have h := ht b
          rw [show ⟪bvec, u b⟫ = bb from rfl, hbb0, ← hle] at h
          exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hta)
        have hXi : X i = ⟪X i, u c⟫ • u c := by
          conv_lhs => rw [hrep3 (X i), hxa0, hxb0]
          simp
        have hns : ⟪X i, u c⟫ ^ 2 = 1 := by
          have h := congrArg (fun y : E => ‖y‖ ^ 2) hXi
          rw [hunit i, one_pow, norm_smul, Real.norm_eq_abs, huc_norm, mul_one, sq_abs] at h
          exact h.symm
        rcases sq_eq_one_iff.mp hns with hc1 | hcn1
        · left; rw [hXi, hc1, one_smul]
        · right; left; rw [hXi, hcn1, neg_one_smul]
    · exfalso
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have hw_ne : ‖w‖ ≠ 0 := hw_pos.ne'
      have hba_bb_pos : 0 < ba ^ 2 + bb ^ 2 := by rw [← hw_norm_sq]; positivity
      let e' : E := ‖w‖⁻¹ • w
      let u2 : Fin 2 → E := ![e', u c]
      have he'_inner_uc : ⟪e', u c⟫ = 0 := by
        simp only [e', w, inner_smul_left, inner_add_left, conj_trivial,
          orthonormal_iff_ite.mp hu_ortho, hca.symm, hcb.symm, ↓reduceIte, mul_zero, add_zero]
      have he'_norm : ‖e'‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw_ne]
      have hu2_ortho : Orthonormal ℝ u2 := by
        rw [orthonormal_iff_ite]
        intro p q
        fin_cases p <;> fin_cases q
        · change ⟪e', e'⟫ = 1
          rw [real_inner_self_eq_norm_sq, he'_norm, one_pow]
        · change ⟪e', u c⟫ = 0
          exact he'_inner_uc
        · change ⟪u c, e'⟫ = 0
          rw [real_inner_comm]
          exact he'_inner_uc
        · change ⟪u c, u c⟫ = 1
          rw [real_inner_self_eq_norm_sq, hu_norm c, one_pow]
      have hspan2 : ∀ i : Fin 7, X i ∈ Submodule.span ℝ (Set.range u2) := by
        intro i
        obtain ⟨t, ht⟩ := heq_coord i
        have ht_ne : t ≠ lam a := by
          intro hta
          have h1 := ht a
          have h2 := ht b
          rw [hta, sub_self, zero_mul] at h1
          rw [hta, hle, sub_self, zero_mul] at h2
          apply hw
          simp only [w, ba, bb, ← h1, ← h2, zero_smul, add_zero]
        have horth : (-bb) * ⟪X i, u a⟫ + ba * ⟪X i, u b⟫ = 0 := by
          have h1 := ht a
          have h2 := ht b
          rw [← hle] at h2
          have hprod : (t - lam a) * ((-bb) * ⟪X i, u a⟫ + ba * ⟪X i, u b⟫) = 0 := by
            calc (t - lam a) * ((-bb) * ⟪X i, u a⟫ + ba * ⟪X i, u b⟫) =
                (-bb) * ((t - lam a) * ⟪X i, u a⟫) + ba * ((t - lam a) * ⟪X i, u b⟫) := by ring
              _ = (-bb) * ba + ba * bb := by rw [h1, h2]
              _ = 0 := by ring
          exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr ht_ne)
        have hproj_ab :
            ⟪X i, u a⟫ • u a + ⟪X i, u b⟫ • u b = ⟪X i, e'⟫ • e' := by
          have hinner_e' : ⟪X i, e'⟫ = ‖w‖⁻¹ * (ba * ⟪X i, u a⟫ + bb * ⟪X i, u b⟫) := by
            simp only [e', w, inner_smul_right, inner_add_right, ba, bb]
          rw [hinner_e']
          have hwnv : ‖w‖⁻¹ * ‖w‖⁻¹ = (ba ^ 2 + bb ^ 2)⁻¹ := by
            rw [← sq, inv_pow, hw_norm_sq]
          have hcoef_a : ‖w‖⁻¹ * (ba * ⟪X i, u a⟫ + bb * ⟪X i, u b⟫) * (‖w‖⁻¹ * ba) = ⟪X i, u a⟫ := by
            calc ‖w‖⁻¹ * (ba * ⟪X i, u a⟫ + bb * ⟪X i, u b⟫) * (‖w‖⁻¹ * ba) =
                (‖w‖⁻¹ * ‖w‖⁻¹) * (ba * (ba * ⟪X i, u a⟫ + bb * ⟪X i, u b⟫)) := by ring
              _ = (ba ^ 2 + bb ^ 2)⁻¹ * ((ba ^ 2 + bb ^ 2) * ⟪X i, u a⟫ + bb * ((-bb) * ⟪X i, u a⟫ + ba * ⟪X i, u b⟫)) := by
                rw [hwnv]; congr 1; ring
              _ = (ba ^ 2 + bb ^ 2)⁻¹ * ((ba ^ 2 + bb ^ 2) * ⟪X i, u a⟫) := by rw [horth, mul_zero, add_zero]
              _ = ⟪X i, u a⟫ := inv_mul_cancel_left₀ hba_bb_pos.ne' _
          have hcoef_b : ‖w‖⁻¹ * (ba * ⟪X i, u a⟫ + bb * ⟪X i, u b⟫) * (‖w‖⁻¹ * bb) = ⟪X i, u b⟫ := by
            calc ‖w‖⁻¹ * (ba * ⟪X i, u a⟫ + bb * ⟪X i, u b⟫) * (‖w‖⁻¹ * bb) =
                (‖w‖⁻¹ * ‖w‖⁻¹) * (bb * (ba * ⟪X i, u a⟫ + bb * ⟪X i, u b⟫)) := by ring
              _ = (ba ^ 2 + bb ^ 2)⁻¹ * ((ba ^ 2 + bb ^ 2) * ⟪X i, u b⟫ - ba * ((-bb) * ⟪X i, u a⟫ + ba * ⟪X i, u b⟫)) := by
                rw [hwnv]; congr 1; ring
              _ = (ba ^ 2 + bb ^ 2)⁻¹ * ((ba ^ 2 + bb ^ 2) * ⟪X i, u b⟫) := by rw [horth, mul_zero, sub_zero]
              _ = ⟪X i, u b⟫ := inv_mul_cancel_left₀ hba_bb_pos.ne' _
          let s : ℝ := ‖w‖⁻¹ * (ba * ⟪X i, u a⟫ + bb * ⟪X i, u b⟫)
          calc
            ⟪X i, u a⟫ • u a + ⟪X i, u b⟫ • u b =
                (s * (‖w‖⁻¹ * ba)) • u a + (s * (‖w‖⁻¹ * bb)) • u b := by
              rw [hcoef_a, hcoef_b]
            _ = s • (‖w‖⁻¹ • (ba • u a + bb • u b)) := by
              simp only [smul_add, smul_smul]
        have hXi2 : X i = ⟪X i, e'⟫ • e' + ⟪X i, u c⟫ • u c := by
          conv_lhs => rw [hrep3 (X i), hproj_ab]
        rw [hXi2]
        refine Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
      have heq2 : ∀ i : Fin 7, ∃ t : ℝ, ∀ k : Fin 2, (t - ![lam a, lam c] k) * ⟪X i, u2 k⟫ = ![‖w‖, ⟪bvec, u c⟫] k := by
        intro i
        obtain ⟨t, ht⟩ := heq_coord i
        refine ⟨t, fun k => ?_⟩
        fin_cases k
        · change (t - lam a) * ⟪X i, e'⟫ = ‖w‖
          simp only [e', w, inner_smul_right, inner_add_right]
          have h1 := ht a
          have h2 := ht b
          rw [← hle] at h2
          calc
            (t - lam a) * (‖w‖⁻¹ * (ba * ⟪X i, u a⟫ + bb * ⟪X i, u b⟫)) =
                ‖w‖⁻¹ * (ba * ((t - lam a) * ⟪X i, u a⟫) + bb * ((t - lam a) * ⟪X i, u b⟫)) := by ring
            _ = ‖w‖⁻¹ * (ba ^ 2 + bb ^ 2) := by rw [h1, h2]; ring
            _ = ‖w‖⁻¹ * ‖w‖ ^ 2 := by rw [hw_norm_sq]
            _ = ‖w‖ := by rw [sq, ← mul_assoc, inv_mul_cancel₀ hw_ne, one_mul]
        · exact ht c
      have hpair2 : Pairwise (fun p q : Fin 2 => ![lam a, lam c] p ≠ ![lam a, lam c] q) := by
        intro p q hpq
        fin_cases p <;> fin_cases q <;> simp at hpq ⊢ <;> first | exact hdiff.symm | exact hdiff
      exact card_sphere_roots_le (by decide) u2 hu2_ortho ![lam a, lam c] ![‖w‖, ⟪bvec, u c⟫]
        X hunit hinj hspan2 hpair2 heq2
  by_cases h01 : lam 0 = lam 1
  · by_cases h12 : lam 1 = lam 2
    · have hlam0 : ∀ k : Fin 3, lam k = 0 := by
        intro k
        rcases (fun m : Fin 3 => by fin_cases m <;> simp : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2) k
          with rfl | rfl | rfl <;> linarith
      have hA0 : A = 0 := by
        funext i j
        rw [hA_entry i j]
        exact Finset.sum_eq_zero fun k _ => by rw [hlam0 k, zero_mul, zero_mul]
      have hb_ne : bvec ≠ 0 := hne.resolve_left (not_not.mpr hA0)
      have hb_norm : ‖bvec‖ ≠ 0 := norm_ne_zero_iff.mpr hb_ne
      let e : E := ‖bvec‖⁻¹ • bvec
      have he : ‖e‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hb_norm]
      refine ⟨e, 0, he, fun i => ?_⟩
      obtain ⟨t, ht⟩ := hstat i
      have hq0 : qact A (X i) = 0 := by
        ext a
        change ∑ b : Fin 3, A a b * X i b = (0 : E) a
        rw [hA0, PiLp.zero_apply]
        simp
      rw [hq0, zero_add] at ht
      have hnt : ‖bvec‖ = |t| := by
        calc ‖bvec‖ = ‖t • X i‖ := by rw [ht]
          _ = |t| * ‖X i‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ = |t| := by rw [hunit i, mul_one]
      have ht_cases : t = ‖bvec‖ ∨ t = -‖bvec‖ := abs_eq (norm_nonneg bvec) |>.mp hnt.symm
      rcases ht_cases with ht_pos | ht_neg
      · left
        calc X i = t⁻¹ • (t • X i) := by rw [inv_smul_smul₀ (by linarith [norm_pos_iff.mpr hb_ne])]
          _ = ‖bvec‖⁻¹ • bvec := by rw [← ht, ht_pos]
      · right; left
        calc X i = t⁻¹ • (t • X i) := by rw [inv_smul_smul₀ (by linarith [norm_pos_iff.mpr hb_ne])]
          _ = -(‖bvec‖⁻¹ • bvec) := by rw [← ht, ht_neg, inv_neg, neg_smul]
    · exact handle_pair 0 1 2 (by decide) (by decide) (by decide) h01 (by rw [h01]; exact Ne.symm h12)
  · by_cases h02 : lam 0 = lam 2
    · exact handle_pair 0 2 1 (by decide) (by decide) (by decide) h02 (Ne.symm h01)
    · by_cases h12 : lam 1 = lam 2
      · exact handle_pair 1 2 0 (by decide) (by decide) (by decide) h12 h01
      · exfalso
        have hpair3 : Pairwise (fun p q : Fin 3 => lam p ≠ lam q) := by
          intro p q hpq
          fin_cases p <;> fin_cases q <;> simp at hpq ⊢ <;>
            first | exact h01 | exact Ne.symm h01 | exact h02 | exact Ne.symm h02 |
              exact h12 | exact Ne.symm h12
        exact card_sphere_roots_le (by decide) u hu_ortho lam (fun k => ⟪bvec, u k⟫)
          X hunit hinj (fun i => hu_span (X i)) hpair3 heq_coord

end Sphere.Proofs
