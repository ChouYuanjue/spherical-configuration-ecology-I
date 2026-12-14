import SphereTasks.Part6

namespace Sphere.Work.M605

open scoped RealInnerProductSpace BigOperators
open Sphere.Tasks

lemma dot_gram_nonneg {a b c : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    {t : ℝ} (ht_lo : -(1 : ℝ) < ⟪b, c⟫) (ht_hi : ⟪b, c⟫ < 1) (ht : t = ⟪b, c⟫) :
    0 ≤ 1 - ⟪a, b⟫ ^ 2 - ⟪a, c⟫ ^ 2 - t ^ 2 + 2 * ⟪a, b⟫ * ⟪a, c⟫ * t := by
  subst ht
  set u := ⟪a, b⟫
  set v := ⟪a, c⟫
  set t := ⟪b, c⟫
  let P : E := (1 - t ^ 2) • a + (v * t - u) • b + (u * t - v) • c
  have hP_nn : 0 ≤ ⟪P, P⟫ := by rw [real_inner_self_eq_norm_sq]; exact sq_nonneg _
  have ha1 : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
  have hb1 : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
  have hc1 : ⟪c, c⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hc, one_pow]
  have hu' : ⟪b, a⟫ = u := (real_inner_comm b a).symm
  have hv' : ⟪c, a⟫ = v := (real_inner_comm c a).symm
  have ht' : ⟪c, b⟫ = t := (real_inner_comm c b).symm
  have hP_eq : ⟪P, P⟫ = (1 - t ^ 2) * (1 - u ^ 2 - v ^ 2 - t ^ 2 + 2 * u * v * t) := by
    simp only [P, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, ha1, hb1, hc1, hu', hv', ht']
    dsimp [u, v, t]
    ring
  rw [hP_eq] at hP_nn
  have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht_lo, ht_hi]
  exact nonneg_of_mul_nonneg_right hP_nn hpos

lemma dot_gram_nonneg_le {a b c : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    {t : ℝ} (ht_lo : -(1 : ℝ) ≤ ⟪b, c⟫) (ht_hi : ⟪b, c⟫ < 1) (ht : t = ⟪b, c⟫) :
    0 ≤ 1 - ⟪a, b⟫ ^ 2 - ⟪a, c⟫ ^ 2 - t ^ 2 + 2 * ⟪a, b⟫ * ⟪a, c⟫ * t := by
  rcases eq_or_lt_of_le ht_lo with hneg1 | hgt
  · subst ht
    have hsq : ‖b + c‖ ^ 2 = 0 := by rw [norm_add_sq_real, hb, hc, ← hneg1]; ring
    have hbc0 : b + c = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hcneg : c = -b := eq_neg_of_add_eq_zero_right hbc0
    have huv : ⟪a, c⟫ = -⟪a, b⟫ := by rw [hcneg, inner_neg_right]
    have hzero : 1 - ⟪a, b⟫ ^ 2 - ⟪a, c⟫ ^ 2 - ⟪b, c⟫ ^ 2 + 2 * ⟪a, b⟫ * ⟪a, c⟫ * ⟪b, c⟫ = 0 := by
      rw [← hneg1, huv]; ring
    exact hzero.ge
  · exact dot_gram_nonneg ha hb hc hgt ht_hi ht

lemma inner_lt_one_of_ne {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hne : x ≠ y) :
    ⟪x, y⟫ < 1 := by
  have hpos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
  have hsq : ‖x - y‖ ^ 2 = 2 - 2 * ⟪x, y⟫ := by rw [norm_sub_sq_real, hx, hy]; ring
  linarith

lemma energy_eq_half_ordered {f : ℝ → ℝ} (X : Points 7) :
    2 * Energy (dot f) X = ∑ i : Fin 7, ∑ j : Fin 7, if i = j then 0 else f ⟪X i, X j⟫ := by
  have h1 : Energy (dot f) X = ∑ i : Fin 7, ∑ j : Fin 7, if i < j then f ⟪X i, X j⟫ else 0 := by
    unfold Energy dot; simp only [Finset.sum_filter]
  have h2 : Energy (dot f) X = ∑ i : Fin 7, ∑ j : Fin 7, if j < i then f ⟪X i, X j⟫ else 0 := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm (X i) (X j)]
  rw [two_mul]
  trans (∑ i : Fin 7, ∑ j : Fin 7, if i < j then f ⟪X i, X j⟫ else 0) +
      ∑ i : Fin 7, ∑ j : Fin 7, if j < i then f ⟪X i, X j⟫ else 0
  · exact congrArg₂ (· + ·) h1 h2
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hne : i ≠ j := hij.ne
    have hnot : ¬ j < i := not_lt.mpr hij.le
    simp [hij, hne, hnot]
  · simp
  · have hne : j ≠ i := hji.ne
    have hnot : ¬ i < j := not_lt.mpr hji.le
    simp [hji, hne.symm, hnot]

lemma energy_perm {f : ℝ → ℝ} (X : Points 7) (σ : Equiv.Perm (Fin 7)) :
    Energy (dot f) (X ∘ σ) = Energy (dot f) X := by
  have h2 := energy_eq_half_ordered (f := f) (X ∘ σ)
  have h1 := energy_eq_half_ordered (f := f) X
  have heq : (∑ i : Fin 7, ∑ j : Fin 7, if i = j then (0 : ℝ) else f ⟪X (σ i), X (σ j)⟫) =
      ∑ i : Fin 7, ∑ j : Fin 7, if i = j then (0 : ℝ) else f ⟪X i, X j⟫ := by
    have h1' : (∑ i : Fin 7, ∑ j : Fin 7, if i = j then (0 : ℝ) else f ⟪X (σ i), X (σ j)⟫) =
        ∑ i : Fin 7, ∑ j : Fin 7, if σ i = σ j then (0 : ℝ) else f ⟪X (σ i), X (σ j)⟫ := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j <;> simp [hij]
    rw [h1', Equiv.sum_comp σ (fun i => ∑ j : Fin 7, if i = σ j then (0 : ℝ) else f ⟪X i, X (σ j)⟫)]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Equiv.sum_comp σ (fun j => if i = j then (0 : ℝ) else f ⟪X i, X j⟫)
  simp only [Function.comp_apply] at h2
  linarith

def pairPerm (p q : Fin 7) : Equiv.Perm (Fin 7) :=
  Equiv.swap 0 p * Equiv.swap 1 ((Equiv.swap 0 p).symm q)

lemma pairPerm_zero {p q : Fin 7} (hpq : p ≠ q) : pairPerm p q 0 = p := by
  unfold pairPerm
  simp only [Equiv.Perm.mul_apply]
  have h1 : (Equiv.swap (0 : Fin 7) p).symm q ≠ 0 := by
    intro h
    have hq : q = Equiv.swap (0 : Fin 7) p 0 := (Equiv.symm_apply_eq _).mp h
    simp at hq
    exact hpq hq.symm
  have h2 : Equiv.swap (1 : Fin 7) ((Equiv.swap (0 : Fin 7) p).symm q) 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) h1.symm
  rw [h2, Equiv.swap_apply_left]

lemma pairPerm_one {p q : Fin 7} (_hpq : p ≠ q) : pairPerm p q 1 = q := by
  unfold pairPerm
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.apply_symm_apply]

def S2_set : Finset (Fin 7 × Fin 7) := Finset.univ.filter fun p => p.1 < p.2
def S3_set : Finset (Fin 7 × Fin 7 × Fin 7) := Finset.univ.filter fun p => p.1 < p.2.1 ∧ p.2.1 < p.2.2
def B_pairs : Finset (Fin 7 × Fin 7) := S2_set.filter fun pq => (pq.1 == 0 || pq.1 == 1) && (2 ≤ pq.2.val)
def G_pairs : Finset (Fin 7 × Fin 7) := S2_set.filter fun pq => 2 ≤ pq.1.val
def TA_set : Finset (Fin 7 × Fin 7 × Fin 7) := S3_set.filter fun y => y.1 == 0 && y.2.1 == 1
def TB_set : Finset (Fin 7 × Fin 7 × Fin 7) := S3_set.filter fun y => (y.1 == 0 || y.1 == 1) && (2 ≤ y.2.1.val)
def TG_set : Finset (Fin 7 × Fin 7 × Fin 7) := S3_set.filter fun y => 2 ≤ y.1.val

private def f_fin5 : Finset (Fin 7) := {2, 3, 4, 5, 6}

lemma sum_S2_split (f : Fin 7 → Fin 7 → ℝ) :
    ∑ pq ∈ S2_set, f pq.1 pq.2 =
      f 0 1 + (∑ pq ∈ B_pairs, f pq.1 pq.2) + ∑ pq ∈ G_pairs, f pq.1 pq.2 := by
  have hS2 : S2_set = insert (0, 1) (B_pairs ∪ G_pairs) := by decide
  have hd1 : (0, 1) ∉ B_pairs ∪ G_pairs := by decide
  have hd2 : Disjoint B_pairs G_pairs := by decide
  rw [hS2, Finset.sum_insert hd1, Finset.sum_union hd2]; ring

lemma sum_fin7_eq (f : Fin 7 → ℝ) :
    ∑ i : Fin 7, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  rw [Fin.sum_univ_seven]

private lemma sum_center (F : ℝ → ℝ → ℝ → ℝ) (hF : ∀ a b c, F a b c = F b a c)
    (u : Fin 7 → Fin 7 → ℝ) (hsym : ∀ i j, u i j = u j i) (hdiag : ∀ i, u i i = 1) (c : Fin 7) :
    ∑ j : Fin 7, ∑ l : Fin 7, F (u c j) (u c l) (u j l) =
      F 1 1 1 + ∑ k ∈ Finset.univ.erase c, (F 1 (u c k) (u c k) + F (u c k) 1 (u c k) + F (u c k) (u c k) 1) +
      2 * ∑ pq ∈ S2_set.filter (fun p => p.1 ≠ c ∧ p.2 ≠ c), F (u c pq.1) (u c pq.2) (u pq.1 pq.2) := by
  let off : Finset (Fin 7) := Finset.univ.erase c
  let tset : Finset (Fin 7 × Fin 7) := S2_set.filter (fun p => p.1 ≠ c ∧ p.2 ≠ c)
  have hall : ∀ (j l : Fin 7),
      F (u c j) (u c l) (u j l) =
        (if j = c ∧ l = c then F 1 1 1 else 0) +
        (if j = c ∧ l ≠ c then F 1 (u c l) (u c l) else 0) +
        (if j ≠ c ∧ l = c then F (u c j) 1 (u c j) else 0) +
        (if j ≠ c ∧ j = l then F (u c j) (u c j) 1 else 0) +
        (if j ≠ c ∧ l ≠ c ∧ j < l then F (u c j) (u c l) (u j l) else 0) +
        (if j ≠ c ∧ l ≠ c ∧ l < j then F (u c l) (u c j) (u l j) else 0) := by
    intro j l
    by_cases hj : j = c <;> by_cases hl : l = c
    · subst hj; subst hl; simp [hdiag]
    · subst hj; simp [hl, hdiag]
    · subst hl; simp [hj, hdiag, hsym j l]
    · rcases lt_trichotomy j l with hjl | hjl | hlj
      · have h1 : ¬ l < j := not_lt.mpr hjl.le
        simp [hj, hl, hjl.ne, hjl, h1]
      · subst hjl; simp [hj, hdiag]
      · have h1 : ¬ j < l := not_lt.mpr hlj.le
        simp [hj, hl, hlj.ne.symm, h1, hlj, hF, hsym j l]
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => hall j l]
  simp only [Finset.sum_add_distrib]
  have s0 : (∑ j : Fin 7, ∑ l : Fin 7, if j = c ∧ l = c then F 1 1 1 else 0) = F 1 1 1 := by
    have heq : ∀ j l : Fin 7, (if j = c ∧ l = c then F 1 1 1 else 0) =
        if j = c then (if l = c then F 1 1 1 else 0) else 0 := fun j l => by by_cases j = c <;> by_cases l = c <;> simp [*]
    simp [heq]
  have s1 : (∑ j : Fin 7, ∑ l : Fin 7, if j = c ∧ l ≠ c then F 1 (u c l) (u c l) else 0) =
      ∑ k ∈ off, F 1 (u c k) (u c k) := by
    have heq : ∀ j l : Fin 7, (if j = c ∧ l ≠ c then F 1 (u c l) (u c l) else 0) =
        if j = c then (if l ∈ off then F 1 (u c l) (u c l) else 0) else 0 := fun j l => by
      by_cases h1 : j = c <;> by_cases h2 : l = c <;> simp [off, h1, h2]
    simp [heq]
  have s2 : (∑ j : Fin 7, ∑ l : Fin 7, if j ≠ c ∧ l = c then F (u c j) 1 (u c j) else 0) =
      ∑ k ∈ off, F (u c k) 1 (u c k) := by
    have heq : ∀ j l : Fin 7, (if j ≠ c ∧ l = c then F (u c j) 1 (u c j) else 0) =
        if j ∈ off then (if l = c then F (u c j) 1 (u c j) else 0) else 0 := fun j l => by
      by_cases h1 : j = c <;> by_cases h2 : l = c <;> simp [off, h1, h2]
    simp [heq]
  have s3 : (∑ j : Fin 7, ∑ l : Fin 7, if j ≠ c ∧ j = l then F (u c j) (u c j) 1 else 0) =
      ∑ k ∈ off, F (u c k) (u c k) 1 := by
    have heq : ∀ j l : Fin 7, (if j ≠ c ∧ j = l then F (u c j) (u c j) 1 else 0) =
        if j ∈ off then (if l = j then F (u c j) (u c j) 1 else 0) else 0 := fun j l => by
      by_cases h1 : j = c <;> by_cases h2 : j = l <;> simp [off, h1, h2, eq_comm]
    simp [heq]
  have s4 : (∑ j : Fin 7, ∑ l : Fin 7, if j ≠ c ∧ l ≠ c ∧ j < l then F (u c j) (u c l) (u j l) else 0) =
      ∑ pq ∈ tset, F (u c pq.1) (u c pq.2) (u pq.1 pq.2) := by
    have hpair : (∑ j : Fin 7, ∑ l : Fin 7, if j ≠ c ∧ l ≠ c ∧ j < l then F (u c j) (u c l) (u j l) else 0) =
        ∑ pq : Fin 7 × Fin 7, if pq.1 ≠ c ∧ pq.2 ≠ c ∧ pq.1 < pq.2 then F (u c pq.1) (u c pq.2) (u pq.1 pq.2) else 0 :=
      (Fintype.sum_prod_type (fun pq : Fin 7 × Fin 7 =>
        if pq.1 ≠ c ∧ pq.2 ≠ c ∧ pq.1 < pq.2 then F (u c pq.1) (u c pq.2) (u pq.1 pq.2) else 0)).symm
    rw [hpair]
    have heq : ∀ pq : Fin 7 × Fin 7,
        (if pq.1 ≠ c ∧ pq.2 ≠ c ∧ pq.1 < pq.2 then F (u c pq.1) (u c pq.2) (u pq.1 pq.2) else 0) =
        if pq ∈ tset then F (u c pq.1) (u c pq.2) (u pq.1 pq.2) else 0 := fun pq => by
      have hiff : (pq.1 ≠ c ∧ pq.2 ≠ c ∧ pq.1 < pq.2) ↔ pq ∈ tset := by simp [tset, S2_set]; tauto
      simp only [hiff]
    simp [heq]
  have s5 : (∑ j : Fin 7, ∑ l : Fin 7, if j ≠ c ∧ l ≠ c ∧ l < j then F (u c l) (u c j) (u l j) else 0) =
      ∑ pq ∈ tset, F (u c pq.1) (u c pq.2) (u pq.1 pq.2) := by
    rw [Finset.sum_comm]
    have hpair : (∑ y : Fin 7, ∑ x : Fin 7, if x ≠ c ∧ y ≠ c ∧ y < x then F (u c y) (u c x) (u y x) else 0) =
        ∑ pq : Fin 7 × Fin 7, if pq.2 ≠ c ∧ pq.1 ≠ c ∧ pq.1 < pq.2 then F (u c pq.1) (u c pq.2) (u pq.1 pq.2) else 0 :=
      (Fintype.sum_prod_type (fun pq : Fin 7 × Fin 7 =>
        if pq.2 ≠ c ∧ pq.1 ≠ c ∧ pq.1 < pq.2 then F (u c pq.1) (u c pq.2) (u pq.1 pq.2) else 0)).symm
    rw [hpair]
    have heq : ∀ pq : Fin 7 × Fin 7,
        (if pq.2 ≠ c ∧ pq.1 ≠ c ∧ pq.1 < pq.2 then F (u c pq.1) (u c pq.2) (u pq.1 pq.2) else 0) =
        if pq ∈ tset then F (u c pq.1) (u c pq.2) (u pq.1 pq.2) else 0 := fun pq => by
      have hiff : (pq.2 ≠ c ∧ pq.1 ≠ c ∧ pq.1 < pq.2) ↔ pq ∈ tset := by simp [tset, S2_set]; tauto
      simp only [hiff]
    simp [heq]
  rw [s0, s1, s2, s3, s4, s5]
  simp only [off, tset]
  ring

private lemma fin5_facts :
    (Finset.univ.erase (0 : Fin 7)) = insert 1 f_fin5 ∧ (1 : Fin 7) ∉ f_fin5 ∧
    (Finset.univ.erase (1 : Fin 7)) = insert 0 f_fin5 ∧ (0 : Fin 7) ∉ f_fin5 ∧
    f_fin5 = {2, 3, 4, 5, 6} ∧
    TA_set = f_fin5.image (fun k => (0, 1, k)) ∧
    B_pairs = (({0, 1} : Finset (Fin 7)).product f_fin5) ∧
    G_pairs = S2_set.filter (fun p => p.1 ∈ f_fin5 ∧ p.2 ∈ f_fin5) ∧
    TB_set = (({0, 1} : Finset (Fin 7)).product G_pairs) ∧
    TA_set.card = 5 ∧ TB_set.card = 20 ∧ TG_set.card = 10 ∧
    (∀ b ∈ B_pairs, (TB_set.filter fun y =>
      (y.1 == b.1 && y.2.1 == b.2) || (y.1 == b.1 && y.2.2 == b.2)).card = 4) ∧
    (∀ g ∈ G_pairs, (TG_set.filter fun y =>
      (y.1 == g.1 && y.2.1 == g.2) || (y.1 == g.1 && y.2.2 == g.2) || (y.2.1 == g.1 && y.2.2 == g.2)).card = 3) := by
  decide +kernel

private lemma s2_off0_split :
    S2_set.filter (fun p => p.1 ≠ (0 : Fin 7) ∧ p.2 ≠ 0) =
      f_fin5.image (fun k => (1, k)) ∪ G_pairs ∧
    Disjoint (f_fin5.image (fun k => ((1 : Fin 7), k))) G_pairs := by decide +kernel

private lemma s2_off1_split :
    S2_set.filter (fun p => p.1 ≠ (1 : Fin 7) ∧ p.2 ≠ 1) =
      f_fin5.image (fun k => (0, k)) ∪ G_pairs ∧
    Disjoint (f_fin5.image (fun k => ((0 : Fin 7), k))) G_pairs := by decide +kernel

private lemma erase_fin5_split (k : Fin 7) (hk : k ∈ f_fin5) :
    Finset.univ.erase k = {0, 1} ∪ (f_fin5.erase k) ∧
    Disjoint ({0, 1} : Finset (Fin 7)) (f_fin5.erase k) := by
  revert k hk; decide +kernel

private lemma count_pairs_in_S2 (k : Fin 7) (hk : k ∈ f_fin5) :
    S2_set.filter (fun p => p.1 ≠ k ∧ p.2 ≠ k) =
      insert (0, 1) (((({0, 1} : Finset (Fin 7)).product (f_fin5.erase k))) ∪
        ((G_pairs.filter (fun p => p.1 ≠ k ∧ p.2 ≠ k)))) ∧
    (0, (1 : Fin 7)) ∉ (((({0, 1} : Finset (Fin 7)).product (f_fin5.erase k))) ∪
        ((G_pairs.filter (fun p => p.1 ≠ k ∧ p.2 ≠ k)))) ∧
    Disjoint ((({0, 1} : Finset (Fin 7)).product (f_fin5.erase k)))
      (G_pairs.filter (fun p => p.1 ≠ k ∧ p.2 ≠ k)) := by
  revert k hk; decide +kernel

private lemma B_pairs_sum (f : Fin 7 → Fin 7 → ℝ) :
    ∑ pq ∈ B_pairs, f pq.1 pq.2 =
      (∑ k ∈ f_fin5, f 0 k) + (∑ k ∈ f_fin5, f 1 k) := by
  rw [fin5_facts.2.2.2.2.2.2.1]
  change ∑ pq ∈ ({0, 1} : Finset (Fin 7)) ×ˢ f_fin5, f pq.1 pq.2 = _
  rw [Finset.sum_product, Finset.sum_pair (by decide : (0 : Fin 7) ≠ 1)]

private lemma TA_sum (f : Fin 7 → ℝ) :
    ∑ y ∈ TA_set, f y.2.2 = ∑ k ∈ f_fin5, f k := by
  rw [fin5_facts.2.2.2.2.2.1, Finset.sum_image]
  · intro a _ b _ h; cases h; rfl

private lemma TB_G_sum (f : Fin 7 → Fin 7 → ℝ) :
    ∑ y ∈ TB_set, f y.2.1 y.2.2 = 2 * ∑ pq ∈ G_pairs, f pq.1 pq.2 := by
  rw [fin5_facts.2.2.2.2.2.2.2.2.1]
  change ∑ y ∈ ({0, 1} : Finset (Fin 7)) ×ˢ G_pairs, f y.2.1 y.2.2 = _
  rw [Finset.sum_product, Finset.sum_pair (by decide : (0 : Fin 7) ≠ 1)]
  ring

private lemma sum_offdiag_fin5 (f : Fin 7 → Fin 7 → ℝ) :
    ∑ k ∈ f_fin5, ∑ l ∈ f_fin5.erase k, f k l = ∑ g ∈ G_pairs, (f g.1 g.2 + f g.2 g.1) := by
  let P : Finset (Fin 7 × Fin 7) := f_fin5.sigma (fun k => f_fin5.erase k) |>.map
    ⟨fun s => (s.1, s.2), fun a b h => by rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; simp at h; rcases h with ⟨rfl, rfl⟩; rfl⟩
  have h1 : (∑ k ∈ f_fin5, ∑ l ∈ f_fin5.erase k, f k l) = ∑ p ∈ P, f p.1 p.2 := by
    dsimp [P]; rw [Finset.sum_map, Finset.sum_sigma']; rfl
  have hswap_bij : P = G_pairs ∪ G_pairs.map ⟨fun p => (p.2, p.1), fun a b h => by rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; simp at h; rcases h with ⟨rfl, rfl⟩; rfl⟩ ∧
      Disjoint G_pairs (G_pairs.map ⟨fun p => (p.2, p.1), fun a b h => by rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; simp at h; rcases h with ⟨rfl, rfl⟩; rfl⟩) := by
    decide +kernel
  rw [h1, hswap_bij.1, Finset.sum_union hswap_bij.2, Finset.sum_map, ← Finset.sum_add_distrib]
  rfl

private lemma TB_B_edge_sum (f : ℝ → ℝ) (u : Fin 7 → Fin 7 → ℝ) :
    ∑ y ∈ TB_set, (f (u y.1 y.2.1) + f (u y.1 y.2.2)) = 4 * ∑ pq ∈ B_pairs, f (u pq.1 pq.2) := by
  have hsub : ∀ y ∈ TB_set,
      f (u y.1 y.2.1) + f (u y.1 y.2.2) =
        (∑ b ∈ B_pairs, if (y.1 == b.1 && y.2.1 == b.2) then f (u b.1 b.2) else 0) +
        (∑ b ∈ B_pairs, if (y.1 == b.1 && y.2.2 == b.2) then f (u b.1 b.2) else 0) := by
    intro y hy
    have hy' : y ∈ (({0, 1} : Finset (Fin 7)).product G_pairs) := by rwa [← fin5_facts.2.2.2.2.2.2.2.2.1]
    have hmem : ∀ a b : Fin 7, (a, b) ∈ B_pairs →
        (∑ q ∈ B_pairs, if (a == q.1 && b == q.2) then f (u q.1 q.2) else 0) = f (u a b) := by
      intro a b hab
      have heq : ∀ q : Fin 7 × Fin 7, (if (a == q.1 && b == q.2) then f (u q.1 q.2) else 0) =
          if q = (a, b) then f (u a b) else 0 := fun q => by
        by_cases h : q = (a, b)
        · subst h; simp
        · have hb : (a == q.1 && b == q.2) = false := by
            by_contra h2; simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at h2
            exact h (Prod.ext h2.1.symm h2.2.symm)
          simp [h, hb]
      rw [Finset.sum_congr rfl fun q _ => heq q, Finset.sum_ite_eq']; simp [hab]
    have hb1 : (y.1, y.2.1) ∈ B_pairs := by
      have : ∀ y ∈ TB_set, (y.1, y.2.1) ∈ B_pairs ∧ (y.1, y.2.2) ∈ B_pairs ∧ y.2.1 ≠ y.2.2 := by decide +kernel
      exact (this y hy).1
    have hb2 : (y.1, y.2.2) ∈ B_pairs := by
      have : ∀ y ∈ TB_set, (y.1, y.2.1) ∈ B_pairs ∧ (y.1, y.2.2) ∈ B_pairs ∧ y.2.1 ≠ y.2.2 := by decide +kernel
      exact (this y hy).2.1
    rw [hmem _ _ hb1, hmem _ _ hb2]
  rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_comm (s := TB_set), Finset.sum_comm (s := TB_set),
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have h4 := fin5_facts.2.2.2.2.2.2.2.2.2.2.2.2.1 b hb
  have hdisj : ∀ y ∈ TB_set,
      ((if (y.1 == b.1 && y.2.1 == b.2) then f (u b.1 b.2) else 0) +
       (if (y.1 == b.1 && y.2.2 == b.2) then f (u b.1 b.2) else 0)) =
      if ((y.1 == b.1 && y.2.1 == b.2) || (y.1 == b.1 && y.2.2 == b.2)) = true then f (u b.1 b.2) else 0 := by
    intro y hy
    have hne : y.2.1 ≠ y.2.2 := by
      have : ∀ y ∈ TB_set, y.2.1 ≠ y.2.2 := by decide +kernel
      exact this y hy
    cases h1 : (y.1 == b.1 && y.2.1 == b.2) <;> cases h2 : (y.1 == b.1 && y.2.2 == b.2) <;> simp_all
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hdisj, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  convert congrArg (fun k : ℕ => (k : ℝ) * f (u b.1 b.2)) h4 using 2

private lemma TG_G_edge_sum (f : ℝ → ℝ) (u : Fin 7 → Fin 7 → ℝ) :
    ∑ y ∈ TG_set, (f (u y.1 y.2.1) + f (u y.1 y.2.2) + f (u y.2.1 y.2.2)) = 3 * ∑ g ∈ G_pairs, f (u g.1 g.2) := by
  have hsub : ∀ y ∈ TG_set,
      f (u y.1 y.2.1) + f (u y.1 y.2.2) + f (u y.2.1 y.2.2) =
        (∑ g ∈ G_pairs, if (y.1 == g.1 && y.2.1 == g.2) then f (u g.1 g.2) else 0) +
        (∑ g ∈ G_pairs, if (y.1 == g.1 && y.2.2 == g.2) then f (u g.1 g.2) else 0) +
        (∑ g ∈ G_pairs, if (y.2.1 == g.1 && y.2.2 == g.2) then f (u g.1 g.2) else 0) := by
    intro y hy
    have hall : ∀ y ∈ TG_set, (y.1, y.2.1) ∈ G_pairs ∧ (y.1, y.2.2) ∈ G_pairs ∧ (y.2.1, y.2.2) ∈ G_pairs := by decide +kernel
    have hm := hall y hy
    have hmem : ∀ a b : Fin 7, (a, b) ∈ G_pairs →
        (∑ g ∈ G_pairs, if (a == g.1 && b == g.2) then f (u g.1 g.2) else 0) = f (u a b) := by
      intro a b hab
      have heq : ∀ g : Fin 7 × Fin 7, (if (a == g.1 && b == g.2) then f (u g.1 g.2) else 0) =
          if g = (a, b) then f (u a b) else 0 := fun g => by
        by_cases h : g = (a, b)
        · subst h; simp
        · have hb : (a == g.1 && b == g.2) = false := by
            by_contra h2; simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at h2
            exact h (Prod.ext h2.1.symm h2.2.symm)
          simp [h, hb]
      rw [Finset.sum_congr rfl fun g _ => heq g, Finset.sum_ite_eq']; simp [hab]
    rw [hmem _ _ hm.1, hmem _ _ hm.2.1, hmem _ _ hm.2.2]
  rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_comm (s := TG_set), Finset.sum_comm (s := TG_set), Finset.sum_comm (s := TG_set),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  have h3 := fin5_facts.2.2.2.2.2.2.2.2.2.2.2.2.2 g hg
  have hne : ∀ y ∈ TG_set, y.1 ≠ y.2.1 ∧ y.1 ≠ y.2.2 ∧ y.2.1 ≠ y.2.2 := by decide +kernel
  have hne' := fun y hy => hne y hy
  have hdisj : ∀ y ∈ TG_set,
      ((if (y.1 == g.1 && y.2.1 == g.2) then f (u g.1 g.2) else 0) +
       (if (y.1 == g.1 && y.2.2 == g.2) then f (u g.1 g.2) else 0) +
       (if (y.2.1 == g.1 && y.2.2 == g.2) then f (u g.1 g.2) else 0)) =
      if ((y.1 == g.1 && y.2.1 == g.2) || (y.1 == g.1 && y.2.2 == g.2) || (y.2.1 == g.1 && y.2.2 == g.2)) = true then f (u g.1 g.2) else 0 := by
    intro y hy
    have hyn := hne' y hy
    cases b1 : (y.1 == g.1 && y.2.1 == g.2) <;> cases b2 : (y.1 == g.1 && y.2.2 == g.2) <;>
      cases b3 : (y.2.1 == g.1 && y.2.2 == g.2) <;> simp_all
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_congr rfl hdisj, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  convert congrArg (fun k : ℕ => (k : ℝ) * f (u g.1 g.2)) h3 using 2

private lemma eS_inj : Function.Injective (fun s : Σ _ : Fin 7, Fin 7 × Fin 7 => (s.1, s.2.1, s.2.2)) := by
  rintro ⟨a1, a21, a22⟩ ⟨b1, b21, b22⟩ h; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl

private lemma e2_inj : Function.Injective (fun y : Fin 7 × Fin 7 × Fin 7 => (y.2.1, y.1, y.2.2)) := by
  rintro ⟨a1, a21, a22⟩ ⟨b1, b21, b22⟩ h; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl

private lemma e3_inj : Function.Injective (fun y : Fin 7 × Fin 7 × Fin 7 => (y.2.2, y.1, y.2.1)) := by
  rintro ⟨a1, a21, a22⟩ ⟨b1, b21, b22⟩ h; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl

private lemma TG_R_sum (R : ℝ → ℝ → ℝ → ℝ) (u : Fin 7 → Fin 7 → ℝ) (hsym : ∀ i j, u i j = u j i) :
    (∑ k ∈ f_fin5, ∑ pq ∈ G_pairs.filter (fun p => p.1 ≠ k ∧ p.2 ≠ k), R (u k pq.1) (u k pq.2) (u pq.1 pq.2)) =
      ∑ y ∈ TG_set, (R (u y.1 y.2.1) (u y.1 y.2.2) (u y.2.1 y.2.2) + R (u y.1 y.2.1) (u y.2.1 y.2.2) (u y.1 y.2.2) +
        R (u y.1 y.2.2) (u y.2.1 y.2.2) (u y.1 y.2.1)) := by
  let S : Finset (Fin 7 × Fin 7 × Fin 7) := f_fin5.sigma (fun k => G_pairs.filter (fun p => p.1 ≠ k ∧ p.2 ≠ k)) |>.map
    ⟨fun s => (s.1, s.2.1, s.2.2), eS_inj⟩
  have h1 : (∑ k ∈ f_fin5, ∑ pq ∈ G_pairs.filter (fun p => p.1 ≠ k ∧ p.2 ≠ k), R (u k pq.1) (u k pq.2) (u pq.1 pq.2)) =
      ∑ t ∈ S, R (u t.1 t.2.1) (u t.1 t.2.2) (u t.2.1 t.2.2) := by
    dsimp [S]; rw [Finset.sum_map, Finset.sum_sigma']; rfl
  let e1 : Fin 7 × Fin 7 × Fin 7 ↪ Fin 7 × Fin 7 × Fin 7 := Function.Embedding.refl _
  let e2 : Fin 7 × Fin 7 × Fin 7 ↪ Fin 7 × Fin 7 × Fin 7 := ⟨fun y => (y.2.1, y.1, y.2.2), e2_inj⟩
  let e3 : Fin 7 × Fin 7 × Fin 7 ↪ Fin 7 × Fin 7 × Fin 7 := ⟨fun y => (y.2.2, y.1, y.2.1), e3_inj⟩
  have hpart : S = TG_set.map e1 ∪ TG_set.map e2 ∪ TG_set.map e3 ∧
      Disjoint (TG_set.map e1) (TG_set.map e2) ∧
      Disjoint (TG_set.map e1 ∪ TG_set.map e2) (TG_set.map e3) := by decide +kernel
  rw [h1, hpart.1, Finset.sum_union hpart.2.2, Finset.sum_union hpart.2.1]
  rw [Finset.sum_map, Finset.sum_map, Finset.sum_map]
  dsimp [e1, e2, e3]
  simp only [Function.Embedding.refl_apply]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hsym y.2.1 y.1, hsym y.2.2 y.1, hsym y.2.2 y.2.1]

private lemma TA_card_eq : TA_set.card = 5 := by decide
private lemma TB_card_eq : TB_set.card = 20 := by decide
private lemma TG_card_eq : TG_set.card = 10 := by decide

lemma m605_sum_id
    (HA HB HC ψBa ψCb : ℝ → ℝ) (P R : ℝ → ℝ → ℝ → ℝ)
    (hP : ∀ a b c : ℝ, P a b c = P b a c)
    (hR : ∀ a b c : ℝ, R a b c = R b a c)
    (u : Fin 7 → Fin 7 → ℝ) (hsym : ∀ i j, u i j = u j i) (hdiag : ∀ i, u i i = 1)
    (ca cb cg e : ℝ)
    (hconst : 5 * ca + 20 * cb + 10 * cg = e + 2 * P 1 1 1 + 5 * R 1 1 1) :
    let gP : ℝ → ℝ := fun t => P 1 t t + P t 1 t + P t t 1
    let gR : ℝ → ℝ := fun t => R 1 t t + R t 1 t + R t t 1
    let A : ℝ → ℝ := fun t => HA t - 2 * gP t
    let B : ℝ → ℝ := fun t => HB t - gP t - gR t
    let C : ℝ → ℝ := fun t => HC t - 2 * gR t
    let n : ℝ → ℝ := fun t => (B t - ψBa t) / 4
    let w : ℝ → ℝ := fun t => (C t - 2 * ψCb t) / 3
    let dA := ∑ y ∈ TA_set, (A (u y.1 y.2.1) / 5 + ψBa (u y.1 y.2.2) + ψBa (u y.2.1 y.2.2) - ca -
        2 * (P (u y.1 y.2.1) (u y.1 y.2.2) (u y.2.1 y.2.2) + P (u y.1 y.2.1) (u y.2.1 y.2.2) (u y.1 y.2.2) +
          R (u y.1 y.2.2) (u y.2.1 y.2.2) (u y.1 y.2.1)))
    let dB := ∑ y ∈ TB_set, (n (u y.1 y.2.1) + n (u y.1 y.2.2) + ψCb (u y.2.1 y.2.2) - cb -
        2 * (P (u y.1 y.2.1) (u y.1 y.2.2) (u y.2.1 y.2.2) + R (u y.1 y.2.1) (u y.2.1 y.2.2) (u y.1 y.2.2) +
          R (u y.1 y.2.2) (u y.2.1 y.2.2) (u y.1 y.2.1)))
    let dG := ∑ y ∈ TG_set, (w (u y.1 y.2.1) + w (u y.1 y.2.2) + w (u y.2.1 y.2.2) - cg -
        2 * (R (u y.1 y.2.1) (u y.1 y.2.2) (u y.2.1 y.2.2) + R (u y.1 y.2.1) (u y.2.1 y.2.2) (u y.1 y.2.2) +
          R (u y.1 y.2.2) (u y.2.1 y.2.2) (u y.1 y.2.1)))
    let SP := ∑ c ∈ ({0, 1} : Finset (Fin 7)), ∑ j : Fin 7, ∑ l : Fin 7, P (u c j) (u c l) (u j l)
    let SR := ∑ c ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)), ∑ j : Fin 7, ∑ l : Fin 7, R (u c j) (u c l) (u j l)
    dA + dB + dG + SP + SR =
      HA (u 0 1) + (∑ pq ∈ B_pairs, HB (u pq.1 pq.2)) + (∑ pq ∈ G_pairs, HC (u pq.1 pq.2)) - e := by
  intro gP gR A B C n w dA dB dG SP SR
  have hSP_eq : SP = 2 * P 1 1 1 + (2 * gP (u 0 1) + ∑ pq ∈ B_pairs, gP (u pq.1 pq.2)) +
      2 * (∑ y ∈ TA_set, (P (u y.1 y.2.1) (u y.1 y.2.2) (u y.2.1 y.2.2) + P (u y.1 y.2.1) (u y.2.1 y.2.2) (u y.1 y.2.2))) +
      2 * (∑ y ∈ TB_set, P (u y.1 y.2.1) (u y.1 y.2.2) (u y.2.1 y.2.2)) := by
    dsimp [SP]
    rw [Finset.sum_pair (by decide : (0 : Fin 7) ≠ 1)]
    rw [sum_center P hP u hsym hdiag 0, sum_center P hP u hsym hdiag 1]
    rw [fin5_facts.1, Finset.sum_insert fin5_facts.2.1, fin5_facts.2.2.1, Finset.sum_insert fin5_facts.2.2.2.1]
    rw [s2_off0_split.1, Finset.sum_union s2_off0_split.2, Finset.sum_image (fun a _ b _ h => by cases h; rfl)]
    rw [s2_off1_split.1, Finset.sum_union s2_off1_split.2, Finset.sum_image (fun a _ b _ h => by cases h; rfl)]
    simp only [hsym 1 0]
    have hTA : ∑ y ∈ TA_set, (P (u y.1 y.2.1) (u y.1 y.2.2) (u y.2.1 y.2.2) + P (u y.1 y.2.1) (u y.2.1 y.2.2) (u y.1 y.2.2)) =
        ∑ k ∈ f_fin5, (P (u 0 1) (u 0 k) (u 1 k) + P (u 0 1) (u 1 k) (u 0 k)) := by
      rw [fin5_facts.2.2.2.2.2.1, Finset.sum_image (fun a _ b _ h => by cases h; rfl)]
    have hTB : ∑ y ∈ TB_set, P (u y.1 y.2.1) (u y.1 y.2.2) (u y.2.1 y.2.2) =
        (∑ pq ∈ G_pairs, P (u 0 pq.1) (u 0 pq.2) (u pq.1 pq.2)) +
        ∑ pq ∈ G_pairs, P (u 1 pq.1) (u 1 pq.2) (u pq.1 pq.2) := by
      rw [fin5_facts.2.2.2.2.2.2.2.2.1]
      change ∑ y ∈ ({0, 1} : Finset (Fin 7)) ×ˢ G_pairs, P (u y.1 y.2.1) (u y.1 y.2.2) (u y.2.1 y.2.2) = _
      rw [Finset.sum_product, Finset.sum_pair (by decide : (0 : Fin 7) ≠ 1)]
    have hgB := B_pairs_sum (fun a b => gP (u a b))
    dsimp [gP] at hgB ⊢
    rw [hTA, hTB]
    simp only [Finset.sum_add_distrib] at hgB ⊢
    linarith [hgB]
  have hSR_eq : SR = 5 * R 1 1 1 + (∑ pq ∈ B_pairs, gR (u pq.1 pq.2)) + 2 * (∑ pq ∈ G_pairs, gR (u pq.1 pq.2)) +
      2 * (∑ y ∈ TA_set, R (u y.1 y.2.2) (u y.2.1 y.2.2) (u y.1 y.2.1)) +
      2 * (∑ y ∈ TB_set, (R (u y.1 y.2.1) (u y.2.1 y.2.2) (u y.1 y.2.2) + R (u y.1 y.2.2) (u y.2.1 y.2.2) (u y.1 y.2.1))) +
      2 * (∑ y ∈ TG_set, (R (u y.1 y.2.1) (u y.1 y.2.2) (u y.2.1 y.2.2) + R (u y.1 y.2.1) (u y.2.1 y.2.2) (u y.1 y.2.2) +
        R (u y.1 y.2.2) (u y.2.1 y.2.2) (u y.1 y.2.1))) := by
    have hf5 : ({2, 3, 4, 5, 6} : Finset (Fin 7)) = f_fin5 := fin5_facts.2.2.2.2.1.symm
    dsimp [SR]; rw [hf5]
    rw [Finset.sum_congr rfl fun k _ => sum_center R hR u hsym hdiag k]
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hcard5 : f_fin5.card = 5 := by decide
    have h_edge : ∑ k ∈ f_fin5, ∑ j ∈ Finset.univ.erase k, gR (u k j) =
        (∑ pq ∈ B_pairs, gR (u pq.1 pq.2)) + 2 * (∑ pq ∈ G_pairs, gR (u pq.1 pq.2)) := by
      have hs : ∑ k ∈ f_fin5, ∑ j ∈ Finset.univ.erase k, gR (u k j) =
          (∑ k ∈ f_fin5, (gR (u k 0) + gR (u k 1))) + ∑ k ∈ f_fin5, ∑ j ∈ f_fin5.erase k, gR (u k j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hsp := erase_fin5_split k hk
        rw [hsp.1, Finset.sum_union hsp.2, Finset.sum_pair (by decide : (0 : Fin 7) ≠ 1)]
      rw [hs, B_pairs_sum (fun a b => gR (u a b)), sum_offdiag_fin5]
      have hB1 : ∑ k ∈ f_fin5, (gR (u k 0) + gR (u k 1)) = (∑ k ∈ f_fin5, gR (u 0 k)) + ∑ k ∈ f_fin5, gR (u 1 k) := by
        rw [Finset.sum_add_distrib]
        congr 1 <;> refine Finset.sum_congr rfl fun k _ => by rw [hsym]
      have hG1 : ∑ g ∈ G_pairs, (gR (u g.1 g.2) + gR (u g.2 g.1)) = 2 * ∑ g ∈ G_pairs, gR (u g.1 g.2) := by
        have hgs : ∀ g ∈ G_pairs, gR (u g.1 g.2) + gR (u g.2 g.1) = 2 * gR (u g.1 g.2) := fun g _ => by
          rw [hsym g.2 g.1, two_mul]
        rw [Finset.sum_congr rfl hgs, ← Finset.mul_sum]
      rw [hB1, hG1]
    have h_tri : ∑ k ∈ f_fin5, ∑ pq ∈ S2_set.filter (fun p => p.1 ≠ k ∧ p.2 ≠ k), R (u k pq.1) (u k pq.2) (u pq.1 pq.2) =
        (∑ y ∈ TA_set, R (u y.1 y.2.2) (u y.2.1 y.2.2) (u y.1 y.2.1)) +
        (∑ y ∈ TB_set, (R (u y.1 y.2.1) (u y.2.1 y.2.2) (u y.1 y.2.2) + R (u y.1 y.2.2) (u y.2.1 y.2.2) (u y.1 y.2.1))) +
        (∑ y ∈ TG_set, (R (u y.1 y.2.1) (u y.1 y.2.2) (u y.2.1 y.2.2) + R (u y.1 y.2.1) (u y.2.1 y.2.2) (u y.1 y.2.2) +
          R (u y.1 y.2.2) (u y.2.1 y.2.2) (u y.1 y.2.1))) := by
      have hs : ∀ k ∈ f_fin5,
          ∑ pq ∈ S2_set.filter (fun p => p.1 ≠ k ∧ p.2 ≠ k), R (u k pq.1) (u k pq.2) (u pq.1 pq.2) =
            R (u k 0) (u k 1) (u 0 1) +
            (∑ pq ∈ (({0, 1} : Finset (Fin 7)).product (f_fin5.erase k)), R (u k pq.1) (u k pq.2) (u pq.1 pq.2)) +
            (∑ pq ∈ G_pairs.filter (fun p => p.1 ≠ k ∧ p.2 ≠ k), R (u k pq.1) (u k pq.2) (u pq.1 pq.2)) := by
        intro k hk
        have hc := count_pairs_in_S2 k hk
        rw [hc.1, Finset.sum_insert hc.2.1, Finset.sum_union hc.2.2]
        ring
      rw [Finset.sum_congr rfl hs]
      simp only [Finset.sum_add_distrib]
      have sTA : ∑ k ∈ f_fin5, R (u k 0) (u k 1) (u 0 1) = ∑ y ∈ TA_set, R (u y.1 y.2.2) (u y.2.1 y.2.2) (u y.1 y.2.1) := by
        rw [fin5_facts.2.2.2.2.2.1, Finset.sum_image (fun a _ b _ h => by cases h; rfl)]
        refine Finset.sum_congr rfl fun k _ => by rw [hsym k 0, hsym k 1]
      have sTB : ∑ k ∈ f_fin5, ∑ pq ∈ (({0, 1} : Finset (Fin 7)).product (f_fin5.erase k)), R (u k pq.1) (u k pq.2) (u pq.1 pq.2) =
          ∑ y ∈ TB_set, (R (u y.1 y.2.1) (u y.2.1 y.2.2) (u y.1 y.2.2) + R (u y.1 y.2.2) (u y.2.1 y.2.2) (u y.1 y.2.1)) := by
        have hswapc : ∀ k : Fin 7,
            ∑ pq ∈ (({0, 1} : Finset (Fin 7)).product (f_fin5.erase k)), R (u k pq.1) (u k pq.2) (u pq.1 pq.2) =
            (∑ l ∈ f_fin5.erase k, R (u k 0) (u k l) (u 0 l)) + ∑ l ∈ f_fin5.erase k, R (u k 1) (u k l) (u 1 l) := fun k => by
          change ∑ pq ∈ ({0, 1} : Finset (Fin 7)) ×ˢ (f_fin5.erase k), R (u k pq.1) (u k pq.2) (u pq.1 pq.2) = _
          rw [Finset.sum_product, Finset.sum_pair (by decide : (0 : Fin 7) ≠ 1)]
        rw [Finset.sum_congr rfl fun k _ => hswapc k, Finset.sum_add_distrib, sum_offdiag_fin5, sum_offdiag_fin5]
        rw [fin5_facts.2.2.2.2.2.2.2.2.1]
        change _ = ∑ x ∈ ({0, 1} : Finset (Fin 7)) ×ˢ G_pairs,
            (R (u x.1 x.2.1) (u x.2.1 x.2.2) (u x.1 x.2.2) + R (u x.1 x.2.2) (u x.2.1 x.2.2) (u x.1 x.2.1))
        rw [Finset.sum_product, Finset.sum_pair (by decide : (0 : Fin 7) ≠ 1)]
        congr 1 <;> refine Finset.sum_congr rfl fun g _ => ?_
        · rw [hsym g.1 0, hsym g.2 0, hsym g.2 g.1]
        · rw [hsym g.1 1, hsym g.2 1, hsym g.2 g.1]
      rw [sTA, sTB, TG_R_sum R u hsym]
      simp only [Finset.sum_add_distrib]
    rw [hcard5]
    dsimp [gR] at h_edge ⊢
    simp only [Finset.sum_add_distrib] at h_edge h_tri ⊢
    rw [← Finset.mul_sum, h_edge, h_tri]
    ring
  have hdA_eq : dA = A (u 0 1) + (∑ pq ∈ B_pairs, ψBa (u pq.1 pq.2)) - 5 * ca -
      2 * (∑ y ∈ TA_set, (P (u y.1 y.2.1) (u y.1 y.2.2) (u y.2.1 y.2.2) + P (u y.1 y.2.1) (u y.2.1 y.2.2) (u y.1 y.2.2) +
        R (u y.1 y.2.2) (u y.2.1 y.2.2) (u y.1 y.2.1))) := by
    dsimp [dA]
    have hsplit : ∀ y ∈ TA_set, (A (u y.1 y.2.1) / 5 + ψBa (u y.1 y.2.2) + ψBa (u y.2.1 y.2.2) - ca -
        2 * (P (u y.1 y.2.1) (u y.1 y.2.2) (u y.2.1 y.2.2) + P (u y.1 y.2.1) (u y.2.1 y.2.2) (u y.1 y.2.2) +
          R (u y.1 y.2.2) (u y.2.1 y.2.2) (u y.1 y.2.1))) =
        A (u 0 1) / 5 + (ψBa (u 0 y.2.2) + ψBa (u 1 y.2.2)) - ca -
        2 * (P (u y.1 y.2.1) (u y.1 y.2.2) (u y.2.1 y.2.2) + P (u y.1 y.2.1) (u y.2.1 y.2.2) (u y.1 y.2.2) +
          R (u y.1 y.2.2) (u y.2.1 y.2.2) (u y.1 y.2.1)) := by
      intro y hy
      have h01 : y.1 = 0 ∧ y.2.1 = 1 := by
        have : ∀ y ∈ TA_set, y.1 = 0 ∧ y.2.1 = 1 := by decide +kernel
        exact this y hy
      rw [h01.1, h01.2]; ring
    rw [Finset.sum_congr rfl hsplit]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, TA_card_eq, ← Finset.mul_sum]
    have hBpsi : ∑ y ∈ TA_set, ψBa (u 0 y.2.2) + ∑ y ∈ TA_set, ψBa (u 1 y.2.2) = ∑ pq ∈ B_pairs, ψBa (u pq.1 pq.2) := by
      rw [TA_sum (fun k => ψBa (u 0 k)), TA_sum (fun k => ψBa (u 1 k)), B_pairs_sum (fun a b => ψBa (u a b))]
    linarith [hBpsi]
  have hdB_eq : dB = (∑ pq ∈ B_pairs, (B (u pq.1 pq.2) - ψBa (u pq.1 pq.2))) + 2 * (∑ pq ∈ G_pairs, ψCb (u pq.1 pq.2)) - 20 * cb -
      2 * (∑ y ∈ TB_set, (P (u y.1 y.2.1) (u y.1 y.2.2) (u y.2.1 y.2.2) + R (u y.1 y.2.1) (u y.2.1 y.2.2) (u y.1 y.2.2) +
        R (u y.1 y.2.2) (u y.2.1 y.2.2) (u y.1 y.2.1))) := by
    dsimp [dB]
    have hs : ∀ y : Fin 7 × Fin 7 × Fin 7,
        (n (u y.1 y.2.1) + n (u y.1 y.2.2) + ψCb (u y.2.1 y.2.2) - cb -
          2 * (P (u y.1 y.2.1) (u y.1 y.2.2) (u y.2.1 y.2.2) + R (u y.1 y.2.1) (u y.2.1 y.2.2) (u y.1 y.2.2) +
            R (u y.1 y.2.2) (u y.2.1 y.2.2) (u y.1 y.2.1))) =
        (n (u y.1 y.2.1) + n (u y.1 y.2.2)) + ψCb (u y.2.1 y.2.2) - cb -
          2 * (P (u y.1 y.2.1) (u y.1 y.2.2) (u y.2.1 y.2.2) + R (u y.1 y.2.1) (u y.2.1 y.2.2) (u y.1 y.2.2) +
            R (u y.1 y.2.2) (u y.2.1 y.2.2) (u y.1 y.2.1)) := fun _ => by ring
    rw [Finset.sum_congr rfl fun y _ => hs y]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, TB_card_eq, ← Finset.mul_sum]
    have hsumn : ∑ y ∈ TB_set, n (u y.1 y.2.1) + ∑ y ∈ TB_set, n (u y.1 y.2.2) =
        ∑ y ∈ TB_set, (n (u y.1 y.2.1) + n (u y.1 y.2.2)) := by
      rw [← Finset.sum_add_distrib]
    rw [hsumn, TB_B_edge_sum n u, TB_G_sum (fun a b => ψCb (u a b))]
    have h4n : 4 * ∑ pq ∈ B_pairs, n (u pq.1 pq.2) = ∑ pq ∈ B_pairs, (B (u pq.1 pq.2) - ψBa (u pq.1 pq.2)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun pq _ => by dsimp [n]; ring
    rw [h4n]
    simp only [Finset.sum_sub_distrib]
    norm_num
  have hdG_eq : dG = (∑ pq ∈ G_pairs, (C (u pq.1 pq.2) - 2 * ψCb (u pq.1 pq.2))) - 10 * cg -
      2 * (∑ y ∈ TG_set, (R (u y.1 y.2.1) (u y.1 y.2.2) (u y.2.1 y.2.2) + R (u y.1 y.2.1) (u y.2.1 y.2.2) (u y.1 y.2.2) +
        R (u y.1 y.2.2) (u y.2.1 y.2.2) (u y.1 y.2.1))) := by
    dsimp [dG]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, TG_card_eq, ← Finset.mul_sum]
    have hsumw : ∑ y ∈ TG_set, w (u y.1 y.2.1) + ∑ y ∈ TG_set, w (u y.1 y.2.2) + ∑ y ∈ TG_set, w (u y.2.1 y.2.2) =
        ∑ y ∈ TG_set, (w (u y.1 y.2.1) + w (u y.1 y.2.2) + w (u y.2.1 y.2.2)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    rw [hsumw, TG_G_edge_sum w u]
    have h3w : 3 * ∑ pq ∈ G_pairs, w (u pq.1 pq.2) = ∑ pq ∈ G_pairs, (C (u pq.1 pq.2) - 2 * ψCb (u pq.1 pq.2)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun pq _ => by dsimp [w]; ring
    rw [h3w]
    simp only [Finset.sum_sub_distrib]
    rw [← Finset.mul_sum]
    norm_num
  have hBsum : ∑ pq ∈ B_pairs, (B (u pq.1 pq.2) - ψBa (u pq.1 pq.2)) =
      (∑ pq ∈ B_pairs, HB (u pq.1 pq.2)) - (∑ pq ∈ B_pairs, gP (u pq.1 pq.2)) -
        (∑ pq ∈ B_pairs, gR (u pq.1 pq.2)) - ∑ pq ∈ B_pairs, ψBa (u pq.1 pq.2) := by
    simp only [B, Finset.sum_sub_distrib]
  have hCsum : ∑ pq ∈ G_pairs, (C (u pq.1 pq.2) - 2 * ψCb (u pq.1 pq.2)) =
      (∑ pq ∈ G_pairs, HC (u pq.1 pq.2)) - 2 * (∑ pq ∈ G_pairs, gR (u pq.1 pq.2)) -
        2 * ∑ pq ∈ G_pairs, ψCb (u pq.1 pq.2) := by
    simp only [C, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hTA_P : ∑ y ∈ TA_set, (P (u y.1 y.2.1) (u y.1 y.2.2) (u y.2.1 y.2.2) + P (u y.1 y.2.1) (u y.2.1 y.2.2) (u y.1 y.2.2) +
        R (u y.1 y.2.2) (u y.2.1 y.2.2) (u y.1 y.2.1)) =
      (∑ y ∈ TA_set, (P (u y.1 y.2.1) (u y.1 y.2.2) (u y.2.1 y.2.2) + P (u y.1 y.2.1) (u y.2.1 y.2.2) (u y.1 y.2.2))) +
        ∑ y ∈ TA_set, R (u y.1 y.2.2) (u y.2.1 y.2.2) (u y.1 y.2.1) := by rw [Finset.sum_add_distrib]
  have hTB_P : ∑ y ∈ TB_set, (P (u y.1 y.2.1) (u y.1 y.2.2) (u y.2.1 y.2.2) + R (u y.1 y.2.1) (u y.2.1 y.2.2) (u y.1 y.2.2) +
        R (u y.1 y.2.2) (u y.2.1 y.2.2) (u y.1 y.2.1)) =
      (∑ y ∈ TB_set, P (u y.1 y.2.1) (u y.1 y.2.2) (u y.2.1 y.2.2)) +
        ∑ y ∈ TB_set, (R (u y.1 y.2.1) (u y.2.1 y.2.2) (u y.1 y.2.2) + R (u y.1 y.2.2) (u y.2.1 y.2.2) (u y.1 y.2.1)) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hdA_eq, hdB_eq, hdG_eq, hBsum, hCsum, hTA_P, hTB_P, hSP_eq, hSR_eq]
  dsimp [A]
  linarith [hconst]

end Sphere.Work.M605
