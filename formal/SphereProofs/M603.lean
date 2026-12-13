import SphereTasks.Part6
import SphereWork.M603.Identity

namespace Sphere.Proofs

open scoped RealInnerProductSpace BigOperators
open Sphere.Tasks Sphere.Work.M603

private lemma dot_gram_nonneg {a b c : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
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
  have hba : ⟪b, a⟫ = u := real_inner_comm a b
  have hca : ⟪c, a⟫ = v := real_inner_comm a c
  have hcb : ⟪c, b⟫ = t := real_inner_comm b c
  have hP_eq : ⟪P, P⟫ = (1 - t ^ 2) * (1 - u ^ 2 - v ^ 2 - t ^ 2 + 2 * u * v * t) := by
    simp only [P, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, ha1, hb1, hc1, hba, hca, hcb]
    ring
  rw [hP_eq] at hP_nn
  have hpos : 0 < 1 - t ^ 2 := by nlinarith
  exact nonneg_of_mul_nonneg_right hP_nn hpos

private lemma inner_lt_one_of_ne {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hne : x ≠ y) :
    ⟪x, y⟫ < 1 := by
  have hpos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
  have hsq : ‖x - y‖ ^ 2 = 2 - 2 * ⟪x, y⟫ := by
    rw [norm_sub_sq_real, hx, hy]; ring
  linarith

private lemma sum_tri_K_eq_F_raw (u : Fin 7 → Fin 7 → ℝ) (hsym : ∀ a b, u a b = u b a) :
    ∑ i : Fin 7, ∑ j : Fin 7, ∑ l : Fin 7, K_poly (u i j) (u i l) (u j l) =
      ∑ i : Fin 7, ∑ j : Fin 7, ∑ l : Fin 7, F_raw (u i j) (u i l) (u j l) := by
  set S0 := ∑ i : Fin 7, ∑ j : Fin 7, ∑ l : Fin 7, F_raw (u i j) (u i l) (u j l)
  have h1 : (∑ i : Fin 7, ∑ j : Fin 7, ∑ l : Fin 7, F_raw (u i j) (u j l) (u i l)) = S0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hsym j i]
  have h2 : (∑ i : Fin 7, ∑ j : Fin 7, ∑ l : Fin 7, F_raw (u i l) (u i j) (u j l)) = S0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsym l j]
  have h3 : (∑ i : Fin 7, ∑ j : Fin 7, ∑ l : Fin 7, F_raw (u j l) (u i l) (u i j)) = S0 := by
    rw [Finset.sum_comm]
    calc ∑ j : Fin 7, ∑ i : Fin 7, ∑ l : Fin 7, F_raw (u j l) (u i l) (u i j)
        = ∑ j : Fin 7, ∑ l : Fin 7, ∑ i : Fin 7, F_raw (u j l) (u i l) (u i j) := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ l : Fin 7, ∑ j : Fin 7, ∑ i : Fin 7, F_raw (u j l) (u i l) (u i j) := Finset.sum_comm
      _ = S0 := by
            refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
            rw [hsym j l, hsym i l, hsym i j]
  have h4 : (∑ i : Fin 7, ∑ j : Fin 7, ∑ l : Fin 7, F_raw (u i l) (u j l) (u i j)) = S0 := by
    calc ∑ i : Fin 7, ∑ j : Fin 7, ∑ l : Fin 7, F_raw (u i l) (u j l) (u i j)
        = ∑ i : Fin 7, ∑ l : Fin 7, ∑ j : Fin 7, F_raw (u i l) (u j l) (u i j) := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ l : Fin 7, ∑ i : Fin 7, ∑ j : Fin 7, F_raw (u i l) (u j l) (u i j) := Finset.sum_comm
      _ = S0 := by
            refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hsym i l, hsym j l]
  have h5 : (∑ i : Fin 7, ∑ j : Fin 7, ∑ l : Fin 7, F_raw (u j l) (u i j) (u i l)) = S0 := by
    rw [Finset.sum_comm]
    calc ∑ j : Fin 7, ∑ i : Fin 7, ∑ l : Fin 7, F_raw (u j l) (u i j) (u i l)
        = ∑ j : Fin 7, ∑ l : Fin 7, ∑ i : Fin 7, F_raw (u j l) (u i j) (u i l) := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = S0 := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
            rw [hsym i j, hsym i l]
  simp only [K_poly, ← Finset.mul_sum]
  simp only [Finset.sum_add_distrib]
  rw [h1, h2, h3, h4, h5]
  ring

private def S2_set : Finset (Fin 7 × Fin 7) := Finset.univ.filter fun p => p.1 < p.2
private def S3_set : Finset (Fin 7 × Fin 7 × Fin 7) := Finset.univ.filter fun p => p.1 < p.2.1 ∧ p.2.1 < p.2.2

private def P1_pred (x : Fin 7 × Fin 7 × Fin 7) : Bool := x.1 == x.2.1 && x.2.1 == x.2.2
private def P3_pred (x : Fin 7 × Fin 7 × Fin 7) : Bool := x.1 != x.2.1 && x.1 != x.2.2 && x.2.1 != x.2.2
private def P2_pred (x : Fin 7 × Fin 7 × Fin 7) : Bool := !P1_pred x && !P3_pred x

private def sort3 (x : Fin 7 × Fin 7 × Fin 7) : Fin 7 × Fin 7 × Fin 7 :=
  let (a, b, c) := x
  let (a1, b1) := if a ≤ b then (a, b) else (b, a)
  let (b2, c1) := if b1 ≤ c then (b1, c) else (c, b1)
  let (a2, b3) := if a1 ≤ b2 then (a1, b2) else (b2, a1)
  (a2, b3, c1)

private def minMax2 (x : Fin 7 × Fin 7 × Fin 7) : Fin 7 × Fin 7 :=
  let (a, b, c) := x
  let p := if a == b then (a, c) else if a == c then (a, b) else (a, b)
  if p.1 ≤ p.2 then p else (p.2, p.1)

private theorem counts_fin7_ok :
    (Finset.univ.filter fun x => P1_pred x = true).card = 7 ∧
    S3_set.card = 35 ∧
    (∀ y ∈ S3_set, (Finset.univ.filter fun x => (P3_pred x && (sort3 x == y)) = true).card = 6) ∧
    (∀ pq ∈ S2_set, (Finset.univ.filter fun x => (P2_pred x && (minMax2 x == pq)) = true).card = 6) ∧
    (∀ pq ∈ S2_set, (S3_set.filter fun y =>
      ((y.1 == pq.1 && y.2.1 == pq.2) || (y.1 == pq.1 && y.2.2 == pq.2) || (y.2.1 == pq.1 && y.2.2 == pq.2)) = true).card = 5) := by
  decide +kernel

private lemma sort3_maps : ∀ x ∈ Finset.univ.filter fun x => P3_pred x = true, sort3 x ∈ S3_set := by
  decide +kernel

private lemma minMax2_maps : ∀ x ∈ Finset.univ.filter fun x => P2_pred x = true, minMax2 x ∈ S2_set := by
  decide +kernel

private lemma tri_edge_sum_sym (f : Fin 7 → Fin 7 → ℝ) :
    ∑ y ∈ S3_set, (f y.1 y.2.1 + f y.1 y.2.2 + f y.2.1 y.2.2) = 5 * ∑ pq ∈ S2_set, f pq.1 pq.2 := by
  have hsub : ∀ y ∈ S3_set,
      f y.1 y.2.1 + f y.1 y.2.2 + f y.2.1 y.2.2 =
        (∑ pq ∈ S2_set, if (y.1 == pq.1 && y.2.1 == pq.2) then f pq.1 pq.2 else 0) +
        (∑ pq ∈ S2_set, if (y.1 == pq.1 && y.2.2 == pq.2) then f pq.1 pq.2 else 0) +
        (∑ pq ∈ S2_set, if (y.2.1 == pq.1 && y.2.2 == pq.2) then f pq.1 pq.2 else 0) := by
    intro y hy
    simp only [S3_set, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have m1 : (y.1, y.2.1) ∈ S2_set := by simp [S2_set, hy.1]
    have m2 : (y.1, y.2.2) ∈ S2_set := by simp [S2_set, hy.1.trans hy.2]
    have m3 : (y.2.1, y.2.2) ∈ S2_set := by simp [S2_set, hy.2]
    have hs : ∀ (a b : Fin 7), (a, b) ∈ S2_set →
        (∑ pq ∈ S2_set, if (a == pq.1 && b == pq.2) then f pq.1 pq.2 else 0) = f a b := by
      intro a b hab
      have heq : ∀ pq : Fin 7 × Fin 7, (if (a == pq.1 && b == pq.2) then f pq.1 pq.2 else 0) =
          if pq = (a, b) then f a b else 0 := by
        intro pq
        by_cases h : pq = (a, b)
        · subst h; simp
        · have hb : (a == pq.1 && b == pq.2) = false := by
            by_contra h2; simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at h2
            exact h (Prod.ext h2.1.symm h2.2.symm)
          simp [h, hb]
      rw [Finset.sum_congr rfl fun pq _ => heq pq, Finset.sum_ite_eq']
      simp [hab]
    rw [hs _ _ m1, hs _ _ m2, hs _ _ m3]
  rw [Finset.sum_congr rfl hsub]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := S3_set), Finset.sum_comm (s := S3_set), Finset.sum_comm (s := S3_set)]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun pq hpq => ?_
  have h5 := counts_fin7_ok.2.2.2.2 pq hpq
  have hdisj : ∀ y ∈ S3_set,
      ((if (y.1 == pq.1 && y.2.1 == pq.2) then f pq.1 pq.2 else 0) +
       (if (y.1 == pq.1 && y.2.2 == pq.2) then f pq.1 pq.2 else 0) +
       (if (y.2.1 == pq.1 && y.2.2 == pq.2) then f pq.1 pq.2 else 0)) =
      (if ((y.1 == pq.1 && y.2.1 == pq.2) || (y.1 == pq.1 && y.2.2 == pq.2) || (y.2.1 == pq.1 && y.2.2 == pq.2)) = true then f pq.1 pq.2 else 0) := by
    intro y hy
    simp only [S3_set, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have h12 : y.1 ≠ y.2.1 := hy.1.ne
    have h13 : y.1 ≠ y.2.2 := (hy.1.trans hy.2).ne
    have h23 : y.2.1 ≠ y.2.2 := hy.2.ne
    have h3 : ∀ (b1 b2 b3 : Bool) (x : ℝ), ¬(b1 = true ∧ b2 = true) → ¬(b1 = true ∧ b3 = true) → ¬(b2 = true ∧ b3 = true) →
        (if b1 then x else 0) + (if b2 then x else 0) + (if b3 then x else 0) =
          if ((b1 || b2 || b3) = true) then x else 0 := by
      intro b1 b2 b3 x h12' h13' h23'
      cases b1 <;> cases b2 <;> cases b3 <;> simp_all
    refine h3 _ _ _ (f pq.1 pq.2) ?_ ?_ ?_ <;>
      intro ⟨ha, hb⟩ <;> simp only [Bool.and_eq_true, beq_iff_eq] at ha hb
    · exact h23 (ha.2.trans hb.2.symm)
    · exact h12 (ha.1.trans hb.1.symm)
    · exact h12 (ha.1.trans hb.1.symm)
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_congr rfl hdisj]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard : (S3_set.filter fun y =>
      ((y.1 == pq.1 && y.2.1 == pq.2) || (y.1 == pq.1 && y.2.2 == pq.2) || (y.2.1 == pq.1 && y.2.2 == pq.2)) = true).card = 5 := h5
  convert congrArg (fun k : ℕ => (k : ℝ) * f pq.1 pq.2) hcard using 2

private lemma K_P1_eq (K : ℝ → ℝ → ℝ → ℝ) (u : Fin 7 → Fin 7 → ℝ) (hdiag : ∀ i, u i i = 1)
    {x : Fin 7 × Fin 7 × Fin 7} (hx : P1_pred x = true) :
    K (u x.1 x.2.1) (u x.1 x.2.2) (u x.2.1 x.2.2) = K 1 1 1 := by
  simp only [P1_pred, Bool.and_eq_true, beq_iff_eq] at hx
  rcases hx with ⟨h1, h2⟩
  rw [h1, h2, hdiag x.2.2]

private lemma p2_pred_cases : ∀ a b c : Fin 7, P2_pred (a, b, c) = true →
    (a = b ∧ a ≠ c) ∨ (a = c ∧ a ≠ b) ∨ (b = c ∧ a ≠ b) := by decide

private lemma K_P2_eq (K : ℝ → ℝ → ℝ → ℝ)
    (hK : ∀ a b c : ℝ, K a b c = K a c b ∧ K a b c = K b a c ∧ K a b c = K b c a ∧ K a b c = K c a b ∧ K a b c = K c b a)
    (u : Fin 7 → Fin 7 → ℝ) (hsym : ∀ i j, u i j = u j i) (hdiag : ∀ i, u i i = 1)
    {pq : Fin 7 × Fin 7} {z : Fin 7 × Fin 7 × Fin 7}
    (hz : P2_pred z = true) (hm : minMax2 z = pq) :
    K (u z.1 z.2.1) (u z.1 z.2.2) (u z.2.1 z.2.2) = K (u pq.1 pq.2) (u pq.1 pq.2) 1 := by
  rcases z with ⟨a, b, c⟩
  have h2eq := p2_pred_cases a b c hz
  subst hm
  unfold minMax2
  dsimp only
  by_cases hab : a = b
  · subst hab
    simp only [beq_self_eq_true, ↓reduceIte]
    split_ifs <;> dsimp only <;> rw [hdiag a]
    · exact (hK 1 (u a c) (u a c)).2.2.2.2
    · rw [hsym c a]; exact (hK 1 (u a c) (u a c)).2.2.2.2
  · by_cases hac : a = c
    · subst hac
      have hbe : (a == b) = false := beq_false_of_ne hab
      simp only [hbe, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
      split_ifs <;> dsimp only <;> rw [hdiag a, hsym b a]
      · exact (hK (u a b) 1 (u a b)).1
      · exact (hK (u a b) 1 (u a b)).1
    · have hbc : b = c := by rcases h2eq with h | h | h <;> tauto
      subst hbc
      have hbe : (a == b) = false := beq_false_of_ne hab
      simp only [hbe, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> dsimp only <;> rw [hdiag b]
      · rw [hsym b a]

private lemma K_P3_eq (K : ℝ → ℝ → ℝ → ℝ)
    (hK : ∀ a b c : ℝ, K a b c = K a c b ∧ K a b c = K b a c ∧ K a b c = K b c a ∧ K a b c = K c a b ∧ K a b c = K c b a)
    (u : Fin 7 → Fin 7 → ℝ) (hsym : ∀ i j, u i j = u j i)
    {z y : Fin 7 × Fin 7 × Fin 7} (hy : sort3 z = y) :
    K (u z.1 z.2.1) (u z.1 z.2.2) (u z.2.1 z.2.2) = K (u y.1 y.2.1) (u y.1 y.2.2) (u y.2.1 y.2.2) := by
  rcases z with ⟨a, b, c⟩
  unfold sort3 at hy
  dsimp only at hy
  split_ifs at hy <;> rw [← hy] <;> dsimp only
  all_goals
    first
    | (rw [hsym c b]; exact (hK (u a b) (u a c) (u b c)).2.1)
    | (rw [hsym b a]; exact (hK (u a b) (u a c) (u b c)).1)
    | (rw [hsym b a, hsym c a]; exact (hK (u a b) (u a c) (u b c)).2.2.2.1)
    | (rw [hsym c a, hsym c b]; exact (hK (u a b) (u a c) (u b c)).2.2.1)
    | (rw [hsym c b, hsym c a, hsym b a]; exact (hK (u a b) (u a c) (u b c)).2.2.2.2)

private lemma S_all_decomp (K : ℝ → ℝ → ℝ → ℝ)
    (hK : ∀ a b c : ℝ, K a b c = K a c b ∧ K a b c = K b a c ∧ K a b c = K b c a ∧ K a b c = K c a b ∧ K a b c = K c b a)
    (u : Fin 7 → Fin 7 → ℝ) (hsym : ∀ i j, u i j = u j i) (hdiag : ∀ i, u i i = 1) :
    ∑ i : Fin 7, ∑ j : Fin 7, ∑ l : Fin 7, K (u i j) (u i l) (u j l) =
      7 * K 1 1 1 +
      6 * (∑ pq ∈ S2_set, K (u pq.1 pq.2) (u pq.1 pq.2) 1) +
      6 * (∑ y ∈ S3_set, K (u y.1 y.2.1) (u y.1 y.2.2) (u y.2.1 y.2.2)) := by
  let g : Fin 7 × Fin 7 × Fin 7 → ℝ := fun x => K (u x.1 x.2.1) (u x.1 x.2.2) (u x.2.1 x.2.2)
  have hflat : (∑ i : Fin 7, ∑ j : Fin 7, ∑ l : Fin 7, K (u i j) (u i l) (u j l)) =
      ∑ x : Fin 7 × Fin 7 × Fin 7, g x := by
    simp only [g, Fintype.sum_prod_type]
  rw [hflat]
  have hpart : (∑ x : Fin 7 × Fin 7 × Fin 7, g x) =
      (∑ x ∈ Finset.univ.filter fun x => P1_pred x = true, g x) +
      (∑ x ∈ Finset.univ.filter fun x => P2_pred x = true, g x) +
      (∑ x ∈ Finset.univ.filter fun x => P3_pred x = true, g x) := by
    have hdisj1 : Disjoint (Finset.univ.filter fun x => P1_pred x = true) (Finset.univ.filter fun x => P2_pred x = true) := by
      rw [Finset.disjoint_filter]; intro x _ h1 h2; simp [P2_pred, h1] at h2
    have hdisj2 : Disjoint ((Finset.univ.filter fun x => P1_pred x = true) ∪ (Finset.univ.filter fun x => P2_pred x = true))
        (Finset.univ.filter fun x => P3_pred x = true) := by
      rw [Finset.disjoint_left]; intro x hx h3
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx h3
      rcases hx with h1 | h2
      · simp [P1_pred, P3_pred] at h1 h3; omega
      · simp [P2_pred, h3] at h2
    have hunion : ((Finset.univ.filter fun x => P1_pred x = true) ∪ (Finset.univ.filter fun x => P2_pred x = true) ∪
        (Finset.univ.filter fun x => P3_pred x = true) : Finset (Fin 7 × Fin 7 × Fin 7)) = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases h1 : P1_pred x = true
      · exact Or.inl (Or.inl h1)
      · by_cases h3 : P3_pred x = true
        · exact Or.inr h3
        · exact Or.inl (Or.inr (by simp [P2_pred, h1, h3]))
    calc ∑ x : Fin 7 × Fin 7 × Fin 7, g x
        = ∑ x ∈ (Finset.univ.filter fun x => P1_pred x = true) ∪ (Finset.univ.filter fun x => P2_pred x = true) ∪
            (Finset.univ.filter fun x => P3_pred x = true), g x := by rw [hunion]
      _ = (∑ x ∈ (Finset.univ.filter fun x => P1_pred x = true) ∪ (Finset.univ.filter fun x => P2_pred x = true), g x) +
            ∑ x ∈ Finset.univ.filter fun x => P3_pred x = true, g x := Finset.sum_union hdisj2
      _ = (∑ x ∈ Finset.univ.filter fun x => P1_pred x = true, g x) +
            (∑ x ∈ Finset.univ.filter fun x => P2_pred x = true, g x) +
            ∑ x ∈ Finset.univ.filter fun x => P3_pred x = true, g x := by rw [Finset.sum_union hdisj1]
  rw [hpart]
  have hp1 : (∑ x ∈ Finset.univ.filter fun x => P1_pred x = true, g x) = 7 * K 1 1 1 := by
    rw [Finset.sum_congr rfl fun x hx => K_P1_eq K u hdiag (Finset.mem_filter.mp hx).2]
    rw [Finset.sum_const, nsmul_eq_mul, counts_fin7_ok.1]; norm_num
  have hp2 : (∑ x ∈ Finset.univ.filter fun x => P2_pred x = true, g x) = 6 * ∑ pq ∈ S2_set, K (u pq.1 pq.2) (u pq.1 pq.2) 1 := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun x hx => minMax2_maps x hx) g]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun pq hpq => ?_
    have hcongr : ∑ x ∈ (Finset.univ.filter fun x => P2_pred x = true).filter (fun x => minMax2 x = pq), g x =
        ∑ _ ∈ (Finset.univ.filter fun x => P2_pred x = true).filter (fun x => minMax2 x = pq), K (u pq.1 pq.2) (u pq.1 pq.2) 1 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact K_P2_eq K hK u hsym hdiag hx.1 hx.2
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ.filter fun x => P2_pred x = true).filter (fun x => minMax2 x = pq)).card = 6 := by
      have h6 := counts_fin7_ok.2.2.2.1 pq hpq
      convert h6 using 2
      ext x; simp [Finset.filter_filter, Bool.and_eq_true, beq_iff_eq]
    rw [hcard]; norm_num
  have hp3 : (∑ x ∈ Finset.univ.filter fun x => P3_pred x = true, g x) = 6 * ∑ y ∈ S3_set, K (u y.1 y.2.1) (u y.1 y.2.2) (u y.2.1 y.2.2) := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun x hx => sort3_maps x hx) g]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hcongr : ∑ x ∈ (Finset.univ.filter fun x => P3_pred x = true).filter (fun x => sort3 x = y), g x =
        ∑ _ ∈ (Finset.univ.filter fun x => P3_pred x = true).filter (fun x => sort3 x = y), K (u y.1 y.2.1) (u y.1 y.2.2) (u y.2.1 y.2.2) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact K_P3_eq K hK u hsym hx.2
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ.filter fun x => P3_pred x = true).filter (fun x => sort3 x = y)).card = 6 := by
      have h6 := counts_fin7_ok.2.2.1 y hy
      convert h6 using 2
      ext x; simp [Finset.filter_filter, Bool.and_eq_true, beq_iff_eq]
    rw [hcard]; norm_num
  rw [hp1, hp2, hp3]

private lemma m603_sum_id (H : ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (hK : ∀ a b c : ℝ, K a b c = K a c b ∧ K a b c = K b a c ∧ K a b c = K b c a ∧ K a b c = K c a b ∧ K a b c = K c b a)
    (u : Fin 7 → Fin 7 → ℝ) (hsym : ∀ i j, u i j = u j i) (hdiag : ∀ i, u i i = 1) (E0 : ℝ) :
    let hfn : ℝ → ℝ := fun t => H t / 3 - K t t 1
    (3 / 5 : ℝ) * ∑ y ∈ S3_set,
        ((hfn (u y.1 y.2.1) + hfn (u y.1 y.2.2) + hfn (u y.2.1 y.2.2)) -
          E0 / 21 - 5 * K (u y.1 y.2.1) (u y.1 y.2.2) (u y.2.1 y.2.2) - K 1 1 1 / 6) +
      (1 / 2 : ℝ) * ∑ i : Fin 7, ∑ j : Fin 7, ∑ l : Fin 7, K (u i j) (u i l) (u j l) =
      (∑ pq ∈ S2_set, H (u pq.1 pq.2)) - E0 := by
  intro hfn
  have ht1 : ∑ y ∈ S3_set, (hfn (u y.1 y.2.1) + hfn (u y.1 y.2.2) + hfn (u y.2.1 y.2.2)) =
      5 * ∑ pq ∈ S2_set, hfn (u pq.1 pq.2) := tri_edge_sum_sym (fun p q => hfn (u p q))
  have hH_split : ∑ pq ∈ S2_set, hfn (u pq.1 pq.2) =
      (1 / 3 : ℝ) * (∑ pq ∈ S2_set, H (u pq.1 pq.2)) - ∑ pq ∈ S2_set, K (u pq.1 pq.2) (u pq.1 pq.2) 1 := by
    simp only [hfn, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun pq _ => ?_; ring
  have hc1 : ∑ _ ∈ S3_set, (E0 / 21) = 35 * (E0 / 21) := by
    rw [Finset.sum_const, nsmul_eq_mul, counts_fin7_ok.2.1]; norm_num
  have hc2 : ∑ _ ∈ S3_set, (K 1 1 1 / 6) = 35 * (K 1 1 1 / 6) := by
    rw [Finset.sum_const, nsmul_eq_mul, counts_fin7_ok.2.1]; norm_num
  have ht2 : ∑ y ∈ S3_set, (5 * K (u y.1 y.2.1) (u y.1 y.2.2) (u y.2.1 y.2.2)) =
      5 * ∑ y ∈ S3_set, K (u y.1 y.2.1) (u y.1 y.2.2) (u y.2.1 y.2.2) := by
    rw [← Finset.mul_sum]
  simp only [Finset.sum_sub_distrib]
  rw [ht1, hH_split, hc1, hc2, ht2, S_all_decomp K hK u hsym hdiag]
  ring

theorem verifiedM603 (hM601 : M601) : M603 := by
  intro X hcfg hle
  have hUnit : UnitPoints X := hcfg.2
  have hInj : Function.Injective X := hcfg.1
  let u : Fin 7 → Fin 7 → ℝ := fun i j => ⟪X i, X j⟫
  have hu_sym : ∀ i j, u i j = u j i := fun i j => real_inner_comm (X j) (X i)
  have hu_diag : ∀ i, u i i = 1 := fun i => by simp [u, hUnit i]
  have hu_bnd : ∀ i j, i ≠ j → -(9 : ℝ) / 10 ≤ u i j ∧ u i j < 1 := by
    intro i j hne
    have hlt : u i j < 1 := inner_lt_one_of_ne (hUnit i) (hUnit j) (hInj.ne hne)
    have hge : -(9 : ℝ) / 10 ≤ u i j := by
      rcases lt_or_gt_of_ne hne with hij | hji
      · exact hle _ ⟨i, j, hij, rfl⟩
      · rw [hu_sym]; exact hle _ ⟨j, i, hji, rfl⟩
    exact ⟨hge, hlt⟩
  let hfn : ℝ → ℝ := fun t => H_val t / 3 - K_poly t t 1
  have hT3_nn : 0 ≤ ∑ y ∈ S3_set,
      ((hfn (u y.1 y.2.1) + hfn (u y.1 y.2.2) + hfn (u y.2.1 y.2.2)) -
        (e_num : ℝ) / e_den / 21 - 5 * K_poly (u y.1 y.2.1) (u y.1 y.2.2) (u y.2.1 y.2.2) - K_poly 1 1 1 / 6) := by
    refine Finset.sum_nonneg fun y hy => ?_
    simp only [S3_set, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have h12 := hu_bnd y.1 y.2.1 hy.1.ne
    have h13 := hu_bnd y.1 y.2.2 (hy.1.trans hy.2).ne
    have h23 := hu_bnd y.2.1 y.2.2 hy.2.ne
    have hdet := dot_gram_nonneg (hUnit y.1) (hUnit y.2.1) (hUnit y.2.2) (by linarith [h23.1]) h23.2 rfl
    exact m603_sos_bound (u y.1 y.2.1) (u y.1 y.2.2) (u y.2.1 y.2.2)
      h12.1 h12.2.le h13.1 h13.2.le h23.1 h23.2.le hdet
  have hSall_nn : 0 ≤ ∑ i : Fin 7, ∑ j : Fin 7, ∑ l : Fin 7, K_poly (u i j) (u i l) (u j l) := by
    rw [sum_tri_K_eq_F_raw u hu_sym]
    have hsum_F : ∀ i : Fin 7, 0 ≤ ∑ j : Fin 7, ∑ l : Fin 7, F_raw (u i j) (u i l) (u j l) := by
      intro i
      have hp0 := hM601 7 6 0 X i (fun a b => (((F0_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (F0_den : ℝ)) hUnit F0_psd
      have hp1 := hM601 7 5 1 X i (fun a b => (((F1_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (F1_den : ℝ)) hUnit F1_psd
      have hp2 := hM601 7 4 2 X i (fun a b => (((F2_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (F2_den : ℝ)) hUnit F2_psd
      have hp3 := hM601 7 3 3 X i (fun a b => (((F3_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (F3_den : ℝ)) hUnit F3_psd
      have hswap : ∀ {n : ℕ} (k : ℕ) (M : Fin n → Fin n → ℝ),
          (∑ j : Fin 7, ∑ l : Fin 7, (∑ a : Fin n, ∑ b : Fin n, M a b * (u i j) ^ a.val * (u i l) ^ b.val) *
            projectedPower (u i j) (u i l) (u j l) k) =
          ∑ j : Fin 7, ∑ l : Fin 7, ∑ a : Fin n, ∑ b : Fin n,
            M a b * (u i j) ^ a.val * (u i l) ^ b.val * projectedPower (u i j) (u i l) (u j l) k := by
        intro n k M
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_mul ..
      have hF_eq : (∑ j : Fin 7, ∑ l : Fin 7, F_raw (u i j) (u i l) (u j l)) =
          (∑ j : Fin 7, ∑ l : Fin 7, ∑ a : Fin 6, ∑ b : Fin 6,
            (((F0_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (F0_den : ℝ) * (u i j) ^ a.val * (u i l) ^ b.val *
              projectedPower (u i j) (u i l) (u j l) 0) +
          (∑ j : Fin 7, ∑ l : Fin 7, ∑ a : Fin 5, ∑ b : Fin 5,
            (((F1_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (F1_den : ℝ) * (u i j) ^ a.val * (u i l) ^ b.val *
              projectedPower (u i j) (u i l) (u j l) 1) +
          (∑ j : Fin 7, ∑ l : Fin 7, ∑ a : Fin 4, ∑ b : Fin 4,
            (((F2_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (F2_den : ℝ) * (u i j) ^ a.val * (u i l) ^ b.val *
              projectedPower (u i j) (u i l) (u j l) 2) +
          (∑ j : Fin 7, ∑ l : Fin 7, ∑ a : Fin 3, ∑ b : Fin 3,
            (((F3_Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (F3_den : ℝ) * (u i j) ^ a.val * (u i l) ^ b.val *
              projectedPower (u i j) (u i l) (u j l) 3) := by
        unfold F_raw
        simp only [Finset.sum_add_distrib, ← hswap]
      rw [hF_eq]
      exact add_nonneg (add_nonneg (add_nonneg hp0 hp1) hp2) hp3
    exact Finset.sum_nonneg fun i _ => hsum_F i
  have hid : (3 / 5 : ℝ) * ∑ y ∈ S3_set,
        ((hfn (u y.1 y.2.1) + hfn (u y.1 y.2.2) + hfn (u y.2.1 y.2.2)) -
          (e_num : ℝ) / e_den / 21 - 5 * K_poly (u y.1 y.2.1) (u y.1 y.2.2) (u y.2.1 y.2.2) - K_poly 1 1 1 / 6) +
      (1 / 2 : ℝ) * ∑ i : Fin 7, ∑ j : Fin 7, ∑ l : Fin 7, K_poly (u i j) (u i l) (u j l) =
      (∑ pq ∈ S2_set, H_val (u pq.1 pq.2)) - (e_num : ℝ) / e_den :=
    m603_sum_id H_val K_poly K_poly_sym_perm u hu_sym hu_diag ((e_num : ℝ) / e_den)
  have hle_H : (e_num : ℝ) / e_den ≤ ∑ pq ∈ S2_set, H_val (u pq.1 pq.2) := by
    have htot : 0 ≤ (3 / 5 : ℝ) * ∑ y ∈ S3_set,
        ((hfn (u y.1 y.2.1) + hfn (u y.1 y.2.2) + hfn (u y.2.1 y.2.2)) -
          (e_num : ℝ) / e_den / 21 - 5 * K_poly (u y.1 y.2.1) (u y.1 y.2.2) (u y.2.1 y.2.2) - K_poly 1 1 1 / 6) +
        (1 / 2 : ℝ) * ∑ i : Fin 7, ∑ j : Fin 7, ∑ l : Fin 7, K_poly (u i j) (u i l) (u j l) :=
      add_nonneg (mul_nonneg (by norm_num) hT3_nn) (mul_nonneg (by norm_num) hSall_nn)
    rw [hid] at htot
    linarith
  have hH_le_E : ∑ pq ∈ S2_set, H_val (u pq.1 pq.2) ≤ Energy (dot rieszTwo) X := by
    have hE : Energy (dot rieszTwo) X = ∑ pq ∈ S2_set, rieszTwo (u pq.1 pq.2) := by
      unfold Energy dot S2_set
      simp only [u, Finset.sum_filter, Fintype.sum_prod_type]
    rw [hE]
    refine Finset.sum_le_sum fun pq hpq => ?_
    simp only [S2_set, Finset.mem_filter, Finset.mem_univ, true_and] at hpq
    have hb := hu_bnd pq.1 pq.2 hpq.ne
    exact H_val_le_rieszTwo hb.1 hb.2
  have he_eq : (41 : ℝ) / 4 + 140737488355 / 140737488355328 = (e_num : ℝ) / e_den := by
    unfold e_num e_den; norm_num
  linarith

end Sphere.Proofs
