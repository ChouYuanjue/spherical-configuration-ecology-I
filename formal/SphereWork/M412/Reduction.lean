import SphereWork.M412.Moments
import SphereWork.M412.Cap
import SphereWork.M412.Q8

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Sphere Sphere.Tasks

namespace Sphere.Proofs.M412Aux

/-! ### Partition of the 28 edges around the maximal edge -/

def pairWith (a i : Fin 8) : Fin 8 × Fin 8 := if a < i then (a, i) else (i, a)

def restEdges (a b : Fin 8) : Finset (Fin 8 × Fin 8) :=
  edgeSet.filter (fun e => e.1 ≠ a ∧ e.2 ≠ a ∧ e.1 ≠ b ∧ e.2 ≠ b)

def R6 (a b : Fin 8) : Finset (Fin 8) := (Finset.univ.erase a).erase b

private lemma sum_image_pairWith (a : Fin 8) (s : Finset (Fin 8))
    (hinj : Set.InjOn (pairWith a) s) (f : Fin 8 × Fin 8 → ℝ) :
    ∑ i ∈ s, f (pairWith a i) = ∑ e ∈ s.image (pairWith a), f e := by
  rw [Finset.sum_image]
  exact hinj

set_option maxHeartbeats 1000000 in
lemma sum_edgeSet_split (a b : Fin 8) (hab : a < b) (f : Fin 8 × Fin 8 → ℝ) :
    ∑ e ∈ edgeSet, f e = f (a,b) +
      ∑ i ∈ R6 a b, (f (pairWith a i) + f (pairWith b i)) +
      ∑ e ∈ restEdges a b, f e := by
  let A := (R6 a b).image (pairWith a)
  let B := (R6 a b).image (pairWith b)
  let C := restEdges a b
  have hdecomp : edgeSet = insert (a,b) (A ∪ B ∪ C) := by
    fin_cases a <;> fin_cases b <;> simp_all [edgeSet, R6, pairWith, restEdges, A, B, C] <;> decide
  have hnot : (a,b) ∉ A ∪ B ∪ C := by
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide
  have hdisjAB : Disjoint A B := by
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide
  have hdisjC : Disjoint (A ∪ B) C := by
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide
  have hinjA : Set.InjOn (pairWith a) (R6 a b) := by
    intro x _ y _ hxy
    unfold pairWith at hxy
    split_ifs at hxy with h1 h2
    · exact congrArg Prod.snd hxy
    · simp_all
    · simp_all
    · exact congrArg Prod.fst hxy
  have hinjB : Set.InjOn (pairWith b) (R6 a b) := by
    intro x _ y _ hxy
    unfold pairWith at hxy
    split_ifs at hxy with h1 h2
    · exact congrArg Prod.snd hxy
    · simp_all
    · simp_all
    · exact congrArg Prod.fst hxy
  rw [hdecomp, Finset.sum_insert hnot, Finset.sum_union hdisjC, Finset.sum_union hdisjAB]
  rw [← sum_image_pairWith a (R6 a b) hinjA, ← sum_image_pairWith b (R6 a b) hinjB]
  simp only [Finset.sum_add_distrib]
  ring

lemma sum_edgeSet_eq_energy (f : ℝ → ℝ) (X : Points 8) :
    (∑ e ∈ edgeSet, f (dGram X e.1 e.2)) = Energy (dot f) X := by
  unfold edgeSet Energy dot
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_filter]
  rfl

lemma polyEnergy_edge (ca cb cd ce : ℝ) (X : Points 8) :
    polyEnergy ca cb cd ce X =
      ∑ e ∈ edgeSet,
        (ca + cb * dGram X e.1 e.2 + cd * dGram X e.1 e.2 ^ 2 +
          ce * dGram X e.1 e.2 ^ 3) := by
  unfold polyEnergy
  rw [← sum_edgeSet_eq_energy]

/-! ### Midpoint and chord variables -/

def zOf (X : Points 8) (a b i : Fin 8) : ℝ :=
  (dGram X a i + dGram X b i) / 2

def wOf (X : Points 8) (a b i : Fin 8) : ℝ :=
  (dGram X a i - dGram X b i) / 2

lemma zOf_add_wOf (X : Points 8) (a b i : Fin 8) :
    zOf X a b i + wOf X a b i = dGram X a i := by
  unfold zOf wOf; ring

lemma zOf_sub_wOf (X : Points 8) (a b i : Fin 8) :
    zOf X a b i - wOf X a b i = dGram X b i := by
  unfold zOf wOf; ring

lemma dGram_pairWith_left (X : Points 8) (a i : Fin 8) :
    dGram X (pairWith a i).1 (pairWith a i).2 = dGram X a i := by
  unfold pairWith dGram
  split_ifs with h
  · rfl
  · exact real_inner_comm _ _

lemma dGram_pairWith_right (X : Points 8) (a i : Fin 8) :
    dGram X (pairWith a i).1 (pairWith a i).2 = ⟪X a, X i⟫ :=
  dGram_pairWith_left X a i

lemma dGram_mem_Icc {X : Points 8} (hX : UnitPoints X) (i j : Fin 8) :
    dGram X i j ∈ Set.Icc (-1 : ℝ) 1 :=
  inner_mem_Icc_of_unit (hX i) (hX j)

/-! ### The polynomials R, V, L and the (5.9) expression -/

def sig : ℝ := 153 / 100

def Rpoly (n : ℕ) (ca cb cd ce : ℝ) (t : ℝ) : ℝ :=
  ((1 + t) / sig) ^ n - (ca + cb * t + cd * t ^ 2 + ce * t ^ 3)

def Vpoly (n : ℕ) (ca cb cd ce f g j k l m : ℝ) (t u : ℝ) : ℝ :=
  Rpoly n ca cb cd ce t + Rpoly n ca cb cd ce u -
    Qfun f g j k l m ((t + u) / 2) ((t - u) / 2)

def Lfun (tau alpha beta : ℝ) (t : ℝ) : ℝ := alpha + beta * (t - tau)

def Eexpr (n : ℕ) (ca cb cd ce f g j kcoef l m tau alpha beta r : ℝ) (kidx : Fin 3) : ℝ :=
  Rpoly n ca cb cd ce r +
    (28 * ca - 4 * cb + (20 / 3) * cd - 4 * ce) +
    (8 * f + (8 / 3) * (j * ((1 + r) / 2) + l * ((1 - r) / 2)) -
      2 * Qfun f g j kcoef l m ((1 + r) / 2) ((1 - r) / 2)) -
    q8Ref n / sig ^ n -
    c1f g kcoef ((1 + r) / 2) m ((1 - r) / 2) /
      (4 * (cb / 2 + 3 * ce / 10)) -
    c2f j l ((1 + r) / 2) ((1 - r) / 2) / (4 * (cd / 2)) -
    c3f kcoef m ((1 + r) / 2) ((1 - r) / 2) / (4 * (ce / 2)) +
    (kidx.val : ℝ) * alpha - beta * (r - tau)

lemma pairWith_a_ne_b {a b i : Fin 8} (ha : i ≠ a) (hb : i ≠ b) (hab : a ≠ b) :
    pairWith a i ≠ pairWith b i := by
  intro h
  unfold pairWith at h
  split_ifs at h with h1 h2
  · exact hab (congrArg Prod.fst h)
  · exact (Ne.symm ha) (congrArg Prod.fst h)
  · exact hb (congrArg Prod.fst h)
  · exact hab (congrArg Prod.snd h)

lemma R_add_R_eq_V_add_Q (n : ℕ) (ca cb cd ce f g j kcoef l m : ℝ)
    (z w : ℝ) :
    Rpoly n ca cb cd ce (z + w) + Rpoly n ca cb cd ce (z - w) =
      Vpoly n ca cb cd ce f g j kcoef l m (z + w) (z - w) +
        Qfun f g j kcoef l m z w := by
  unfold Vpoly
  ring

lemma Qfun_neg_w (f g j k l m z w : ℝ) :
    Qfun f g j k l m z (-w) = Qfun f g j k l m z w := by
  unfold Qfun
  ring

lemma Vpoly_symm (n : ℕ) (ca cb cd ce f g j k l m : ℝ) (t u : ℝ) :
    Vpoly n ca cb cd ce f g j k l m t u =
      Vpoly n ca cb cd ce f g j k l m u t := by
  unfold Vpoly
  have h1 : (u + t) / 2 = (t + u) / 2 := by ring
  have h2 : (u - t) / 2 = -((t - u) / 2) := by ring
  rw [h1, h2, Qfun_neg_w]
  ring

lemma split_R_lower (n : ℕ) (ca cb cd ce f g j kcoef l m tau alpha beta : ℝ)
    (kidx : Fin 3)
    (hβ : 0 ≤ beta)
    (hR0 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ Rpoly n ca cb cd ce t)
    (hV0 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      0 ≤ Vpoly n ca cb cd ce f g j kcoef l m t u)
    (hRL : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      Lfun tau alpha beta t ≤ Rpoly n ca cb cd ce t)
    (hVL : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      Lfun tau alpha beta t ≤ Vpoly n ca cb cd ce f g j kcoef l m t u)
    (hVLL : kidx.val = 2 →
      ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
        Lfun tau alpha beta t + Lfun tau alpha beta u ≤
          Vpoly n ca cb cd ce f g j kcoef l m t u)
    (X : Points 8) (hX : UnitPoints X) (a b : Fin 8) (hab : a < b)
    (A : Finset (Fin 8 × Fin 8))
    (hAcard : A.card = kidx.val + 1)
    (hAord : ∀ e ∈ A, e.1 < e.2) (hmem : (a, b) ∈ A)
    (hmax : ∀ e ∈ A, dGram X e.1 e.2 ≤ dGram X a b)
    (hsumA : ((kidx.val + 1 : ℕ) : ℝ) * tau ≤ ∑ e ∈ A, dGram X e.1 e.2) :
    ∑ e ∈ edgeSet, Rpoly n ca cb cd ce (dGram X e.1 e.2) ≥
      Rpoly n ca cb cd ce (dGram X a b) +
        (∑ i ∈ R6 a b, Qfun f g j kcoef l m (zOf X a b i) (wOf X a b i)) +
        ((kidx.val : ℝ) * alpha - beta * (dGram X a b - tau)) := by
  classical
  let B : Finset (Fin 8 × Fin 8) := A.erase (a, b)
  have hBsub : B ⊆ A := Finset.erase_subset _ _
  have hBcard : B.card = kidx.val := by
    have h := Finset.card_erase_add_one (s := A) (a := (a, b)) hmem
    dsimp [B]
    omega
  have hBnot_ab : (a, b) ∉ B := by simp [B]
  have hA_sub_edge : A ⊆ edgeSet := by
    intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, hAord e he⟩
  -- pointwise bound on a single adjacent pair
  have hadj : ∀ i ∈ R6 a b,
      Qfun f g j kcoef l m (zOf X a b i) (wOf X a b i) +
        (if pairWith a i ∈ B then Lfun tau alpha beta (dGram X a i) else 0) +
        (if pairWith b i ∈ B then Lfun tau alpha beta (dGram X b i) else 0) ≤
      Rpoly n ca cb cd ce (dGram X (pairWith a i).1 (pairWith a i).2) +
        Rpoly n ca cb cd ce (dGram X (pairWith b i).1 (pairWith b i).2) := by
    intro i hi
    have hia : i ≠ a := by
      simp [R6] at hi
      exact hi.2
    have hib : i ≠ b := by
      simp [R6] at hi
      exact hi.1
    have hneq : pairWith a i ≠ pairWith b i :=
      pairWith_a_ne_b hia hib (ne_of_lt hab)
    set t1 := dGram X (pairWith a i).1 (pairWith a i).2
    set t2 := dGram X (pairWith b i).1 (pairWith b i).2
    have ht1eq : t1 = dGram X a i := dGram_pairWith_left X a i
    have ht2eq : t2 = dGram X b i := dGram_pairWith_left X b i
    have ht1 : t1 ∈ Set.Icc (-1 : ℝ) 1 := dGram_mem_Icc hX _ _
    have ht2 : t2 ∈ Set.Icc (-1 : ℝ) 1 := dGram_mem_Icc hX _ _
    have hzw : Rpoly n ca cb cd ce t1 + Rpoly n ca cb cd ce t2 =
        Vpoly n ca cb cd ce f g j kcoef l m t1 t2 +
          Qfun f g j kcoef l m (zOf X a b i) (wOf X a b i) := by
      have h1 : t1 = zOf X a b i + wOf X a b i := by
        rw [ht1eq]; exact (zOf_add_wOf X a b i).symm
      have h2 : t2 = zOf X a b i - wOf X a b i := by
        rw [ht2eq]; exact (zOf_sub_wOf X a b i).symm
      rw [h1, h2]
      exact R_add_R_eq_V_add_Q n ca cb cd ce f g j kcoef l m _ _
    by_cases hpa : pairWith a i ∈ B <;> by_cases hpb : pairWith b i ∈ B
    · -- both marked
      have hcard2 : 2 ≤ B.card := by
        have hsub : ({pairWith a i, pairWith b i} : Finset (Fin 8 × Fin 8)) ⊆ B := by
          intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl <;> assumption
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair hneq] at hc
        exact hc
      have hk2 : kidx.val = 2 := by omega
      have hV := hVLL hk2 t1 ht1 t2 ht2
      simp only [if_pos hpa, if_pos hpb]
      rw [← ht1eq, ← ht2eq, hzw]
      linarith
    · -- only first marked
      have hV := hVL t1 ht1 t2 ht2
      simp only [if_pos hpa, if_neg hpb]
      rw [← ht1eq, hzw]
      linarith
    · -- only second marked
      have hV := hVL t2 ht2 t1 ht1
      rw [Vpoly_symm n ca cb cd ce f g j kcoef l m t2 t1] at hV
      simp only [if_neg hpa, if_pos hpb]
      rw [← ht2eq, hzw]
      linarith
    · -- neither marked
      have hV := hV0 t1 ht1 t2 ht2
      simp only [if_neg hpa, if_neg hpb]
      rw [hzw]
      linarith
  -- rest bound
  have hrest : ∀ e ∈ restEdges a b,
      (if e ∈ B then Lfun tau alpha beta (dGram X e.1 e.2) else 0) ≤
        Rpoly n ca cb cd ce (dGram X e.1 e.2) := by
    intro e he
    have heedge : e ∈ edgeSet := (Finset.mem_filter.mp he).1
    have hne := (Finset.mem_filter.mp he).2
    have ht := dGram_mem_Icc hX e.1 e.2
    by_cases heB : e ∈ B
    · simp only [if_pos heB]
      exact hRL _ ht
    · simp only [if_neg heB]
      exact hR0 _ ht
  -- partition identity for R
  have hpartR := sum_edgeSet_split a b hab
    (fun e => Rpoly n ca cb cd ce (dGram X e.1 e.2))
  -- partition identity for the marked L function
  have hpartL := sum_edgeSet_split a b hab
    (fun e => if e ∈ B then Lfun tau alpha beta (dGram X e.1 e.2) else 0)
  -- sum of the pointwise rest inequality
  have hrestsum : (∑ e ∈ restEdges a b,
      (if e ∈ B then Lfun tau alpha beta (dGram X e.1 e.2) else 0)) ≤
      ∑ e ∈ restEdges a b, Rpoly n ca cb cd ce (dGram X e.1 e.2) :=
    Finset.sum_le_sum hrest
  -- sum of the adjacent pointwise bounds
  have hadjsum : (∑ i ∈ R6 a b,
      (Qfun f g j kcoef l m (zOf X a b i) (wOf X a b i) +
        (if pairWith a i ∈ B then Lfun tau alpha beta (dGram X a i) else 0) +
        (if pairWith b i ∈ B then Lfun tau alpha beta (dGram X b i) else 0))) ≤
      ∑ i ∈ R6 a b,
        (Rpoly n ca cb cd ce (dGram X (pairWith a i).1 (pairWith a i).2) +
         Rpoly n ca cb cd ce (dGram X (pairWith b i).1 (pairWith b i).2)) :=
    Finset.sum_le_sum hadj
  -- express sum_B L via partition
  have hBL : (∑ e ∈ B, Lfun tau alpha beta (dGram X e.1 e.2)) =
      (∑ i ∈ R6 a b,
        ((if pairWith a i ∈ B then Lfun tau alpha beta (dGram X a i) else 0) +
         (if pairWith b i ∈ B then Lfun tau alpha beta (dGram X b i) else 0))) +
      ∑ e ∈ restEdges a b,
        (if e ∈ B then Lfun tau alpha beta (dGram X e.1 e.2) else 0) := by
    have hsumB : (∑ e ∈ B, Lfun tau alpha beta (dGram X e.1 e.2)) =
        ∑ e ∈ edgeSet, (if e ∈ B then Lfun tau alpha beta (dGram X e.1 e.2) else 0) := by
      rw [← Finset.sum_filter]
      congr 1
      ext e
      simp only [Finset.mem_filter]
      constructor
      · intro he; exact ⟨hA_sub_edge (hBsub he), he⟩
      · intro ⟨_, he⟩; exact he
    rw [hsumB, hpartL]
    simp [hBnot_ab, dGram_pairWith_left]
  -- sum_B L lower bound
  have hBLlb : (kidx.val : ℝ) * alpha - beta * (dGram X a b - tau) ≤
      ∑ e ∈ B, Lfun tau alpha beta (dGram X e.1 e.2) := by
    have hexp : (∑ e ∈ B, Lfun tau alpha beta (dGram X e.1 e.2)) =
        (B.card : ℝ) * alpha + beta * ∑ e ∈ B, (dGram X e.1 e.2 - tau) := by
      unfold Lfun
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    have hsplitB : (∑ e ∈ B, (dGram X e.1 e.2 - tau)) =
        (∑ e ∈ A, (dGram X e.1 e.2 - tau)) - (dGram X a b - tau) := by
      have h := Finset.sum_erase_add A (fun e => dGram X e.1 e.2 - tau) hmem
      have hBeq : A.erase (a,b) = B := rfl
      rw [hBeq] at h
      linarith
    have hAineq : 0 ≤ ∑ e ∈ A, (dGram X e.1 e.2 - tau) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hAcard, nsmul_eq_mul]
      have : ((kidx.val + 1 : ℕ) : ℝ) * tau = ((kidx.val : ℝ) + 1) * tau := by
        push_cast; ring
      linarith
    rw [hexp, hBcard]
    have hbeta := mul_le_mul_of_nonneg_left (show -(dGram X a b - tau) ≤
      ∑ e ∈ B, (dGram X e.1 e.2 - tau) by linarith) hβ
    nlinarith
  -- combine all
  have hpred : Rpoly n ca cb cd ce (dGram X a b) +
      (∑ i ∈ R6 a b,
        (Qfun f g j kcoef l m (zOf X a b i) (wOf X a b i) +
          (if pairWith a i ∈ B then Lfun tau alpha beta (dGram X a i) else 0) +
          (if pairWith b i ∈ B then Lfun tau alpha beta (dGram X b i) else 0))) +
      ∑ e ∈ restEdges a b,
        (if e ∈ B then Lfun tau alpha beta (dGram X e.1 e.2) else 0) ≤
      Rpoly n ca cb cd ce (dGram X a b) +
      (∑ i ∈ R6 a b,
        (Rpoly n ca cb cd ce (dGram X (pairWith a i).1 (pairWith a i).2) +
         Rpoly n ca cb cd ce (dGram X (pairWith b i).1 (pairWith b i).2))) +
      ∑ e ∈ restEdges a b, Rpoly n ca cb cd ce (dGram X e.1 e.2) := by
    linarith [hadjsum, hrestsum]
  have hleft : Rpoly n ca cb cd ce (dGram X a b) +
        (∑ i ∈ R6 a b, Qfun f g j kcoef l m (zOf X a b i) (wOf X a b i)) +
        (kidx.val : ℝ) * alpha - beta * (dGram X a b - tau) ≤
      Rpoly n ca cb cd ce (dGram X a b) +
        (∑ i ∈ R6 a b,
          (Qfun f g j kcoef l m (zOf X a b i) (wOf X a b i) +
            (if pairWith a i ∈ B then Lfun tau alpha beta (dGram X a i) else 0) +
            (if pairWith b i ∈ B then Lfun tau alpha beta (dGram X b i) else 0))) +
        ∑ e ∈ restEdges a b,
          (if e ∈ B then Lfun tau alpha beta (dGram X e.1 e.2) else 0) := by
    have hsumQ : (∑ i ∈ R6 a b,
        (Qfun f g j kcoef l m (zOf X a b i) (wOf X a b i) +
          (if pairWith a i ∈ B then Lfun tau alpha beta (dGram X a i) else 0) +
          (if pairWith b i ∈ B then Lfun tau alpha beta (dGram X b i) else 0))) =
        (∑ i ∈ R6 a b, Qfun f g j kcoef l m (zOf X a b i) (wOf X a b i)) +
        (∑ i ∈ R6 a b,
          ((if pairWith a i ∈ B then Lfun tau alpha beta (dGram X a i) else 0) +
           (if pairWith b i ∈ B then Lfun tau alpha beta (dGram X b i) else 0))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hineq : (kidx.val : ℝ) * alpha - beta * (dGram X a b - tau) ≤
        (∑ i ∈ R6 a b,
          ((if pairWith a i ∈ B then Lfun tau alpha beta (dGram X a i) else 0) +
           (if pairWith b i ∈ B then Lfun tau alpha beta (dGram X b i) else 0))) +
        ∑ e ∈ restEdges a b,
          (if e ∈ B then Lfun tau alpha beta (dGram X e.1 e.2) else 0) := by
      rw [← hBL]
      exact hBLlb
    rw [hsumQ]
    have hfin := add_le_add_left hineq
      (Rpoly n ca cb cd ce (dGram X a b) +
        ∑ i ∈ R6 a b, Qfun f g j kcoef l m (zOf X a b i) (wOf X a b i))
    linarith
  calc
    (∑ e ∈ edgeSet, Rpoly n ca cb cd ce (dGram X e.1 e.2))
        = Rpoly n ca cb cd ce (dGram X a b) +
          (∑ i ∈ R6 a b,
            (Rpoly n ca cb cd ce (dGram X (pairWith a i).1 (pairWith a i).2) +
             Rpoly n ca cb cd ce (dGram X (pairWith b i).1 (pairWith b i).2))) +
          ∑ e ∈ restEdges a b, Rpoly n ca cb cd ce (dGram X e.1 e.2) := hpartR
    _ ≥ Rpoly n ca cb cd ce (dGram X a b) +
        (∑ i ∈ R6 a b,
          (Qfun f g j kcoef l m (zOf X a b i) (wOf X a b i) +
            (if pairWith a i ∈ B then Lfun tau alpha beta (dGram X a i) else 0) +
            (if pairWith b i ∈ B then Lfun tau alpha beta (dGram X b i) else 0))) +
        ∑ e ∈ restEdges a b,
          (if e ∈ B then Lfun tau alpha beta (dGram X e.1 e.2) else 0) := by
      linarith [hadjsum, hrestsum]
    _ ≥ Rpoly n ca cb cd ce (dGram X a b) +
        (∑ i ∈ R6 a b, Qfun f g j kcoef l m (zOf X a b i) (wOf X a b i)) +
        ((kidx.val : ℝ) * alpha - beta * (dGram X a b - tau)) := by
      linarith [hleft]


/-! ### Rotation aligning a pair with the first two coordinates -/

lemma inner_eq_sum_coord (x y : E) : ⟪x, y⟫ = ∑ b : Fin 3, x b * y b := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

def chordDir (x y : E) (r : ℝ) : E :=
  ((2 : ℝ) * Real.sqrt ((1 - r) / 2))⁻¹ • (x - y)

lemma norm_chordDir {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {r : ℝ}
    (hr : r = ⟪x, y⟫) (hr1 : -1 < r) (hr2 : r < 1) :
    ‖chordDir x y r‖ = 1 := by
  have hhpos : 0 < (1 - r) / 2 := by linarith
  have hsq : Real.sqrt ((1 - r) / 2) ^ 2 = (1 - r) / 2 := Real.sq_sqrt hhpos.le
  unfold chordDir
  have hminus : ‖x - y‖ ^ 2 = 2 - 2 * r := by
    rw [norm_sub_sq_real, hx, hy, hr]
    ring
  have hnorm : ‖((2 : ℝ) * Real.sqrt ((1 - r) / 2))⁻¹ • (x - y)‖ ^ 2 = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow, hminus]
    have h1r : 1 - r ≠ 0 := by linarith
    have hinv : ((2 : ℝ) * Real.sqrt ((1 - r) / 2))⁻¹ ^ 2 = 1 / (2 * (1 - r)) := by
      rw [inv_pow, mul_pow, hsq]
      field_simp [h1r]
    rw [hinv]
    field_simp [h1r]
  have hnonneg : 0 ≤ ‖((2 : ℝ) * Real.sqrt ((1 - r) / 2))⁻¹ • (x - y)‖ := norm_nonneg _
  nlinarith

lemma inner_capDir_chordDir {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {r : ℝ}
    (hr : r = ⟪x, y⟫) (hr1 : -1 < r) (hr2 : r < 1) :
    ⟪capDir x y r, chordDir x y r⟫ = 0 := by
  unfold capDir chordDir
  rw [real_inner_smul_left, real_inner_smul_right]
  have h0 : ⟪x + y, x - y⟫ = 0 := by
    rw [inner_sub_right, inner_add_left, inner_add_left,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx, hy, ← hr]
    have hyx : ⟪y, x⟫ = r := by rw [real_inner_comm]; exact hr.symm
    rw [hyx]
    ring
  rw [h0]
  ring

lemma decomp_cap_chord {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {r : ℝ}
    (hr : r = ⟪x, y⟫) (hr1 : -1 < r) (hr2 : r < 1) :
    Real.sqrt ((1 + r) / 2) • capDir x y r +
      Real.sqrt ((1 - r) / 2) • chordDir x y r = x ∧
    Real.sqrt ((1 + r) / 2) • capDir x y r -
      Real.sqrt ((1 - r) / 2) • chordDir x y r = y := by
  have h1 : (1 + r) / 2 = Real.sqrt ((1 + r) / 2) ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have h2 : (1 - r) / 2 = Real.sqrt ((1 - r) / 2) ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hs1 : Real.sqrt ((1 + r) / 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hs2 : Real.sqrt ((1 - r) / 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  unfold capDir chordDir
  constructor
  · rw [h1, h2, smul_smul, smul_smul]
    field_simp [hs1, hs2]
    module
  · rw [h1, h2, smul_smul, smul_smul]
    field_simp [hs1, hs2]
    module

lemma exists_orthonormalBasis_pair {e v : E} (he : ‖e‖ = 1) (hv : ‖v‖ = 1)
    (hev : ⟪e, v⟫ = 0) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ E, b 0 = e ∧ b 1 = v := by
  classical
  let s : Set (Fin 3) := {i | i = 0 ∨ i = 1}
  let f : Fin 3 → E := fun i => if i = 0 then e else if i = 1 then v else e
  have horth : Orthonormal ℝ (s.domRestrict f) := by
    constructor
    · intro x
      rcases x with ⟨i, hi⟩
      simp only [s, Set.mem_ofPred_eq] at hi
      fin_cases i <;> simp_all [f, he, hv]
    · intro x y hxy
      rcases x with ⟨i, hi⟩
      rcases y with ⟨j, hj⟩
      simp only [s, Set.mem_ofPred_eq] at hi hj
      fin_cases i <;> fin_cases j
      · exfalso; exact hxy (Subtype.ext rfl)
      · simpa [f] using hev
      · norm_num at hj
      · simpa [f] using (show ⟪v, e⟫ = 0 by rw [real_inner_comm]; exact hev)
      · exfalso; exact hxy (Subtype.ext rfl)
      · norm_num at hj
      · norm_num at hi
      · norm_num at hi
      · norm_num at hi
  have hfin : Module.finrank ℝ E = Fintype.card (Fin 3) := by simp
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hfin
  refine ⟨b, ?_, ?_⟩
  · have h0 : (0 : Fin 3) ∈ s := by simp [s]
    simpa [f] using hb 0 h0
  · have h1 : (1 : Fin 3) ∈ s := by simp [s]
    simpa [f] using hb 1 h1

lemma shiftSum_isometry (Q : O) (X : Points 8) (n : ℕ) :
    shiftSum (fun i => Q (X i)) n = shiftSum X n := by
  unfold shiftSum Energy dot
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Q.inner_map_map]

lemma dGram_isometry (Q : O) (X : Points 8) (i j : Fin 8) :
    dGram (fun k => Q (X k)) i j = dGram X i j := by
  unfold dGram
  rw [Q.inner_map_map]


lemma aligned_rotation (X : Points 8) (hX : Configuration X) (a b : Fin 8) (hab : a < b)
    (hr1in : -1 < dGram X a b) :
    ∃ Y : Points 8,
      Configuration Y ∧
      (∀ n, shiftSum Y n = shiftSum X n) ∧
      (∀ i j, dGram Y i j = dGram X i j) ∧
      Y a 0 = Real.sqrt ((1 + dGram X a b) / 2) ∧
      Y a 1 = Real.sqrt ((1 - dGram X a b) / 2) ∧
      Y a 2 = 0 ∧
      Y b 0 = Real.sqrt ((1 + dGram X a b) / 2) ∧
      Y b 1 = -Real.sqrt ((1 - dGram X a b) / 2) ∧
      Y b 2 = 0 := by
  classical
  set r : ℝ := dGram X a b with hrdef
  have hr_eq : r = ⟪X a, X b⟫ := rfl
  have hne : X a ≠ X b := fun h => (ne_of_lt hab) (hX.1 h)
  have hr2 : r < 1 := inner_lt_one_of_ne (hX.2 a) (hX.2 b) hne
  have hr1 : -1 < r := by rw [hrdef]; exact hr1in
  let e : E := capDir (X a) (X b) r
  let v : E := chordDir (X a) (X b) r
  have he : ‖e‖ = 1 := norm_capDir (hX.2 a) (hX.2 b) hr_eq hr1 hr2
  have hv : ‖v‖ = 1 := norm_chordDir (hX.2 a) (hX.2 b) hr_eq hr1 hr2
  have hev : ⟪e, v⟫ = 0 := inner_capDir_chordDir (hX.2 a) (hX.2 b) hr_eq hr1 hr2
  obtain ⟨basis, hb0, hb1⟩ := exists_orthonormalBasis_pair he hv hev
  let Q : O := basis.equiv (EuclideanSpace.basisFun (Fin 3) ℝ) (Equiv.refl (Fin 3))
  have hQe : Q e = EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
    rw [← hb0]
    simpa [Q] using OrthonormalBasis.equiv_apply_basis basis
      (EuclideanSpace.basisFun (Fin 3) ℝ) (Equiv.refl (Fin 3)) (0 : Fin 3)
  have hQv : Q v = EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    rw [← hb1]
    simpa [Q] using OrthonormalBasis.equiv_apply_basis basis
      (EuclideanSpace.basisFun (Fin 3) ℝ) (Equiv.refl (Fin 3)) (1 : Fin 3)
  let Y : Points 8 := fun i => Q (X i)
  have hYconf : Configuration Y := by
    refine ⟨fun i j h => hX.1 (Q.injective h), fun i => ?_⟩
    simp only [Y]
    rw [Q.norm_map]
    exact hX.2 i
  have hYshift : ∀ n, shiftSum Y n = shiftSum X n := fun n => shiftSum_isometry Q X n
  have hYdgram : ∀ i j, dGram Y i j = dGram X i j := fun i j => dGram_isometry Q X i j
  obtain ⟨hxa, hxb⟩ := decomp_cap_chord (hX.2 a) (hX.2 b) hr_eq hr1 hr2
  have hYa : Y a = Real.sqrt ((1 + r) / 2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      Real.sqrt ((1 - r) / 2) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    simp only [Y]
    rw [← hxa]
    rw [Q.map_add, Q.map_smul, Q.map_smul, hQe, hQv]
  have hYb : Y b = Real.sqrt ((1 + r) / 2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) -
      Real.sqrt ((1 - r) / 2) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    simp only [Y]
    rw [← hxb]
    rw [Q.map_sub, Q.map_smul, Q.map_smul, hQe, hQv]
  refine ⟨Y, hYconf, hYshift, hYdgram, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hYa]; simp
  · rw [hYa]; simp
  · rw [hYa]; simp
  · rw [hYb]; simp
  · rw [hYb]; simp
  · rw [hYb]; simp


theorem reduction_n (hM405 : M405) (hM121 : M121) (hM122 : M122)
    (n : ℕ) (hn3 : 3 ≤ n) (hn16 : n ≤ 16)
    (ca cb cd ce f g j kcoef l m tau alpha beta cut : ℝ)
    (X : Points 8) (hX : Configuration X) (kidx : Fin 3)
    (hβ : 0 ≤ beta)
    (hr1pos : 0 < cb / 2 + 3 * ce / 10)
    (hr2pos : 0 < cd / 2) (hr3pos : 0 < ce / 2)
    (hR0 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ Rpoly n ca cb cd ce t)
    (hV0 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      0 ≤ Vpoly n ca cb cd ce f g j kcoef l m t u)
    (hRL : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      Lfun tau alpha beta t ≤ Rpoly n ca cb cd ce t)
    (hVL : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      Lfun tau alpha beta t ≤ Vpoly n ca cb cd ce f g j kcoef l m t u)
    (hVLL : kidx.val = 2 →
      ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
        Lfun tau alpha beta t + Lfun tau alpha beta u ≤
          Vpoly n ca cb cd ce f g j kcoef l m t u)
    (hE : ∀ r ∈ Set.Icc tau 1,
      cut ≤ Eexpr n ca cb cd ce f g j kcoef l m tau alpha beta r kidx)
    (hτ : tau = frontLimit kidx)
    (hmiss : missesFront X kidx) :
    cut ≤ (shiftSum X n - shiftSum qEight n) / (1.53 : ℝ) ^ n := by
  classical
  -- select the edge witness and its maximal edge
  obtain ⟨A, hAcard, hAord, hsumA⟩ := exists_edge_witness (X := X) (k := kidx) hmiss
  have hmpos : 0 < kidx.val + 1 := by omega
  have hAne : A.Nonempty := card_pos_of_card_eq hmpos hAcard
  obtain ⟨e0, he0mem, hmax0⟩ := exists_max_edge (X := X) hAne
  set a : Fin 8 := e0.1 with hadef
  set b : Fin 8 := e0.2 with hbdef
  have hab : a < b := hAord e0 he0mem
  have habne : a ≠ b := ne_of_lt hab
  set r : ℝ := dGram X a b with hrdef
  have hr_ge : frontLimit kidx ≤ r := by
    have h := max_edge_ge_threshold hAcard hAne hsumA he0mem hmax0
    simpa [hrdef, a, b] using h
  have hflpos : 0 < frontLimit kidx := by fin_cases kidx <;> norm_num [frontLimit]
  have hτpos : 0 < tau := by rw [hτ]; exact hflpos
  have hr_gt : -1 < r := by linarith
  have hx1 : ‖X a‖ = 1 := hX.2 a
  have hx2 : ‖X b‖ = 1 := hX.2 b
  have hne : X a ≠ X b := fun h => habne (hX.1 h)
  have hr_lt : r < 1 := inner_lt_one_of_ne hx1 hx2 hne
  -- rotate to coordinates
  obtain ⟨Y, hYconf, hYshift, hYdgram, hYa0, hYa1, hYa2, hYb0, hYb1, hYb2⟩ :=
    aligned_rotation X hX a b hab (by rw [← hrdef]; exact hr_gt)
  have hYunit : UnitPoints Y := hYconf.2
  set h : ℝ := (1 + r) / 2 with hdef
  set o : ℝ := (1 - r) / 2 with odef
  have hh : 0 ≤ h := by rw [hdef]; linarith
  have ho : 0 ≤ o := by rw [odef]; linarith
  set sh : ℝ := Real.sqrt h with shdef
  set so : ℝ := Real.sqrt o with sodef
  have hYa0' : Y a 0 = sh := by
    rw [shdef, hdef, hrdef]; exact hYa0
  have hYa1' : Y a 1 = so := by
    rw [sodef, odef, hrdef]; exact hYa1
  have hYb0' : Y b 0 = sh := by
    rw [shdef, hdef, hrdef]; exact hYb0
  have hYb1' : Y b 1 = -so := by
    rw [sodef, odef, hrdef]; exact hYb1
  have hrY : dGram Y a b = r := by rw [hYdgram, hrdef]
  -- coordinate formulas for the two adjacent inner products
  have hd_a : ∀ i : Fin 8, dGram Y a i = sh * Y i 0 + so * Y i 1 := by
    intro i
    unfold dGram
    rw [inner_eq_sum_coord, Fin.sum_univ_three]
    simp [hYa0', hYa1', hYa2]
  have hd_b : ∀ i : Fin 8, dGram Y b i = sh * Y i 0 - so * Y i 1 := by
    intro i
    unfold dGram
    rw [inner_eq_sum_coord, Fin.sum_univ_three]
    simp [hYb0', hYb1', hYb2]
    ring
  have hz_eq : ∀ i : Fin 8, zOf Y a b i = sh * Y i 0 := by
    intro i; unfold zOf; rw [hd_a, hd_b]; ring
  have hw_eq : ∀ i : Fin 8, wOf Y a b i = so * Y i 1 := by
    intro i; unfold wOf; rw [hd_a, hd_b]; ring
  -- moment bound on the aligned configuration
  have hmom := moment_bound hM121 hM122 hYunit a b habne h o r sh so
    (by rw [shdef]) (by rw [sodef]) hh ho hYa0' hYa1' hYb0' hYb1'
    ca cb cd ce f g j kcoef l m hr1pos hr2pos hr3pos
  -- adjacent sum rewritten in coordinates
  have hQsum_eq : (∑ i ∈ R6 a b,
      Qfun f g j kcoef l m (zOf Y a b i) (wOf Y a b i)) =
      ∑ i ∈ R6 a b, Qfun f g j kcoef l m (sh * Y i 0) (so * Y i 1) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hz_eq i, hw_eq i]
  -- split the R sum over edges
  have hAordY : ∀ e ∈ A, e.1 < e.2 := hAord
  have hsumAY : ((kidx.val + 1 : ℕ) : ℝ) * tau ≤ ∑ e ∈ A, dGram Y e.1 e.2 := by
    rw [hτ]
    simpa only [hYdgram] using hsumA
  have hmaxY : ∀ e ∈ A, dGram Y e.1 e.2 ≤ dGram Y a b := by
    intro e he
    have h := hmax0 e he
    simpa [hYdgram, a, b] using h
  have hsplit := split_R_lower n ca cb cd ce f g j kcoef l m tau alpha beta kidx hβ
    hR0 hV0 hRL hVL hVLL Y hYunit a b hab A hAcard hAordY he0mem hmaxY hsumAY
  -- hsplit is stated for dGram Y; rewrite the edge sum via dGram equality
  have hsplitR : ∑ e ∈ edgeSet, Rpoly n ca cb cd ce (dGram X e.1 e.2) ≥
      Rpoly n ca cb cd ce r +
        (∑ i ∈ R6 a b, Qfun f g j kcoef l m (sh * Y i 0) (so * Y i 1)) +
        ((kidx.val : ℝ) * alpha - beta * (r - tau)) := by
    have htmp := hsplit
    simp only [hYdgram, hrY] at htmp
    rw [hQsum_eq] at htmp
    simpa [hrdef] using htmp
  -- combine with the moment bound
  have hsplit' : Rpoly n ca cb cd ce r +
        (∑ i ∈ R6 a b, Qfun f g j kcoef l m (sh * Y i 0) (so * Y i 1)) +
        ((kidx.val : ℝ) * alpha - beta * (r - tau)) ≤
      ∑ e ∈ edgeSet, Rpoly n ca cb cd ce (dGram X e.1 e.2) := hsplitR
  have hmom' : (28 * ca - 4 * cb + (20 / 3) * cd - 4 * ce) +
      (8 * f + (8 / 3) * (j * h + l * o) - 2 * Qfun f g j kcoef l m h o) -
      c1f g kcoef h m o / (4 * (cb / 2 + 3 * ce / 10)) -
      c2f j l h o / (4 * (cd / 2)) -
      c3f kcoef m h o / (4 * (ce / 2)) ≤
      polyEnergy ca cb cd ce Y +
        (∑ i ∈ R6 a b, Qfun f g j kcoef l m (sh * Y i 0) (so * Y i 1)) := hmom
  have hcombine : Rpoly n ca cb cd ce r +
        ((28 * ca - 4 * cb + (20 / 3) * cd - 4 * ce) +
          (8 * f + (8 / 3) * (j * h + l * o) - 2 * Qfun f g j kcoef l m h o) -
          c1f g kcoef h m o / (4 * (cb / 2 + 3 * ce / 10)) -
          c2f j l h o / (4 * (cd / 2)) -
          c3f kcoef m h o / (4 * (ce / 2)) +
          ((kidx.val : ℝ) * alpha - beta * (r - tau))) ≤
      (∑ e ∈ edgeSet, Rpoly n ca cb cd ce (dGram X e.1 e.2)) +
        polyEnergy ca cb cd ce Y := by
    linarith [hsplit', hmom']
  -- identify shiftSum qEight
  have hq8 : shiftSum qEight n = q8Ref n := qEight_shiftSum_range hM405 n hn3 hn16
  have hsig : sig ^ n = (153 / 100 : ℝ) ^ n := by simp [sig]
  have hsigpos : 0 < sig ^ n := by rw [hsig]; positivity
  -- rewrite shiftSum Y and polyEnergy edge sum
  have hRsum_eq : (∑ e ∈ edgeSet, Rpoly n ca cb cd ce (dGram X e.1 e.2)) +
      polyEnergy ca cb cd ce Y = shiftSum X n / sig ^ n := by
    have hYsum : shiftSum X n / sig ^ n =
        (∑ e ∈ edgeSet, Rpoly n ca cb cd ce (dGram X e.1 e.2)) +
          polyEnergy ca cb cd ce Y := by
      rw [← hYshift n, ← sum_edges_eq_shiftSum Y n, Finset.sum_div]
      have hsplitfun : ∀ e ∈ edgeSet,
          (1 + dGram Y e.1 e.2) ^ n / sig ^ n =
            Rpoly n ca cb cd ce (dGram Y e.1 e.2) +
              (ca + cb * dGram Y e.1 e.2 + cd * dGram Y e.1 e.2 ^ 2 +
                ce * dGram Y e.1 e.2 ^ 3) := by
        intro e _
        unfold Rpoly
        rw [div_pow]
        ring
      rw [Finset.sum_congr rfl hsplitfun, Finset.sum_add_distrib]
      rw [polyEnergy_edge ca cb cd ce Y]
      simp only [hYdgram]
    exact hYsum.symm
  -- final algebra
  have hE' := hE r ⟨by rw [hτ]; exact hr_ge, by linarith⟩
  unfold Eexpr at hE'
  have hh_eq : (1 + r) / 2 = h := by rw [hdef]
  have ho_eq : (1 - r) / 2 = o := by rw [odef]
  rw [hh_eq, ho_eq] at hE'
  set J : ℝ := q8Ref n / sig ^ n with hJdef
  have hE'' : cut + J ≤ Rpoly n ca cb cd ce r +
      (28 * ca - 4 * cb + (20 / 3) * cd - 4 * ce) +
      (8 * f + (8 / 3) * (j * h + l * o) - 2 * Qfun f g j kcoef l m h o) -
      c1f g kcoef h m o / (4 * (cb / 2 + 3 * ce / 10)) -
      c2f j l h o / (4 * (cd / 2)) -
      c3f kcoef m h o / (4 * (ce / 2)) +
      ((kidx.val : ℝ) * alpha - beta * (r - tau)) := by
    have h := add_le_add_right hE' J
    ring_nf at h ⊢
    exact h
  have hcombine' : cut + J ≤
      (∑ e ∈ edgeSet, Rpoly n ca cb cd ce (dGram X e.1 e.2)) +
        polyEnergy ca cb cd ce Y := by
    refine le_trans ?_ hcombine
    ring_nf at hE'' ⊢
    exact hE''
  have hfinal : cut ≤ (shiftSum X n - q8Ref n) / sig ^ n := by
    have hsub : (shiftSum X n - q8Ref n) / sig ^ n =
        shiftSum X n / sig ^ n - J := by
      rw [hJdef]; ring
    rw [hsub, ← hRsum_eq]
    exact le_sub_iff_add_le.mpr hcombine'
  rw [← hq8] at hfinal
  rw [hsig] at hfinal
  have h153 : (1.53 : ℝ) ^ n = (153 / 100 : ℝ) ^ n := by norm_num
  rwa [h153]


end Sphere.Proofs.M412Aux
