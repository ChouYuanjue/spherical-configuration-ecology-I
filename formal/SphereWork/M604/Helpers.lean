import SphereWork.M604.PolyOps
import SphereWork.M604.Combinatorics

namespace Sphere.Work.M604

open scoped RealInnerProductSpace BigOperators
open Sphere.Tasks

lemma fBlock_center_term_nonneg (hM601 : M601) {n k : ℕ} {Y : Points 7} (hUnit : UnitPoints Y)
    (c : Fin 7) {den : ℤ} {Ms : List (List ℤ)}
    (hpsd : ∀ w : Fin n → ℝ,
      0 ≤ ∑ a : Fin n, ∑ b : Fin n, (((Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (den : ℝ) * w a * w b) :
    0 ≤ ∑ j : Fin 7, ∑ l : Fin 7,
      (∑ a : Fin n, ∑ b : Fin n, (((Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (den : ℝ) *
        ⟪Y c, Y j⟫ ^ a.val * ⟪Y c, Y l⟫ ^ b.val) *
      projectedPower ⟪Y c, Y j⟫ ⟪Y c, Y l⟫ ⟪Y j, Y l⟫ k := by
  have hp := hM601 7 n k Y c
    (fun a b => (((Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (den : ℝ)) hUnit hpsd
  have hswap : (∑ j : Fin 7, ∑ l : Fin 7,
      (∑ a : Fin n, ∑ b : Fin n, (((Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (den : ℝ) *
        ⟪Y c, Y j⟫ ^ a.val * ⟪Y c, Y l⟫ ^ b.val) *
      projectedPower ⟪Y c, Y j⟫ ⟪Y c, Y l⟫ ⟪Y j, Y l⟫ k) =
      ∑ j : Fin 7, ∑ l : Fin 7, ∑ a : Fin n, ∑ b : Fin n,
        (((Ms.getD a.val []).getD b.val 0 : ℤ) : ℝ) / (den : ℝ) *
          ⟪Y c, Y j⟫ ^ a.val * ⟪Y c, Y l⟫ ^ b.val *
          projectedPower ⟪Y c, Y j⟫ ⟪Y c, Y l⟫ ⟪Y j, Y l⟫ k := by
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_mul ..
  rw [hswap]
  exact hp

lemma slab_points_bounds (X : Points 7) (hcfg : Configuration X) (p q : Fin 7) (hpq : p < q)
    (a b : ℝ) (ha_gt : -(1 : ℝ) < a) (hlo : a ≤ ⟪X p, X q⟫) (hhi : ⟪X p, X q⟫ ≤ b)
    (hmin : ∀ i j : Fin 7, i < j → ⟪X p, X q⟫ ≤ ⟪X i, X j⟫) :
    let σ := pairPerm p q
    let Y : Points 7 := X ∘ σ
    let u : Fin 7 → Fin 7 → ℝ := fun i j => ⟪Y i, Y j⟫
    UnitPoints Y ∧
    (∀ i j : Fin 7, u i j = u j i) ∧
    (∀ i : Fin 7, u i i = 1) ∧
    (a ≤ u 0 1 ∧ u 0 1 ≤ b) ∧
    (∀ i j : Fin 7, i ≠ j → a ≤ u i j ∧ u i j < 1) ∧
    (∀ x y z : Fin 7, x ≠ y → x ≠ z → y ≠ z →
      0 ≤ 1 - u x y ^ 2 - u x z ^ 2 - u y z ^ 2 + 2 * u x y * u x z * u y z) := by
  intro σ Y u
  have hUnitX : UnitPoints X := hcfg.2
  have hInjX : Function.Injective X := hcfg.1
  have hUnitY : UnitPoints Y := fun i => hUnitX (σ i)
  have hInjY : Function.Injective Y := hInjX.comp σ.injective
  have hsym : ∀ i j : Fin 7, u i j = u j i := fun i j => real_inner_comm (Y j) (Y i)
  have hdiag : ∀ i : Fin 7, u i i = 1 := fun i => by simp [u, hUnitY i]
  have h01 : u 0 1 = ⟪X p, X q⟫ := by
    simp only [u, Y, Function.comp_apply, σ]
    rw [pairPerm_zero hpq.ne, pairPerm_one hpq.ne]
  have hpair : ∀ i j : Fin 7, i ≠ j → a ≤ u i j ∧ u i j < 1 := by
    intro i j hij
    have hlt : u i j < 1 := inner_lt_one_of_ne (hUnitY i) (hUnitY j) (hInjY.ne hij)
    have hsij : σ i ≠ σ j := σ.injective.ne hij
    have hge : a ≤ u i j := by
      rcases lt_or_gt_of_ne hsij with h1 | h2
      · exact le_trans hlo (hmin (σ i) (σ j) h1)
      · rw [hsym i j]; exact le_trans hlo (hmin (σ j) (σ i) h2)
    exact ⟨hge, hlt⟩
  have hdet : ∀ x y z : Fin 7, x ≠ y → x ≠ z → y ≠ z →
      0 ≤ 1 - u x y ^ 2 - u x z ^ 2 - u y z ^ 2 + 2 * u x y * u x z * u y z := by
    intro x y z _hxy _hxz hyz
    have hyz_bd := hpair y z hyz
    exact dot_gram_nonneg (hUnitY x) (hUnitY y) (hUnitY z) (lt_of_lt_of_le ha_gt hyz_bd.1) hyz_bd.2 rfl
  exact ⟨hUnitY, hsym, hdiag, ⟨h01 ▸ hlo, h01 ▸ hhi⟩, hpair, hdet⟩

lemma slab_conclude (X : Points 7) (p q : Fin 7) (a b e : ℝ)
    (he : (41 : ℝ) / 4 < e)
    (HA HB HC : ℝ → ℝ)
    (hHA : ∀ t : ℝ, a ≤ t → t ≤ b → HA t ≤ rieszTwo t)
    (hHB : ∀ t : ℝ, a ≤ t → t < 1 → HB t ≤ rieszTwo t)
    (hHC : ∀ t : ℝ, a ≤ t → t < 1 → HC t ≤ rieszTwo t)
    (h01 : a ≤ ⟪(X ∘ pairPerm p q) 0, (X ∘ pairPerm p q) 1⟫ ∧
      ⟪(X ∘ pairPerm p q) 0, (X ∘ pairPerm p q) 1⟫ ≤ b)
    (hpair : ∀ i j : Fin 7, i ≠ j →
      a ≤ ⟪(X ∘ pairPerm p q) i, (X ∘ pairPerm p q) j⟫ ∧
      ⟪(X ∘ pairPerm p q) i, (X ∘ pairPerm p q) j⟫ < 1)
    (hsum : e ≤ HA ⟪(X ∘ pairPerm p q) 0, (X ∘ pairPerm p q) 1⟫ +
      (∑ pq ∈ B_pairs, HB ⟪(X ∘ pairPerm p q) pq.1, (X ∘ pairPerm p q) pq.2⟫) +
      (∑ pq ∈ G_pairs, HC ⟪(X ∘ pairPerm p q) pq.1, (X ∘ pairPerm p q) pq.2⟫)) :
    (41 : ℝ) / 4 < Energy (dot rieszTwo) X := by
  let Y := X ∘ pairPerm p q
  have hE : Energy (dot rieszTwo) X = ∑ pq ∈ S2_set, rieszTwo ⟪Y pq.1, Y pq.2⟫ := by
    rw [← energy_perm X (pairPerm p q)]
    unfold Energy dot S2_set
    simp only [Y, Finset.sum_filter, Fintype.sum_prod_type]
  have hsp := sum_S2_split (fun i j => rieszTwo ⟪Y i, Y j⟫)
  have hA : HA ⟪Y 0, Y 1⟫ ≤ rieszTwo ⟪Y 0, Y 1⟫ := hHA _ h01.1 h01.2
  have hB : ∑ pq ∈ B_pairs, HB ⟪Y pq.1, Y pq.2⟫ ≤ ∑ pq ∈ B_pairs, rieszTwo ⟪Y pq.1, Y pq.2⟫ := by
    refine Finset.sum_le_sum fun pq hpq => ?_
    have hne : pq.1 ≠ pq.2 := by
      have : ∀ x ∈ B_pairs, x.1 ≠ x.2 := by decide +kernel
      exact this pq hpq
    exact hHB _ (hpair _ _ hne).1 (hpair _ _ hne).2
  have hG : ∑ pq ∈ G_pairs, HC ⟪Y pq.1, Y pq.2⟫ ≤ ∑ pq ∈ G_pairs, rieszTwo ⟪Y pq.1, Y pq.2⟫ := by
    refine Finset.sum_le_sum fun pq hpq => ?_
    have hne : pq.1 ≠ pq.2 := by
      have : ∀ x ∈ G_pairs, x.1 ≠ x.2 := by decide +kernel
      exact this pq hpq
    exact hHC _ (hpair _ _ hne).1 (hpair _ _ hne).2
  linarith

end Sphere.Work.M604
